package core

import (
	"fmt"
	"strings"
)

// Evaluate checks the term, then runs a value machine with an explicit stack.
// Tail calls replace the current control expression instead of growing Go's stack.
func Evaluate(term, typ Term, context []Parameter, budget int) (string, error) {
	return evaluate(term, typ, context, budget, false)
}

// TermValue evaluates to a value but preserves its function bodies for display.
func TermValue(term, typ Term, context []Parameter, budget int) (string, error) {
	return evaluate(term, typ, context, budget, true)
}

func evaluate(term, typ Term, context []Parameter, budget int, preserve bool) (string, error) {
	if err := VerifyIn(term, typ, context); err != nil {
		return "", err
	}
	m := &machine{k: &Kernel{Remaining: budget, Rigid: true}, references: map[*Reference]*runtimeValue{}}
	value, err := m.run(expression{term: term})
	if err != nil {
		return "", err
	}
	m.k.formatTerm = preserve
	result := m.format(value, 0)
	if m.k.Exhausted {
		return "", fmt.Errorf("evaluation exceeded the reduction budget")
	}
	return result, nil
}

type runtimeEnvironment map[uint64]*runtimeValue
type expression struct {
	term Term
	env  runtimeEnvironment
}
type runtimeValue struct {
	expression
	parts []*runtimeValue
}
type evaluationFrame struct {
	expression
	kind      uint8
	index     int
	values    []*runtimeValue
	function  *runtimeValue
	reference *Reference
}
type machine struct {
	k          *Kernel
	references map[*Reference]*runtimeValue
	quoted     map[*runtimeValue]Term
}

const (
	frameReference uint8 = iota
	frameLet
	frameFunction
	frameArguments
	frameParts
	frameProjection
	frameCase
)

func extendRuntime(env runtimeEnvironment) runtimeEnvironment {
	result := make(runtimeEnvironment, len(env)+1)
	for id, value := range env {
		result[id] = value
	}
	return result
}
func (m *machine) run(control expression) (*runtimeValue, error) {
	var stack []evaluationFrame
	var value *runtimeValue
	for m.k.Step() {
		if value == nil {
			switch t := control.term.(type) {
			case *Reference:
				if known := m.references[t]; known != nil {
					value = known
				} else {
					stack = append(stack, evaluationFrame{kind: frameReference, reference: t})
					control = expression{term: t.Value}
				}
			case Variable:
				value = control.env[t.ID]
				if value == nil {
					value = &runtimeValue{expression: control}
				}
			case *Meta:
				if t.Solution == nil {
					return nil, fmt.Errorf("cannot evaluate an unresolved term")
				}
				control.term = t.Solution
			case *Let:
				stack = append(stack, evaluationFrame{kind: frameLet, expression: control})
				control.term = t.Value
			case *Application:
				stack = append(stack, evaluationFrame{kind: frameFunction, expression: control})
				control.term = t.Function
			case *Operation, *RecordValue, *ArrayValue, *MultipleValue, *ConstructorValue:
				var parts []Term
				switch t := t.(type) {
				case *Operation:
					parts = t.Args
				case *RecordValue:
					parts = t.Fields
				case *ArrayValue:
					parts = t.Values
				case *MultipleValue:
					parts = t.Values
				case *ConstructorValue:
					parts = []Term{t.Payload}
				}
				if len(parts) == 0 {
					value = &runtimeValue{expression: control}
				} else {
					stack = append(stack, evaluationFrame{kind: frameParts, expression: control})
					control.term = parts[0]
				}
			case *FieldProjection:
				stack = append(stack, evaluationFrame{kind: frameProjection, index: t.Index, expression: control})
				control.term = t.Value
			case *ResultProjection:
				stack = append(stack, evaluationFrame{kind: frameProjection, index: t.Index, expression: control})
				control.term = t.Value
			case *ArrayProjection:
				// Bounds were statically checked. Close the index under the current values.
				index := m.k.Reduce(m.close(t.Index, control.env))
				literal, ok := index.(Literal)
				var n int
				if !ok {
					return nil, fmt.Errorf("array index did not evaluate")
				}
				if _, err := fmt.Sscan(literal.Text, &n); err != nil {
					return nil, err
				}
				stack = append(stack, evaluationFrame{kind: frameProjection, index: n, expression: control})
				control.term = t.Value
			case *Case:
				stack = append(stack, evaluationFrame{kind: frameCase, expression: control})
				control.term = t.Test
			case nil, Unknown, *Hole:
				return nil, fmt.Errorf("cannot evaluate an unfinished term")
			default:
				value = &runtimeValue{expression: control}
			}
			continue
		}
		if len(stack) == 0 {
			return value, nil
		}
		frame := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		switch frame.kind {
		case frameReference:
			m.references[frame.reference] = value
		case frameLet:
			node := frame.term.(*Let)
			env := extendRuntime(frame.env)
			env[node.Binding.ID] = value
			control = expression{term: node.Body, env: env}
			value = nil
		case frameFunction:
			app := frame.term.(*Application)
			if len(app.Args) == 0 {
				var err error
				control, value, err = m.apply(value, nil)
				if err != nil {
					return nil, err
				}
			} else {
				frame.kind = frameArguments
				frame.function = value
				frame.index = 0
				stack = append(stack, frame)
				control = expression{term: app.Args[0], env: frame.env}
				value = nil
			}
		case frameArguments:
			app := frame.term.(*Application)
			frame.values = append(frame.values, value)
			frame.index++
			if frame.index < len(app.Args) {
				stack = append(stack, frame)
				control = expression{term: app.Args[frame.index], env: frame.env}
				value = nil
			} else {
				var err error
				control, value, err = m.apply(frame.function, frame.values)
				if err != nil {
					return nil, err
				}
			}
		case frameParts:
			frame.values = append(frame.values, value)
			frame.index++
			var parts []Term
			switch t := frame.term.(type) {
			case *Operation:
				parts = t.Args
			case *RecordValue:
				parts = t.Fields
			case *ArrayValue:
				parts = t.Values
			case *MultipleValue:
				parts = t.Values
			case *ConstructorValue:
				parts = []Term{t.Payload}
			}
			if frame.index < len(parts) {
				stack = append(stack, frame)
				control = expression{term: parts[frame.index], env: frame.env}
				value = nil
			} else {
				value = &runtimeValue{expression: frame.expression, parts: frame.values}
				if op, ok := frame.term.(*Operation); ok {
					args := make([]Term, len(frame.values))
					for i, part := range frame.values {
						args[i] = m.quote(part)
					}
					result := fold(op.Op, args)
					if result == nil {
						result = &Operation{Op: op.Op, Args: args, Type: m.close(op.Type, frame.env)}
					}
					value = &runtimeValue{expression: expression{term: result}}
				}
			}
		case frameProjection:
			if frame.index < 0 || frame.index >= len(value.parts) {
				// An open lexical value remains a neutral projection.
				value = &runtimeValue{expression: expression{term: m.close(frame.term, frame.env)}}
			} else {
				value = value.parts[frame.index]
			}
		case frameCase:
			node := frame.term.(*Case)
			index := -1
			var fields []*runtimeValue
			switch base := value.term.(type) {
			case Literal:
				if base.Type == "bool" {
					index = 0
					if base.Text == "true" {
						index = 1
					}
				}
			case *RecordValue:
				index = 0
				fields = value.parts
			case *ConstructorValue:
				index = base.Constructor
				fields = value.parts
			}
			if index < 0 {
				value = &runtimeValue{expression: frame.expression}
				break
			}
			if index >= len(node.Arms) || node.Arms[index].Body == nil {
				return nil, fmt.Errorf("invalid evaluated case")
			}
			arm := node.Arms[index]
			if arm.SplitPayload {
				payload := fields[0]
				if _, ok := payload.term.(*RecordValue); ok {
					fields = payload.parts
				} else {
					quoted := m.quote(payload)
					record, ok := m.k.Reduce(m.k.TypeOf(quoted)).(*RecordType)
					if !ok {
						return nil, fmt.Errorf("invalid evaluated case payload")
					}
					projections, _ := m.k.projectRecord(record, quoted, nil)
					fields = make([]*runtimeValue, len(projections))
					for i, projection := range projections {
						fields[i] = &runtimeValue{expression: expression{term: projection}}
					}
				}
			}
			if len(arm.Params) != len(fields) {
				return nil, fmt.Errorf("invalid evaluated case")
			}
			env := extendRuntime(frame.env)
			for i, param := range arm.Params {
				env[param.ID] = fields[i]
			}
			control = expression{term: arm.Body, env: env}
			value = nil
		}
	}
	return nil, fmt.Errorf("evaluation exceeded the reduction budget")
}
func (m *machine) apply(function *runtimeValue, args []*runtimeValue) (expression, *runtimeValue, error) {
	if lambda, ok := function.term.(*FunctionValue); ok {
		if len(args) != len(lambda.Type.Params) {
			return expression{}, nil, fmt.Errorf("invalid evaluated arity")
		}
		env := extendRuntime(function.env)
		for i, param := range lambda.Type.Params {
			env[param.ID] = args[i]
		}
		if lambda.Self != 0 {
			env[lambda.Self] = function
		}
		return expression{term: lambda.Body, env: env}, nil, nil
	}
	arguments := make([]Term, len(args))
	for i, arg := range args {
		arguments[i] = m.quote(arg)
	}
	application := &Application{Function: m.quote(function), Args: arguments}
	if _, ok := function.term.(*recursor); ok {
		return expression{term: m.k.Reduce(application)}, nil, nil
	}
	return expression{}, &runtimeValue{expression: expression{term: application}}, nil
}

// Closing substitutes only free lexical values; recursive self binders stay bound.
func (m *machine) close(t Term, env runtimeEnvironment) Term {
	replacements := map[uint64]Term{}
	for id := range freeVariables(t, nil) {
		if value := env[id]; value != nil {
			replacements[id] = m.quote(value)
		}
	}
	if len(replacements) == 0 {
		return t
	}
	return m.k.Substitute(t, replacements)
}
func freeVariables(t Term, bound map[uint64]bool) map[uint64]bool {
	result := map[uint64]bool{}
	var visit func(Term, map[uint64]bool)
	visit = func(t Term, bound map[uint64]bool) {
		if t == nil {
			return
		}
		switch t := t.(type) {
		case *Reference:
			return
		case Variable:
			if !bound[t.ID] {
				result[t.ID] = true
			}
			return
		case *Let:
			visit(t.Binding.Type, bound)
			visit(t.Value, bound)
			inner := cloneBindings(bound)
			inner[t.Binding.ID] = true
			visit(t.Body, inner)
			return
		case *FunctionType:
			inner := cloneBindings(bound)
			for _, p := range t.Params {
				visit(p.Type, inner)
				inner[p.ID] = true
			}
			visit(t.Result, inner)
			visit(t.Kind, inner)
			return
		case *FunctionValue:
			visit(t.Type, bound)
			inner := cloneBindings(bound)
			for _, p := range t.Type.Params {
				inner[p.ID] = true
			}
			if t.Self != 0 {
				inner[t.Self] = true
			}
			visit(t.Body, inner)
			return
		case *Case:
			visit(t.Test, bound)
			visit(t.Motive.Parameter.Type, bound)
			inner := cloneBindings(bound)
			inner[t.Motive.Parameter.ID] = true
			visit(t.Motive.Body, inner)
			for _, arm := range t.Arms {
				inner := cloneBindings(bound)
				for _, p := range arm.Params {
					visit(p.Type, inner)
					inner[p.ID] = true
				}
				visit(arm.Body, inner)
			}
			return
		}
		for _, child := range termChildren(t) {
			visit(child, bound)
		}
	}
	visit(t, bound)
	return result
}
func cloneBindings(bound map[uint64]bool) map[uint64]bool {
	inner := map[uint64]bool{}
	for id, b := range bound {
		inner[id] = b
	}
	return inner
}
func (m *machine) quote(value *runtimeValue) Term {
	if m.quoted == nil {
		m.quoted = map[*runtimeValue]Term{}
	}
	if cached := m.quoted[value]; cached != nil {
		return cached
	}
	result := m.quoteValue(value)
	m.quoted[value] = result
	return result
}
func (m *machine) quoteValue(value *runtimeValue) Term {
	if !m.k.Step() {
		return Unknown{}
	}
	switch t := value.term.(type) {
	case *ConstructorValue:
		return &ConstructorValue{Type: m.close(t.Type, value.env).(*DataType), Constructor: t.Constructor, Payload: m.quote(value.parts[0])}
	case *RecordValue:
		fields := make([]Term, len(value.parts))
		for i, x := range value.parts {
			fields[i] = m.quote(x)
		}
		return &RecordValue{Type: m.close(t.Type, value.env), Fields: fields}
	case *ArrayValue:
		values := make([]Term, len(value.parts))
		for i, x := range value.parts {
			values[i] = m.quote(x)
		}
		return &ArrayValue{Type: m.close(t.Type, value.env).(*ArrayType), Values: values}
	case *MultipleValue:
		values := make([]Term, len(value.parts))
		for i, x := range value.parts {
			values[i] = m.quote(x)
		}
		return &MultipleValue{Type: m.close(t.Type, value.env), Values: values}
	}
	return m.close(value.term, value.env)
}
func (m *machine) format(value *runtimeValue, depth int) string {
	if depth > 40 || !m.k.Step() {
		return "…"
	}
	next := func(value *runtimeValue) string { return m.format(value, depth+1) }
	switch t := value.term.(type) {
	case *ConstructorValue:
		return m.k.Format(m.close(t.Type, value.env), depth+1) + "{" + t.Type.Definition.Constructors[t.Constructor].Name + ": " + next(value.parts[0]) + "}"
	case *RecordValue, *ArrayValue, *MultipleValue:
		parts := make([]string, len(value.parts))
		for i, part := range value.parts {
			parts[i] = next(part)
		}
		switch t := t.(type) {
		case *RecordValue:
			return m.k.Format(m.close(t.Type, value.env), depth+1) + "{" + strings.Join(parts, ", ") + "}"
		case *ArrayValue:
			return m.k.Format(m.close(t.Type, value.env), depth+1) + "{" + strings.Join(parts, ", ") + "}"
		}
		return "(" + strings.Join(parts, ", ") + ")"
	}
	return m.k.Format(m.close(value.term, value.env), depth)
}
