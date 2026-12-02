package typecheck

import (
	"fmt"
	"go/token"
	"math/big"
	"slices"
	"strconv"

	"github.com/sttts/ccgo/core"
	"github.com/sttts/ccgo/goccgo"
	"github.com/sttts/ccgo/parser"
)

const conversionBudget = 100000

type judgment struct {
	value, typ term
	status     Status
}

type pendingGoal struct {
	span     parser.Span
	hole     *hole
	scope    *scope
	expected string
	proof    *proofGoal
}

type checker struct {
	result       *Result
	k            *kernel
	goals        []pendingGoal
	loadPackage  func(string) (*checkedPackage, error)
	recursive    *recursionContext
	continuation continuation
	loop         *loopContext
	breakTarget  continuation
	proof        *proofSession
	options      CheckOptions
}

// Check parses and checks source in order, collecting diagnostics and hole goals.
// It never treats recovered syntax or unfinished definitions as checked values.
func Check(filename string, src []byte) *Result {
	return CheckWithOptions(filename, src, CheckOptions{})
}

func CheckWithOptions(filename string, src []byte, options CheckOptions) *Result {
	result, _ := checkSource(filename, src, environment{}, nil, options)
	return result
}

func checkSource(filename string, src []byte, env environment, load func(string) (*checkedPackage, error), options CheckOptions) (*Result, environment) {
	if options.Registry == nil {
		options.Registry = goccgo.Registry()
	}
	file, syntaxErrors := parser.ParseFileWithErrors(filename, src)
	c := &checker{result: &Result{File: file, Status: Checked}, k: &kernel{}, loadPackage: load, options: options}
	for _, diagnostic := range syntaxErrors {
		c.error(diagnostic.Range(), "syntax", diagnostic.Message)
		c.result.Status = Invalid
	}
	if env.head == nil {
		env = c.prelude()
	}
	for _, item := range file.Items {
		c.k = &kernel{Remaining: conversionBudget}
		var state Status
		if output, ok := item.(*parser.OutputStmt); ok {
			state = c.output(output, env).status
		} else if decl, ok := item.(parser.Decl); ok {
			env, state = c.declaration(decl, env)
		} else if expr, ok := item.(parser.Expr); ok {
			value := c.infer(expr, env)
			state = value.status
			if state == Checked {
				state = c.verify(expr.Range(), value.value, value.typ)
			}
		} else {
			state = Invalid
			c.info(item, unknown{}, state, env)
		}
		if c.k.Exhausted {
			c.error(item.Range(), "resource-limit", "conversion budget exhausted while checking this item")
			state = Invalid
		}
		c.result.Status = combine(c.result.Status, state)
	}
	for i := range c.result.Infos {
		c.result.Infos[i].Type = display(c.result.Infos[i].typ)
	}
	for _, pending := range c.goals {
		if pending.proof != nil {
			if pending.proof.Value == nil {
				c.result.Goals = append(c.result.Goals, pending.proof.public())
			}
			continue
		}
		expected := pending.expected
		if expected == "" {
			expected = display(pending.hole.Type)
		}
		c.result.Goals = append(c.result.Goals, Goal{Span: pending.span, Expected: expected, Context: context(pending.scope)})
	}
	slices.SortStableFunc(c.result.Goals, func(a, b Goal) int { return a.Span.Start.Offset - b.Span.Start.Offset })
	c.result.Bindings = context(env.head)
	c.result.Infos = slices.DeleteFunc(c.result.Infos, func(info Info) bool { return info.Span.Start.Filename != filename })
	c.result.ProofStates = slices.DeleteFunc(c.result.ProofStates, func(state ProofState) bool { return state.Span.Start.Filename != filename })
	c.result.Outputs = slices.DeleteFunc(c.result.Outputs, func(output Output) bool { return output.Span.Start.Filename != filename })
	slices.SortStableFunc(c.result.Outputs, func(a, b Output) int { return a.Span.Start.Offset - b.Span.Start.Offset })
	slices.SortStableFunc(c.result.Diagnostics, func(a, b Diagnostic) int { return a.Span.Start.Offset - b.Span.Start.Offset })
	return c.result, env
}

func (c *checker) fresh() uint64 { return freshIdentity() }

func (c *checker) inferenceMeta(expected term, env environment) *meta {
	if c.proof != nil {
		c.proof.allocated++
	}
	return &meta{ID: c.fresh(), Type: expected, Allowed: env.allowed()}
}

func (c *checker) prelude() environment {
	env := environment{}
	for _, name := range []string{"int", "string", "bool", "Type", "Prop", "Sort", "true", "false"} {
		var value, typ term
		switch name {
		case "Type":
			value, typ = universe(1), universe(2)
		case "Prop":
			value, typ = universe(0), universe(1)
		case "Sort":
			value, typ = unknown{}, unknown{}
		case "true", "false":
			value, typ = literal{Type: "bool", Text: name}, primitive("bool")
		default:
			value, typ = primitive(name), universe(1)
		}
		env = env.add(&symbol{variable: variable{ID: c.fresh(), Name: name, Type: typ}, value: value, status: Checked, typeState: Checked, prelude: true})
	}
	return env
}

func (c *checker) error(span parser.Span, code, message string) {
	if c.k.Exhausted && code != "resource-limit" {
		return
	}
	c.result.Diagnostics = append(c.result.Diagnostics, Diagnostic{Span: span, Code: code, Message: message, Severity: "error"})
}

func (c *checker) info(node parser.Node, typ term, state Status, env environment) {
	c.result.Infos = append(c.result.Infos, Info{Span: node.Range(), Status: state, scope: env.head, typ: typ})
}

func bad() judgment { return judgment{value: unknown{}, typ: unknown{}, status: Invalid} }

func (c *checker) newHole(node *parser.Hole, expected term, env environment, label string) judgment {
	if c.proof != nil {
		return c.proof.hole(node, expected, env)
	}
	if expected == nil {
		expected = c.inferenceMeta(unknown{}, env)
	}
	value := &hole{ID: c.fresh(), Type: expected}
	c.goals = append(c.goals, pendingGoal{span: node.Range(), hole: value, scope: env.head, expected: label})
	return judgment{value: value, typ: expected, status: Incomplete}
}

func (c *checker) infer(expr parser.Expr, env environment) judgment {
	return c.expression(expr, env, nil)
}

func (c *checker) check(expr parser.Expr, expected term, env environment) judgment {
	value := c.expression(expr, env, expected)
	return c.constrain(value, expected, expr)
}

func (c *checker) constrain(value judgment, expected term, expr parser.Expr) judgment {
	if c.proof != nil && (uncertain(value.typ) || uncertain(expected)) {
		c.proof.constraints = append(c.proof.constraints, proofConstraint{left: value.typ, right: expected, span: expr.Range()})
	}
	if !c.k.Equal(value.typ, expected) {
		if value.status != Invalid && !uncertain(value.typ) && !uncertainty(expected, false) {
			message := fmt.Sprintf("expected %s, got %s", display(expected), display(value.typ))
			want, wantVariable := c.k.Reduce(expected).(variable)
			got, gotVariable := c.k.Reduce(value.typ).(variable)
			if wantVariable && gotVariable && want.Name == got.Name && want.ID != got.ID {
				message = "expected " + want.Name + ", got a different binding named " + got.Name
			}
			c.error(expr.Range(), "type-mismatch", message)
			value.status = Invalid
		} else if value.status == Checked {
			value.status = Incomplete
		}
	}
	if c.k.Exhausted {
		value.status = Invalid
	}
	for i := len(c.result.Infos) - 1; i >= 0; i-- {
		if c.result.Infos[i].Span == expr.Range() {
			c.result.Infos[i].Status = value.status
			break
		}
	}
	return value
}

func (c *checker) typeExpression(expr parser.Expr, env environment) judgment {
	if node, ok := expr.(*parser.Hole); ok {
		value := c.newHole(node, unknown{}, env, "Sort(?)")
		c.info(node, value.typ, value.status, env)
		return value
	}
	value := c.infer(expr, env)
	if _, ok := c.k.SortLevel(value.typ); !ok {
		if value.status == Checked {
			c.error(expr.Range(), "expected-type", fmt.Sprintf("expected a type, got a value of %s", display(value.typ)))
			value.status = Invalid
			c.result.Infos[len(c.result.Infos)-1].Status = Invalid
		}
		value.value = unknown{}
	}
	return value
}

func (c *checker) expression(expr parser.Expr, env environment, expected term) (value judgment) {
	if !c.k.Step() {
		value = bad()
		c.info(expr, value.typ, value.status, env)
		return value
	}
	defer func() {
		if c.k.Exhausted {
			value = bad()
		}
		c.info(expr, value.typ, value.status, env)
		c.result.Infos[len(c.result.Infos)-1].value = value.value
	}()
	switch node := expr.(type) {
	case *parser.ByExpr:
		return c.by(node, expected, env)
	case *parser.Hole:
		return c.newHole(node, expected, env, "")
	case *parser.Ident:
		if node.Name == "_" {
			c.error(node.Range(), "blank-value", "_ is a wildcard, not a value; use ? for an open term")
			return bad()
		}
		binding := env.lookup(node.Name)
		if binding == nil {
			name := node.Name
			if node.DisplayName != "" {
				name = node.DisplayName
			}
			c.error(node.Range(), "unknown-name", "unknown name "+name)
			return bad()
		}
		if binding.pkg != nil {
			c.error(node.Range(), "package-as-value", "a package name must be followed by an exported member")
			return bad()
		}
		if binding.active {
			c.error(node.Range(), "recursive-reference", "a recursive function can only be used in a direct call on a structurally smaller argument")
			return judgment{value: unknown{}, typ: binding.Type, status: Invalid}
		}
		if binding.tactic != nil {
			c.error(node.Range(), "tactic-as-value", "a tactic is an elaboration command, not logical evidence")
			return bad()
		}
		if binding.intrinsic {
			c.error(node.Range(), "binding-intrinsic", "goccgo.Bind is only available in an extern tactic declaration")
			return bad()
		}
		if binding.prelude && node.Name == "Sort" {
			c.error(node.Range(), "universe-level", "Sort requires a universe level")
			return bad()
		}
		if binding.status != Checked {
			state := Blocked
			code := "blocked-dependency"
			if binding.status == Incomplete {
				state, code = Incomplete, "incomplete-dependency"
			}
			c.result.Diagnostics = append(c.result.Diagnostics, Diagnostic{Span: node.Range(), Code: code, Message: node.Name + " has no checked definition", Severity: "information"})
			value := binding.variable
			value.Open = true
			return judgment{value: value, typ: binding.Type, status: state}
		}
		state := Checked
		if binding.obligation != nil && uncertain(binding.obligation) {
			state = Incomplete
		}
		return judgment{value: binding.value, typ: binding.Type, status: state}
	case *parser.Literal:
		switch node.Kind {
		case token.INT:
			integer, ok := new(big.Int).SetString(node.Text, 0)
			if ok {
				return judgment{value: literal{Type: "int", Text: integer.String()}, typ: primitive("int"), status: Checked}
			}
		case token.CHAR:
			r, _, tail, err := strconv.UnquoteChar(node.Text[1:len(node.Text)-1], '\'')
			if err == nil && tail == "" {
				return judgment{value: literal{Type: "int", Text: strconv.FormatInt(int64(r), 10)}, typ: primitive("int"), status: Checked}
			}
		case token.STRING:
			text, err := strconv.Unquote(node.Text)
			if err == nil {
				return judgment{value: literal{Type: "string", Text: text}, typ: primitive("string"), status: Checked}
			}
		}
		c.error(node.Range(), "unsupported-literal", "only integer, string and character literals are implemented")
		return bad()
	case *parser.ParenExpr:
		if expected != nil {
			return c.check(node.Value, expected, env)
		}
		return c.infer(node.Value, env)
	case *parser.FuncType:
		signature, _, state := c.signature(node, env)
		return judgment{value: signature, typ: signature.Kind, status: state}
	case *parser.FuncLiteral:
		signature, bodyEnv, state := c.signature(node.Signature, env)
		body := c.block(node.Body, signature.Result, bodyEnv)
		return judgment{value: &functionValue{Type: signature, Body: body.value}, typ: signature, status: combine(state, body.status)}
	case *parser.Call:
		return c.call(node, env)
	case *parser.UnaryExpr:
		return c.unary(node, env)
	case *parser.BinaryExpr:
		return c.binary(node, env, expected)
	case *parser.IfExpr:
		return c.ifExpression(node, expected, env)
	case *parser.SwitchExpr:
		return c.switchExpression(node, expected, env)
	case *parser.StructType:
		return c.record(node, env, nil)
	case *parser.ArrayType:
		return c.array(node, env)
	case *parser.CompositeLiteral:
		return c.composite(node, expected, env)
	case *parser.Index:
		return c.index(node, env)
	case *parser.Selector:
		if name, ok := node.Value.(*parser.Ident); ok {
			if binding := env.lookup(name.Name); binding != nil && binding.pkg != nil {
				return c.packageMember(node, binding, env)
			}
		}
		return c.projection(node, c.infer(node.Value, env), env)
	default:
		c.error(node.Range(), "unsupported-feature", "this construct is not implemented in the CC-core checker yet")
		return bad()
	}
}

func (c *checker) signature(node *parser.FuncType, env environment) (*functionType, environment, Status) {
	levels, env := c.universeParameters(node, node.Params, env)
	params, inner, state := c.parameters(node.Params, env)
	params = append(levels, params...)
	var result judgment
	if list, ok := node.Result.(*parser.ResultList); ok {
		types := make([]term, len(list.Types))
		result.status = Checked
		for i, node := range list.Types {
			typ := c.typeExpression(node, inner)
			types[i], result.status = typ.value, combine(result.status, typ.status)
		}
		result.value = types[0]
		if len(types) > 1 {
			result.value = c.k.MultipleType(types)
		}
		c.info(list, c.k.TypeOf(result.value), result.status, inner)
	} else {
		result = c.typeExpression(node.Result, inner)
	}
	state = combine(state, result.status)
	return c.functionType(params, result.value), inner, state
}

func (c *checker) parameters(nodes []parser.Parameter, env environment) ([]parameter, environment, Status) {
	env.frame = c.fresh()
	var params []parameter
	state := Checked
	for _, node := range nodes {
		before := env
		typ := c.typeExpression(node.Type, env)
		paramState := typ.status
		name := ""
		if node.Name != nil {
			name = node.Name.Name
		}
		param := parameter{ID: c.fresh(), Name: name, Type: typ.value}
		key := ""
		if node.Name != nil && node.Name.DisplayName != "" {
			key, param.Name = name, node.Name.DisplayName
		}
		params = append(params, param)
		state = combine(state, typ.status)
		if name != "" && param.Name != "_" {
			if env.current(name) || env.currentDisplay(param.Name) {
				c.error(node.Name.Range(), "duplicate-name", "duplicate parameter "+param.Name)
				state = Invalid
				paramState = Invalid
			} else {
				env = env.add(&symbol{variable: param, key: key, value: param, slot: param.ID, status: typ.status, typeState: typ.status, span: node.Name.Range(), frame: env.frame})
			}
			c.info(node.Name, typ.value, typ.status, env)
		}
		c.info(node, typ.value, paramState, before)
	}
	return params, env, state
}

func (c *checker) functionType(params []parameter, result term) *functionType {
	return c.k.FunctionType(params, result)
}

func (c *checker) declaration(decl parser.Decl, env environment) (environment, Status) {
	var name *parser.Ident
	var typ, value term
	state, typeState := Checked, Checked
	switch node := decl.(type) {
	case *parser.TacticDecl:
		return c.tacticDeclaration(node, env)
	case *parser.VarDecl:
		return c.variableDeclaration(node, env)
	case *parser.TypeDecl:
		switch node.Type.(type) {
		case *parser.StructType, *parser.SumType:
			return c.dataDeclaration(node, env)
		}
		name = node.Name
		levels, levelEnv := c.universeParameters(node, append(append([]parser.Parameter{}, node.Params...), node.Indices...), env)
		params, inner, paramState := c.parameters(node.Params, levelEnv)
		params = append(levels, params...)
		body := c.typeExpression(node.Type, inner)
		typ, value, state = body.typ, body.value, combine(paramState, body.status)
		if len(node.Indices) != 0 || node.Universe != nil {
			c.error(node.Range(), "data-declaration", "indices and data-universe annotations require a struct or sum declaration")
			state = Invalid
		}
		if len(params) != 0 {
			typ = c.functionType(params, body.typ)
			value = &functionValue{Type: typ.(*functionType), Body: body.value}
		}
		typeState = state
	case *parser.FuncDecl:
		var ok bool
		name, ok = node.Name.(*parser.Ident)
		if !ok {
			c.error(node.Name.Range(), "unsupported-feature", "qualified function declarations are reserved for generated eliminators")
			return env, Invalid
		}
		signature, bodyEnv, signatureState := c.signature(node.Signature, env)
		typ, typeState = signature, signatureState
		if node.Proof != "" {
			_, multiple := signature.Result.(*multipleType)
			if level, ok := c.k.Reduce(c.k.TypeOf(signature.Result)).(universe); !ok || level != 0 || multiple {
				c.error(node.Signature.Result.Range(), "proof-result", node.Proof+" requires exactly one result inhabiting Prop")
				signatureState = Invalid
			}
		}
		id := c.fresh()
		if !bodyEnv.current(name.Name) {
			bodyEnv = bodyEnv.add(&symbol{variable: variable{ID: id, Name: name.Name, Type: typ}, status: Blocked, typeState: typeState, frame: env.frame, active: true})
		}
		if node.Tactic != nil {
			body := c.by(&parser.ByExpr{Span: node.Tactic.Range(), Body: node.Tactic}, signature.Result, bodyEnv)
			value, state = &functionValue{Type: signature, Body: body.value}, combine(signatureState, body.status)
		} else if node.Body == nil {
			c.error(name.Range(), "missing-body", "a function signature without a body is not a checked definition")
			value, state = unknown{}, Invalid
		} else {
			previous := c.recursive
			context := &recursionContext{self: id, roots: map[uint64]*dataDefinition{}, candidates: map[uint64]bool{}}
			marked := map[string]bool{}
			for _, parameter := range node.Signature.Params {
				if parameter.Recursive && parameter.Name != nil {
					marked[parameter.Name.Name] = true
				}
			}
			if len(marked) > 1 {
				c.error(node.Signature.Range(), "recursion-parameter", "mark one decreasing parameter with rec")
				signatureState = Invalid
			}

			for _, param := range signature.Params {
				context.parameters = append(context.parameters, param.ID)
				if data, ok := c.k.Reduce(param.Type).(*dataType); ok {
					context.roots[param.ID] = data.Definition
					if len(marked) == 0 || marked[param.Name] {
						context.candidates[param.ID] = true
					}
				}
			}
			for name := range marked {
				valid := false
				for _, p := range signature.Params {
					if p.Name == name && context.roots[p.ID] != nil {
						valid = true
					}
				}
				if !valid {
					c.error(node.Signature.Range(), "recursion-parameter", "rec requires an inductive parameter")
					signatureState = Invalid
				}
			}
			c.recursive = context
			body := c.block(node.Body, signature.Result, bodyEnv)
			c.recursive = previous
			self := uint64(0)
			decreasing := 0
			if context.used {
				if len(context.candidates) == 0 {
					body.status = Invalid
				} else {
					self = id
					for i, param := range signature.Params {
						if context.candidates[param.ID] {
							decreasing = i
							break
						}
					}
				}
			}
			value, state = &functionValue{Type: signature, Body: body.value, Self: self, Decreasing: decreasing}, combine(signatureState, body.status)
		}
	case *parser.ImportDecl:
		return c.importDeclaration(node, env)
	}
	env, state = c.bind(name, typ, value, state, typeState, env)
	c.info(decl, typ, state, env)
	return env, state
}

func (c *checker) bind(name *parser.Ident, typ, value term, state, typeState Status, env environment, mutable ...bool) (environment, Status) {
	if env.frame == 0 && state == Checked && typeState == Checked {
		state = c.verify(name.Range(), value, typ)
	}
	if c.k.Exhausted {
		state = Invalid
	}
	displayName, key := name.Name, ""
	if name.DisplayName != "" {
		displayName, key = name.DisplayName, name.Name
	}
	if (env.current(name.Name) || env.currentDisplay(displayName)) && displayName != "_" {
		c.error(name.Range(), "duplicate-name", "duplicate definition "+displayName)
		state = Invalid
	} else if displayName != "_" {
		binding := &symbol{variable: variable{ID: c.fresh(), Name: displayName, Type: typ}, key: key, status: state, typeState: typeState, span: name.Range(), frame: env.frame}
		if env.frame != 0 && len(mutable) > 0 && mutable[0] {
			binding.slot = binding.ID
		}

		// Tactic-local lets keep their goals without publishing unfinished globals.
		if typeState == Checked && (state == Checked || c.proof != nil && state == Incomplete && env.frame != 0) {
			binding.status = Checked
			if state == Incomplete {
				binding.obligation = value
			}
			if env.frame == 0 {
				binding.value = &core.Reference{Name: name.Name, Type: typ, Value: value}
			} else {
				binding.value = binding.variable
				binding.definition = value
				if c.k.Definitions == nil {
					c.k.Definitions = map[uint64]term{}
				}
				c.k.Definitions[binding.ID] = value
			}
		}
		env = env.add(binding)
	}
	c.info(name, typ, state, env)
	return env, state
}

// Closed definitions cross the independent kernel boundary before publication.
func (c *checker) verify(span parser.Span, value, typ term) Status {
	if err := core.Verify(value, typ); err != nil {
		c.error(span, "kernel-check", "independent core check failed: "+err.Error())
		return Invalid
	}
	return Checked
}
