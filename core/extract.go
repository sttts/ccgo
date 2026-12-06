package core

import (
	"fmt"
	"go/token"
	"strconv"
	"strings"
)

// Extract verifies the source term independently, then emits its proof-erased
// runtime structure. The result is a Go-like intermediate language, not Go
// source or a runnable backend. Unlike Evaluate, it never runs the source term.
func Extract(name string, value, typ Term, context []Parameter, budget int) (program string, err error) {
	if !extractionIdentifier(name) {
		return "", fmt.Errorf("extraction requires a valid output name")
	}
	if err := VerifyIn(value, typ, context); err != nil {
		return "", err
	}
	defer func() {
		if failure := recover(); failure != nil {
			if e, ok := failure.(extractionError); ok {
				program, err = "", e
				return
			}
			panic(failure)
		}
	}()
	e := &extractor{
		k:     &Kernel{Remaining: budget, Rigid: true},
		names: map[uint64]string{}, used: map[string]bool{}, globals: map[string]bool{}, locals: map[string]bool{},
		references: map[*Reference]string{}, data: map[*DataDefinition]string{},
	}
	e.used[name], e.globals[name] = true, true
	if e.erases(typ) {
		return "// " + name + ": erased (no runtime code)", nil
	}

	// A direct reference is the entry point, not an extra alias.
	if ref, ok := value.(*Reference); ok {
		e.references[ref] = name
		value = ref.Value
	}
	declaration := e.declaration(name, value, typ)
	e.step()
	program = strings.Join(append(append(e.types, e.definitions...), declaration), "\n\n")
	if len(program) > 1<<20 {
		return "", fmt.Errorf("extraction exceeded the output size limit")
	}
	return program, nil
}

type extractionError string

func (e extractionError) Error() string { return string(e) }

type extractor struct {
	k           *Kernel
	names       map[uint64]string
	used        map[string]bool
	globals     map[string]bool
	locals      map[string]bool
	references  map[*Reference]string
	data        map[*DataDefinition]string
	types       []string
	definitions []string
}

func (e *extractor) fail(format string, args ...any) {
	panic(extractionError(fmt.Sprintf(format, args...)))
}

func (e *extractor) step() {
	if !e.k.Step() {
		e.fail("extraction exceeded the reduction budget")
	}
}

func extractionIdentifier(name string) bool {
	if !token.IsIdentifier(name) {
		return false
	}
	switch name {
	case "_", "int", "string", "bool", "true", "false", "Type", "Prop", "Sort", "Level", "any", "sum", "rec", "unreachable":
		return false
	}
	return true
}

func (e *extractor) fresh(preferred string, global bool) string {
	if !extractionIdentifier(preferred) {
		preferred = "value"
	}
	name := preferred
	unavailable := func(name string) bool {
		if global {
			// Reserve global names against locals used in any declaration,
			// including ones discovered before this dependency.
			return e.used[name]
		}
		return e.globals[name] || e.locals[name]
	}
	for i := 2; unavailable(name); i++ {
		name = preferred + strconv.Itoa(i)
	}
	e.used[name] = true
	if global {
		e.globals[name] = true
	} else {
		e.locals[name] = true
	}
	return name
}

func (e *extractor) bind(p Parameter) string {
	if name := e.names[p.ID]; name != "" {
		return name
	}
	name := e.fresh(p.Name, false)
	e.names[p.ID] = name
	return name
}

// Use the stored types of computational terms. Type conversion may normalize
// type expressions, but extraction must not reduce application or case bodies.
func (e *extractor) typeOf(t Term) Term {
	e.step()
	switch t := t.(type) {
	case *Reference:
		return t.Type
	case Variable:
		return t.Type
	case *FunctionValue:
		return t.Type
	case *Application:
		signature := e.signature(e.typeOf(t.Function))
		return e.k.Substitute(signature.Result, arguments(signature.Params, t.Args))
	case *Let:
		return e.k.Substitute(e.typeOf(t.Body), map[uint64]Term{t.Binding.ID: t.Value})
	case *Operation:
		return t.Type
	case *RecordValue:
		return t.Type
	case *ConstructorValue:
		return t.Type
	case *ArrayValue:
		return t.Type
	case *FieldProjection:
		return t.Type
	case *ArrayProjection:
		return t.Type
	case *MultipleValue:
		return t.Type
	case *ResultProjection:
		return t.Type
	case *Case:
		return e.k.CaseType(t)
	case *Meta:
		return t.Type
	case *GoalReference:
		return e.k.Substitute(t.Goal.Type, t.Arguments)
	default:
		return e.k.TypeOf(t)
	}
}

func arguments(params []Parameter, values []Term) map[uint64]Term {
	result := make(map[uint64]Term, len(params))
	for i, param := range params {
		if i < len(values) {
			result[param.ID] = values[i]
		}
	}
	return result
}

func (e *extractor) signature(typ Term) *FunctionType {
	if f, ok := e.k.Reduce(typ).(*FunctionType); ok {
		return f
	}
	e.fail("extraction cannot determine a function signature")
	return nil
}

// Erase propositions, universes, and type-only functions. A symbolic sort
// that may be Prop or Type is not enough information to choose a representation.
func (e *extractor) erases(typ Term) bool {
	e.step()
	typ = e.k.Reduce(typ)
	if _, ok := e.k.SortLevel(typ); ok || IsLevel(typ) {
		return true
	}
	level, ok := e.k.SortLevel(e.typeOf(typ))
	if !ok {
		e.fail("extraction cannot determine the sort of a type")
	}
	if e.k.Reduce(level) == LevelConstant(0) {
		return true
	}
	if !e.k.NonzeroLevel(level) {
		e.fail("extraction requires a known runtime sort; specialize the universe first")
	}
	switch t := typ.(type) {
	case *FunctionType:
		return e.erases(t.Result)
	case *MultipleType:
		for _, item := range t.Types {
			if !e.erases(item) {
				return false
			}
		}
		return true
	}
	return false
}

func (e *extractor) runtimeType(typ Term) string {
	e.step()
	switch t := e.k.Reduce(typ).(type) {
	case Primitive:
		return string(t)
	case *RecordType:
		var fields []string
		for _, f := range t.Fields {
			if !e.erases(f.Type) {
				fields = append(fields, f.Name+" "+e.runtimeType(f.Type))
			}
		}
		return "struct {" + strings.Join(fields, "; ") + "}"
	case *FunctionType:
		return "func(" + e.parameters(t.Params, false) + ") " + e.runtimeType(t.Result)
	case *DataType:
		return e.dataName(t.Definition)
	case *ArrayType:
		if e.erases(t.Element) {
			e.fail("extraction of arrays with erased elements is not supported yet")
		}
		return "[" + e.expression(t.Length, e.typeOf(t.Length)) + "]" + e.runtimeType(t.Element)
	case *MultipleType:
		var types []string
		for _, item := range t.Types {
			if !e.erases(item) {
				types = append(types, e.runtimeType(item))
			}
		}
		return runtimeTuple(types)
	case Variable, *Application, *Case, *FieldProjection:
		// A runtime type abstracted over an erased type argument is opaque in
		// this intermediate language. This is not a Go interface conversion.
		return "any"
	default:
		e.fail("extraction does not support this runtime type: %T", t)
	}
	return ""
}

// Keep the inductive tag even when the entire constructor payload is erased.
// Generating a family declaration uses its uniform, symbolic parameters; a
// runtime shape depending on an unknown proof sort is rejected by erases.
func (e *extractor) dataName(d *DataDefinition) string {
	if name := e.data[d]; name != "" {
		return name
	}
	name := e.fresh(d.Name, true)
	e.data[d] = name
	var cases []string
	for _, constructor := range d.Constructors {
		item := constructor.Name
		if !e.erases(constructor.Payload) {
			item += " " + e.runtimeType(constructor.Payload)
		}
		cases = append(cases, item)
	}
	e.types = append(e.types, "type "+name+" sum {\n"+indent(strings.Join(cases, "\n"))+"\n}")
	return name
}

func (e *extractor) parameters(params []Parameter, named bool) string {
	var kept []string
	for _, p := range params {
		if e.erases(p.Type) {
			continue
		}
		typ := e.runtimeType(p.Type)
		if named {
			typ = e.bind(p) + " " + typ
		}
		kept = append(kept, typ)
	}
	return strings.Join(kept, ", ")
}

// A one-element multiple result is still a tuple in the intermediate code.
func runtimeTuple(items []string) string {
	if len(items) == 1 {
		return "(" + items[0] + ",)"
	}
	return "(" + strings.Join(items, ", ") + ")"
}

func indent(code string) string {
	if code == "" {
		return ""
	}
	return "    " + strings.ReplaceAll(code, "\n", "\n    ")
}

func (e *extractor) declaration(name string, value, typ Term) string {
	// Each closed definition has its own lexical namespace. A dependency
	// discovered while rendering another definition must not capture locals.
	names, locals := e.names, e.locals
	e.names, e.locals = map[uint64]string{}, map[string]bool{}
	defer func() { e.names, e.locals = names, locals }()
	if f, ok := value.(*FunctionValue); ok {
		return e.function(name, f)
	}
	return "const " + name + " = " + e.expression(value, typ)
}

func (e *extractor) reference(r *Reference) string {
	if name := e.references[r]; name != "" {
		return name
	}
	name := e.fresh(r.Name, true)
	e.references[r] = name
	declaration := e.declaration(name, r.Value, r.Type)
	e.definitions = append(e.definitions, declaration)
	return name
}

func (e *extractor) function(name string, f *FunctionValue) string {
	prefix := "func"
	if f.Self != 0 {
		if name == "" {
			// Local recursive function values are represented by a named
			// recursive lambda in the intermediate language.
			name = e.fresh("loop", false)
			prefix = "rec func"
		}
		e.names[f.Self] = name
	}
	if name != "" {
		prefix += " " + name
	}
	parameters := e.parameters(f.Type.Params, true)
	result := e.runtimeType(f.Type.Result)
	return prefix + "(" + parameters + ") " + result + " {\n" + indent(e.body(f.Body, f.Type.Result)) + "\n}"
}

func (e *extractor) body(t, typ Term) string {
	e.step()
	if let, ok := t.(*Let); ok {
		if e.erases(let.Binding.Type) {
			return e.body(let.Body, typ)
		}
		name := e.bind(let.Binding)
		return "const " + name + " = " + e.expression(let.Value, let.Binding.Type) + "\n" + e.body(let.Body, typ)
	}
	return "return " + e.expression(t, typ)
}

func (e *extractor) expression(term, typ Term) string {
	e.step()
	if e.erases(typ) {
		e.fail("erased term used as runtime data")
	}
	x := func(t Term) string { return e.expression(t, e.typeOf(t)) }
	switch t := term.(type) {
	case *Reference:
		return e.reference(t)
	case Variable:
		if name := e.names[t.ID]; name != "" {
			return name
		}
		e.fail("extraction has an unbound runtime value %q", t.Name)
	case Literal:
		if t.Type == "string" {
			return strconv.Quote(t.Text)
		}
		return t.Text
	case *Meta:
		if t.Solution != nil {
			return e.expression(t.Solution, typ)
		}
	case *GoalReference:
		if t.Goal.Value != nil {
			return e.expression(e.k.Substitute(t.Goal.Value, t.Arguments), typ)
		}
	case *FunctionValue:
		return e.function("", t)
	case *Application:
		f := e.signature(e.typeOf(t.Function))
		var args []string
		replacements := map[uint64]Term{}
		for i, p := range f.Params {
			arg := t.Args[i]
			paramType := e.k.Substitute(p.Type, replacements)
			// The calling convention must not depend on a type or sort
			// specialization that changes whether a parameter is erased.
			erased := e.erases(paramType)
			if e.erases(p.Type) != erased {
				e.fail("extraction requires a stable runtime calling convention")
			}
			if !erased {
				args = append(args, e.expression(arg, paramType))
			}
			replacements[p.ID] = arg
		}
		return e.callee(t.Function) + "(" + strings.Join(args, ", ") + ")"
	case *Let:
		return "func() " + e.runtimeType(typ) + " {\n" + indent(e.body(t, typ)) + "\n}()"
	case *Operation:
		if len(t.Args) == 1 {
			return t.Op.String() + x(t.Args[0])
		}
		return "(" + x(t.Args[0]) + " " + t.Op.String() + " " + x(t.Args[1]) + ")"
	case *RecordValue:
		record := e.record(t.Type)
		var fields []string
		replacements := map[uint64]Term{}
		for i, f := range record.Fields {
			fieldType := e.k.Substitute(f.Type, replacements)
			erased := e.erases(fieldType)
			if e.erases(f.Type) != erased {
				e.fail("extraction requires a stable runtime record representation")
			}
			if !erased {
				fields = append(fields, f.Name+": "+e.expression(t.Fields[i], fieldType))
			}
			replacements[f.ID] = t.Fields[i]
		}
		return e.runtimeType(t.Type) + "{" + strings.Join(fields, ", ") + "}"
	case *FieldProjection:
		record := e.record(e.typeOf(t.Value))
		if e.erases(e.typeOf(t.Value)) {
			e.fail("extraction cannot expose a field of an erased record")
		}
		return e.callee(t.Value) + "." + record.Fields[t.Index].Name
	case *ConstructorValue:
		name := e.runtimeType(t.Type)
		constructor := t.Type.Definition.Constructors[t.Constructor]
		payload, _ := e.k.ConstructorType(t.Type, t.Constructor)
		erased := e.erases(payload)
		if e.erases(constructor.Payload) != erased {
			e.fail("extraction requires a stable runtime constructor representation")
		}
		if erased {
			return name + "{" + constructor.Name + "}"
		}
		return name + "{" + constructor.Name + ": " + e.expression(t.Payload, payload) + "}"
	case *Case:
		return e.caseExpression(t)
	case *ArrayValue:
		var values []string
		for _, item := range t.Values {
			values = append(values, e.expression(item, t.Type.Element))
		}
		return e.runtimeType(t.Type) + "{" + strings.Join(values, ", ") + "}"
	case *ArrayProjection:
		return e.callee(t.Value) + "[" + x(t.Index) + "]"
	case *MultipleValue:
		types := e.multipleTypes(t.Type)
		var values []string
		for i, item := range t.Values {
			if !e.erases(types[i]) {
				values = append(values, e.expression(item, types[i]))
			}
		}
		return runtimeTuple(values)
	case *ResultProjection:
		types := e.multipleTypes(e.typeOf(t.Value))
		index := 0
		for _, item := range types[:t.Index] {
			if !e.erases(item) {
				index++
			}
		}
		return fmt.Sprintf("(%s)[%d]", x(t.Value), index)
	case *recursor:
		e.fail("extraction of generated recursors is not supported yet; use structural recursion")
	}
	e.fail("extraction does not support this runtime term: %T", term)
	return ""
}

func (e *extractor) callee(t Term) string {
	code := e.expression(t, e.typeOf(t))
	switch t.(type) {
	case Variable, *Reference, *Application, *FieldProjection, *ArrayProjection:
		return code
	default:
		return "(" + code + ")"
	}
}

func (e *extractor) multipleTypes(typ Term) []Term {
	if multiple, ok := e.k.Reduce(typ).(*MultipleType); ok {
		return multiple.Types
	}
	e.fail("extraction cannot determine a runtime result layout")
	return nil
}

func (e *extractor) record(typ Term) *RecordType {
	if record, ok := e.k.Reduce(typ).(*RecordType); ok {
		return record
	}
	e.fail("extraction cannot determine a runtime record layout")
	return nil
}

func (e *extractor) recordPattern(fields, params []Parameter) string {
	var bindings []string
	for i, p := range params {
		if !e.erases(p.Type) {
			bindings = append(bindings, fields[i].Name+": "+e.bind(p))
		}
	}
	return "{" + strings.Join(bindings, ", ") + "}"
}

func (e *extractor) caseExpression(t *Case) string {
	testType := e.typeOf(t.Test)
	if e.erases(testType) {
		return e.erasedCase(t, testType)
	}

	var cases []string
	for i, arm := range t.Arms {
		if arm.Body == nil {
			continue
		}
		var pattern string
		switch shape := e.k.Reduce(testType).(type) {
		case Primitive:
			pattern = strconv.FormatBool(i == 1)
		case *RecordType:
			pattern = e.recordPattern(shape.Fields, arm.Params)
		case *DataType:
			ctor := shape.Definition.Constructors[i]
			pattern = e.runtimeType(shape) + "{" + ctor.Name
			payload, _ := e.k.ConstructorType(shape, i)
			erased := e.erases(payload)
			if e.erases(ctor.Payload) != erased {
				e.fail("extraction requires a stable runtime constructor representation")
			}
			if !erased {
				if arm.SplitPayload {
					pattern += ": " + e.recordPattern(e.record(payload).Fields, arm.Params)
				} else {
					pattern += ": " + e.bind(arm.Params[0])
				}
			}
			pattern += "}"
		default:
			e.fail("extraction cannot determine a runtime case layout")
		}
		cases = append(cases, "case "+pattern+": "+e.expression(arm.Body, e.typeOf(arm.Body)))
	}
	return "switch " + e.expression(t.Test, testType) + " {\n" + indent(strings.Join(cases, "\n")) + "\n}"
}

// A legal elimination of an erased proposition cannot inspect its tag. There
// is at most one reachable branch. For an indexed singleton (such as equality),
// the verifier permits data fields only if an index determines them; recover
// those directly rather than reading them from the proof being erased.
func (e *extractor) erasedCase(t *Case, testType Term) string {
	var body Term
	for i, arm := range t.Arms {
		if arm.Body == nil {
			continue
		}
		if body != nil {
			e.fail("extraction cannot dispatch on erased proof constructors")
		}
		body = arm.Body
		if shape, ok := e.k.Reduce(testType).(*DataType); ok && arm.SplitPayload {
			payload, indices := e.k.ConstructorType(shape, i)
			fields := e.record(payload).Fields
			values := make([]Term, len(arm.Params))
			for j, param := range arm.Params {
				values[j] = param
			}
			indices = e.k.SubstituteList(indices, arguments(fields, values))
			replacements := map[uint64]Term{}
			for j, index := range indices {
				field, ok := e.k.Reduce(index).(Variable)
				if !ok {
					continue
				}
				for _, param := range arm.Params {
					if param.ID == field.ID && !e.erases(param.Type) && replacements[param.ID] == nil {
						replacements[param.ID] = shape.Args[len(shape.Definition.Params)+j]
					}
				}
			}
			body = e.k.Substitute(body, replacements)
		}
	}
	if body == nil {
		return "unreachable"
	}
	// Unused proof fields vanish. A whole payload containing an index-bound
	// runtime field is deliberately unsupported rather than inventing data.
	return e.expression(body, e.typeOf(body))
}
