package core

import (
	"fmt"
	"go/token"
	"math/big"
)

// Verify checks a closed term without consulting the surface elaborator. Cached
// types, constructor metadata and recursion annotations are checked, not trusted.
func Verify(value, expected Term) error { return VerifyIn(value, expected, nil) }

// VerifyIn checks an open term under an ordered, independently checked telescope.
func VerifyIn(value, expected Term, context []Parameter) (err error) {
	defer func() {
		if failure := recover(); failure != nil {
			if e, ok := failure.(verificationError); ok {
				err = e
			}
			if err == nil {
				panic(failure)
			}
		}
	}()
	v := &verifier{k: &Kernel{Remaining: 1000000, Rigid: true}, definitions: map[*DataDefinition]uint8{}, identities: map[uint64]*DataDefinition{}, references: map[*Reference]bool{}, shaped: map[Term]bool{}}
	v.shape(value, map[Term]bool{}, 0)
	v.shape(expected, map[Term]bool{}, 0)
	env := verificationScope{}
	seenContext := map[uint64]bool{}
	for _, p := range context {
		if seenContext[p.ID] {
			v.fail("duplicate context binder")
		}
		seenContext[p.ID] = true
		v.sort(p.Type, env)
		env = v.bind(env, p)
	}
	v.sort(expected, env)
	v.check(value, expected, env)
	if v.k.Exhausted {
		v.fail("verification budget exhausted")
	}
	return nil
}

type verificationError string

func (e verificationError) Error() string { return string(e) }

type verificationScope map[uint64]Term
type verifier struct {
	k           *Kernel
	definitions map[*DataDefinition]uint8
	identities  map[uint64]*DataDefinition
	depth       int
	owner       *DataDefinition
	references  map[*Reference]bool
	shaped      map[Term]bool
}

func (v *verifier) fail(format string, args ...any) {
	panic(verificationError(fmt.Sprintf(format, args...)))
}
func (v *verifier) shape(t Term, active map[Term]bool, depth int) {
	if t == nil || depth > 512 || !v.k.Step() {
		v.fail("missing, cyclic or excessively deep core term")
	}
	if active[t] {
		v.fail("cyclic core term")
	}
	if v.shaped[t] {
		return
	}
	active[t] = true
	for _, child := range termChildren(t) {
		v.shape(child, active, depth+1)
	}
	delete(active, t)
	v.shaped[t] = true
}
func (v *verifier) bind(env verificationScope, p Parameter) verificationScope {
	if p.ID == 0 || p.Open {
		v.fail("invalid or duplicate core binder %s", p.Name)
	}
	next := make(verificationScope, len(env)+1)
	for id, t := range env {
		next[id] = t
	}
	next[p.ID] = p.Type
	return next
}
func (v *verifier) equal(a, b Term) {
	if !v.k.Equal(a, b) {
		v.fail("core type mismatch: %s versus %s", Display(a), Display(b))
	}
}
func (v *verifier) sort(t Term, env verificationScope) Term {
	typ := v.infer(t, env)
	if _, ok := v.k.SortLevel(typ); !ok {
		v.fail("core term is not a type: %s", Display(t))
	}
	return typ
}
func (v *verifier) check(t, expected Term, env verificationScope) { v.equal(v.infer(t, env), expected) }
func (v *verifier) telescope(params []Parameter, env verificationScope) verificationScope {
	seen := map[uint64]bool{}
	for _, p := range params {
		if seen[p.ID] {
			v.fail("duplicate telescope binder")
		}
		seen[p.ID] = true
		v.sort(p.Type, env)
		env = v.bind(env, p)
	}
	return env
}
func (v *verifier) infer(t Term, env verificationScope) Term {
	v.depth++
	defer func() { v.depth-- }()
	if v.depth > 512 || !v.k.Step() {
		v.fail("core verification resource limit")
	}
	switch t := t.(type) {
	case *Reference:
		if !v.references[t] {
			v.sort(t.Type, verificationScope{})
			v.check(t.Value, t.Type, verificationScope{})
			v.references[t] = true
		}
		return t.Type
	case *Let:
		v.sort(t.Binding.Type, env)
		v.check(t.Value, t.Binding.Type, env)
		restore := v.k.definition(t.Binding.ID, t.Value)
		defer restore()
		typ := v.infer(t.Body, v.bind(env, t.Binding))
		return v.k.Substitute(typ, map[uint64]Term{t.Binding.ID: t.Value})
	case Universe:
		if t < 0 || t >= 1<<30 {
			v.fail("invalid universe")
		}
		return t + 1
	case Primitive:
		switch t {
		case "int", "bool", "string", "Level":
			return Universe(1)
		}
		v.fail("unknown primitive")
	case LevelConstant:
		if t < 0 || t >= 1<<30 {
			v.fail("invalid level")
		}
		return Primitive("Level")
	case *symbolicSort:
		v.check(t.Level, Primitive("Level"), env)
		return v.k.SortTerm(&LevelPlus{Base: t.Level, Offset: 1})
	case *LevelPlus:
		if t.Offset < 0 || t.Offset >= 1<<30 {
			v.fail("invalid level offset")
		}
		v.check(t.Base, Primitive("Level"), env)
		return Primitive("Level")
	case *levelMaximum:
		for _, x := range t.Values {
			v.check(x, Primitive("Level"), env)
		}
		return Primitive("Level")
	case *levelProduct:
		for _, x := range append(append([]Term{}, t.Domains...), t.Result) {
			v.check(x, Primitive("Level"), env)
		}
		return Primitive("Level")
	case Variable:
		known := env[t.ID]
		if t.Open || known == nil {
			v.fail("unbound core variable %s", t.Name)
		}
		v.equal(t.Type, known)
		return known
	case *Meta:
		if t.Solution == nil {
			v.fail("unsolved inference variable")
		}
		v.check(t.Solution, t.Type, env)
		return t.Type
	case *FunctionType:
		inner := v.telescope(t.Params, env)
		v.sort(t.Result, inner)
		v.equal(t.Kind, v.k.FunctionType(t.Params, t.Result).Kind)
		return t.Kind
	case *FunctionValue:
		v.sort(t.Type, env)
		inner := v.telescope(t.Type.Params, env)
		if t.Self != 0 {
			if t.Decreasing < 0 || t.Decreasing >= len(t.Type.Params) {
				v.fail("invalid decreasing parameter")
			}
			root := t.Type.Params[t.Decreasing]
			data, ok := v.k.Reduce(root.Type).(*DataType)
			if !ok {
				v.fail("recursion requires an inductive parameter")
			}
			inner = v.bind(inner, Parameter{ID: t.Self, Name: "self", Type: t.Type})
			v.guard(t.Body, t.Self, t.Decreasing, root.ID, data.Definition, map[uint64]bool{}, false)
		}
		v.check(t.Body, t.Type.Result, inner)
		return t.Type
	case *Application:
		ft, ok := v.k.Reduce(v.infer(t.Function, env)).(*FunctionType)
		if !ok || len(ft.Params) != len(t.Args) {
			v.fail("invalid core call arity")
		}
		substitutions := map[uint64]Term{}
		for i, p := range ft.Params {
			v.check(t.Args[i], v.k.Substitute(p.Type, substitutions), env)
			substitutions[p.ID] = t.Args[i]
		}
		return v.k.Substitute(ft.Result, substitutions)
	case Literal:
		switch t.Type {
		case "int":
			if _, ok := new(big.Int).SetString(t.Text, 10); !ok {
				v.fail("invalid integer")
			}
		case "bool":
			if t.Text != "true" && t.Text != "false" {
				v.fail("invalid boolean")
			}
		case "string":
		default:
			v.fail("invalid literal")
		}
		return t.Type
	case *Operation:
		return v.operation(t, env)
	case *MultipleType:
		for _, x := range t.Types {
			v.sort(x, env)
		}
		v.equal(t.Kind, v.k.MultipleType(t.Types).Kind)
		return t.Kind
	case *MultipleValue:
		v.sort(t.Type, env)
		typ, ok := v.k.Reduce(t.Type).(*MultipleType)
		if !ok || len(typ.Types) != len(t.Values) {
			v.fail("invalid result bundle")
		}
		for i, x := range t.Values {
			v.check(x, typ.Types[i], env)
		}
		return t.Type
	case *ResultProjection:
		typ, ok := v.k.Reduce(v.infer(t.Value, env)).(*MultipleType)
		if !ok || t.Index < 0 || t.Index >= len(typ.Types) {
			v.fail("invalid result projection")
		}
		v.equal(t.Type, typ.Types[t.Index])
		return typ.Types[t.Index]
	case *RecordType:
		inner := env
		kinds := []Term{}
		for _, p := range t.Fields {
			kinds = append(kinds, v.sort(p.Type, inner))
			inner = v.bind(inner, p)
		}
		v.sort(t.Kind, env)
		if !v.k.FitsSort(v.k.MaximumSort(kinds, 1), t.Kind) {
			v.fail("record universe too small")
		}
		return t.Kind
	case *RecordValue:
		v.sort(t.Type, env)
		typ, ok := v.k.Reduce(t.Type).(*RecordType)
		if !ok || len(typ.Fields) != len(t.Fields) {
			v.fail("invalid record value")
		}
		replacements := map[uint64]Term{}
		for i, p := range typ.Fields {
			v.check(t.Fields[i], v.k.Substitute(p.Type, replacements), env)
			replacements[p.ID] = t.Fields[i]
		}
		return t.Type
	case *FieldProjection:
		typ, ok := v.k.Reduce(v.infer(t.Value, env)).(*RecordType)
		if !ok || t.Index < 0 || t.Index >= len(typ.Fields) {
			v.fail("invalid field projection")
		}
		target := typ.Fields[t.Index].Type
		if !v.k.CanEliminate(typ, target) {
			v.fail("forbidden projection from Prop")
		}
		replacements := map[uint64]Term{}
		for i, p := range typ.Fields[:t.Index] {
			if !v.k.CanEliminate(typ, Universe(1)) && !v.k.CanEliminate(typ, p.Type) && v.k.TermHasVariable(target, p.ID) {
				v.fail("projection exposes a hidden witness")
			}
			replacements[p.ID] = &FieldProjection{Value: t.Value, Index: i, Type: v.k.Substitute(p.Type, replacements)}
		}
		result := v.k.Substitute(target, replacements)
		v.equal(t.Type, result)
		return result
	case *ArrayType:
		v.check(t.Length, Primitive("int"), env)
		kind := v.sort(t.Element, env)
		if n, ok := v.k.Reduce(t.Length).(Literal); ok {
			size, _ := new(big.Int).SetString(n.Text, 10)
			if size == nil || size.Sign() < 0 {
				v.fail("negative array length")
			}
		}
		v.equal(t.Kind, v.k.MaximumSort([]Term{kind}, 1))
		return t.Kind
	case *ArrayValue:
		v.sort(t.Type, env)
		v.equal(t.Type.Length, Literal{Type: "int", Text: fmt.Sprint(len(t.Values))})
		for _, x := range t.Values {
			v.check(x, t.Type.Element, env)
		}
		return t.Type
	case *ArrayProjection:
		typ, ok := v.k.Reduce(v.infer(t.Value, env)).(*ArrayType)
		if !ok {
			v.fail("invalid array projection")
		}
		v.check(t.Index, Primitive("int"), env)
		index, iok := v.k.Reduce(t.Index).(Literal)
		length, lok := v.k.Reduce(typ.Length).(Literal)
		i, a := new(big.Int).SetString(index.Text, 10)
		n, b := new(big.Int).SetString(length.Text, 10)
		if !iok || !lok || !a || !b || i.Sign() < 0 || i.Cmp(n) >= 0 {
			v.fail("array index is not provably in bounds")
		}
		v.equal(t.Type, typ.Element)
		return typ.Element
	case *DataType:
		v.definition(t.Definition)
		params := append(append([]Parameter{}, t.Definition.Params...), t.Definition.Indices...)
		if len(t.Args) != len(params) {
			v.fail("invalid data arity")
		}
		replacements := map[uint64]Term{}
		for i, p := range params {
			v.check(t.Args[i], v.k.Substitute(p.Type, replacements), env)
			replacements[p.ID] = t.Args[i]
		}
		return v.k.Substitute(t.Definition.Kind, replacements)
	case *ConstructorValue:
		v.sort(t.Type, env)
		if v.definitions[t.Type.Definition] != 2 || t.Constructor < 0 || t.Constructor >= len(t.Type.Definition.Constructors) {
			v.fail("invalid constructor")
		}
		payload, indices := v.k.ConstructorType(t.Type, t.Constructor)
		v.check(t.Payload, payload, env)
		if record, ok := payload.(*RecordType); ok {
			replacements := map[uint64]Term{}
			for i, p := range record.Fields {
				replacements[p.ID] = &FieldProjection{Value: t.Payload, Index: i, Type: v.k.Substitute(p.Type, replacements)}
			}
			indices = v.k.SubstituteList(indices, replacements)
		}
		v.equalList(indices, t.Type.Args[len(t.Type.Definition.Params):])
		return t.Type
	case *recursor:
		v.definition(t.Definition)
		if v.definitions[t.Definition] != 2 {
			v.fail("elimination during inductive definition")
		}
		v.sort(t.Type, env)
		canonical := v.k.MakeRecursor(t.Definition)
		v.equal(t.Type, canonical.Type)
		if canonical.UniverseParams != t.UniverseParams {
			v.fail("invalid recursor levels")
		}
		return canonical.Type
	case *Case:
		return v.caseTerm(t, env)
	}
	v.fail("unfinished or unsupported core term %T", t)
	return nil
}
func (v *verifier) equalList(a, b []Term) {
	if len(a) != len(b) {
		v.fail("core arity mismatch")
	}
	for i := range a {
		v.equal(a[i], b[i])
	}
}
func (v *verifier) operation(t *Operation, env verificationScope) Term {
	if len(t.Args) < 1 || len(t.Args) > 2 {
		v.fail("invalid operation arity")
	}
	operand, ok := v.k.Reduce(v.infer(t.Args[0], env)).(Primitive)
	if !ok {
		v.fail("invalid operation operand")
	}
	result := Term(operand)
	valid := false
	if len(t.Args) == 1 {
		valid = (operand == "bool" && t.Op == token.NOT) || (operand == "int" && (t.Op == token.ADD || t.Op == token.SUB || t.Op == token.XOR))
	} else {
		v.check(t.Args[1], operand, env)
		switch t.Op {
		case token.ADD:
			valid = operand == "int" || operand == "string"
		case token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
			valid = operand == "int"
		case token.LAND, token.LOR:
			valid = operand == "bool"
		case token.EQL, token.NEQ:
			valid = operand == "int" || operand == "string" || operand == "bool"
			result = Primitive("bool")
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			valid = operand == "int" || operand == "string"
			result = Primitive("bool")
		}
	}
	if !valid {
		v.fail("unsupported or partial core operation")
	}
	v.equal(t.Type, result)
	return result
}
