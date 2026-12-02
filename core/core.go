package core

import (
	"go/token"
	"math/big"
	"strings"
	"sync/atomic"
)

var identities atomic.Uint64

func FreshIdentity() uint64 { return identities.Add(1) }

// Sort 0 is Prop; sort n+1 is Type(n).
type Term interface{ coreTerm() }
type Universe int
type Primitive string
type Unknown struct{}

type Variable struct {
	ID   uint64
	Name string
	Type Term
	Open bool
}

type Parameter = Variable

type FunctionType struct {
	Params []Parameter
	Result Term
	Kind   Term
}

type FunctionValue struct {
	Type       *FunctionType
	Body       Term
	Self       uint64
	Decreasing int
}

type Application struct {
	Function Term
	Args     []Term
}

// Multiple results form an ordered bundle, consumed by a return, call or binding.
type MultipleType struct {
	Types []Term
	Kind  Term
}

type MultipleValue struct {
	Values []Term
	Type   Term
}

type ResultProjection struct {
	Value Term
	Index int
	Type  Term
}

type Literal struct {
	Type Primitive
	Text string
}

type Operation struct {
	Op   token.Token
	Args []Term
	Type Term
}

type Hole struct {
	ID   uint64
	Type Term
}

// Metas are internal inference variables, distinct from user-written ? holes.
type Meta struct {
	ID       uint64
	Type     Term
	Solution Term
	Allowed  map[uint64]bool
	Locked   bool
}

func (Universe) coreTerm()          {}
func (Primitive) coreTerm()         {}
func (Unknown) coreTerm()           {}
func (Variable) coreTerm()          {}
func (*FunctionType) coreTerm()     {}
func (*FunctionValue) coreTerm()    {}
func (*Application) coreTerm()      {}
func (*MultipleType) coreTerm()     {}
func (*MultipleValue) coreTerm()    {}
func (*ResultProjection) coreTerm() {}
func (Literal) coreTerm()           {}
func (*Operation) coreTerm()        {}
func (*Hole) coreTerm()             {}
func (*Meta) coreTerm()             {}

// A bounded kernel keeps expensive conversion from blocking all later items.
type Kernel struct {
	Remaining   int
	Exhausted   bool
	Rigid       bool
	Definitions map[uint64]Term
	AssignGoal  func(*GoalReference, Term) bool
	formatTerm  bool
}

func (k *Kernel) Step() bool {
	if k.Remaining <= 0 {
		k.Exhausted = true
		return false
	}
	k.Remaining--
	return true
}

func (k *Kernel) Reduce(t Term) Term {
	for k.Step() {
		switch value := t.(type) {
		case *Reference:
			t = value.Value
		case *GoalReference:
			if value.Goal.Value == nil {
				return value
			}
			t = value.Goal.Value
			if len(value.Arguments) != 0 {
				t = k.Substitute(t, value.Arguments)
			}
		case Variable:
			if definition, ok := k.Definitions[value.ID]; ok {
				t = definition
			} else {
				return value
			}
		case *Let:
			t = k.Substitute(value.Body, map[uint64]Term{value.Binding.ID: value.Value})
		case *symbolicSort, *LevelPlus, *levelMaximum, *levelProduct:
			return k.ReduceLevel(value)
		case *Meta:
			if value.Solution == nil {
				return value
			}
			t = value.Solution
		case *Application:
			function := k.Reduce(value.Function)
			if lambda, ok := function.(*FunctionValue); ok && len(lambda.Type.Params) == len(value.Args) {
				if lambda.Self != 0 {
					if _, constructor := k.Reduce(value.Args[lambda.Decreasing]).(*ConstructorValue); !constructor {
						return &Application{Function: function, Args: value.Args}
					}
				}
				substitutions := make(map[uint64]Term, len(value.Args))
				for i, param := range lambda.Type.Params {
					substitutions[param.ID] = value.Args[i]
				}
				if lambda.Self != 0 {
					substitutions[lambda.Self] = lambda
				}
				t = k.Substitute(lambda.Body, substitutions)
			} else if rec, ok := function.(*recursor); ok && len(rec.Type.Params) == len(value.Args) {
				if result := k.ReduceRecursor(rec, value.Args); result != nil {
					t = result
				} else {
					return &Application{Function: function, Args: value.Args}
				}
			} else {
				return &Application{Function: function, Args: value.Args}
			}
		case *FieldProjection:
			base := k.Reduce(value.Value)
			if record, ok := base.(*RecordValue); ok && value.Index < len(record.Fields) {
				t = record.Fields[value.Index]
			} else {
				return &FieldProjection{Value: base, Index: value.Index, Type: value.Type}
			}
		case *ArrayProjection:
			base, index := k.Reduce(value.Value), k.Reduce(value.Index)
			if array, ok := base.(*ArrayValue); ok {
				if n, ok := index.(Literal); ok {
					if i, ok := new(big.Int).SetString(n.Text, 10); ok && i.IsInt64() && i.Sign() >= 0 && i.Int64() < int64(len(array.Values)) {
						t = array.Values[i.Int64()]
						continue
					}
				}
			}
			return &ArrayProjection{Value: base, Index: index, Type: value.Type}
		case *Case:
			base := k.Reduce(value.Test)
			if boolean, ok := base.(Literal); ok && boolean.Type == "bool" && len(value.Arms) == 2 {
				index := 0
				if boolean.Text == "true" {
					index = 1
				}
				t = value.Arms[index].Body
				continue
			}
			if record, ok := base.(*RecordValue); ok && len(value.Arms) == 1 {
				arm := value.Arms[0]
				if len(arm.Params) != len(record.Fields) {
					return Unknown{}
				}
				replacements := map[uint64]Term{}
				for i, param := range arm.Params {
					replacements[param.ID] = record.Fields[i]
				}
				t = k.Substitute(arm.Body, replacements)
				continue
			}
			if constructor, ok := base.(*ConstructorValue); ok && constructor.Constructor >= 0 && constructor.Constructor < len(value.Arms) {
				arm := value.Arms[constructor.Constructor]
				if arm.Body == nil {
					return Unknown{}
				}
				args := []Term{constructor.Payload}
				if arm.SplitPayload {
					record, ok := k.Reduce(k.TypeOf(constructor.Payload)).(*RecordType)
					if !ok {
						return Unknown{}
					}
					args, _ = k.projectRecord(record, constructor.Payload, nil)
				}
				if len(args) != len(arm.Params) {
					return Unknown{}
				}
				replacements := map[uint64]Term{}
				for i, p := range arm.Params {
					replacements[p.ID] = args[i]
				}
				t = k.Substitute(arm.Body, replacements)
			} else {
				return &Case{Test: base, Arms: value.Arms, Motive: value.Motive}
			}
		case *ResultProjection:
			result := k.Reduce(value.Value)
			if results, ok := result.(*MultipleValue); ok && value.Index >= 0 && value.Index < len(results.Values) {
				t = results.Values[value.Index]
			} else {
				return &ResultProjection{Value: result, Index: value.Index, Type: value.Type}
			}
		case *Operation:
			args := make([]Term, len(value.Args))
			for i, arg := range value.Args {
				args[i] = k.Reduce(arg)
			}
			if folded := fold(value.Op, args); folded != nil {
				return folded
			}
			return &Operation{Op: value.Op, Args: args, Type: value.Type}
		default:
			if t == nil {
				return Unknown{}
			}
			return t
		}
	}
	return Unknown{}
}

func (k *Kernel) FunctionType(params []Parameter, result Term) *FunctionType {
	var kind Term = Unknown{}
	if level, ok := k.SortLevel(k.TypeOf(result)); ok {
		var domains []Term
		for _, param := range params {
			domain, ok := k.SortLevel(k.TypeOf(param.Type))
			if !ok {
				return &FunctionType{Params: params, Result: result, Kind: Unknown{}}
			}
			domains = append(domains, domain)
		}
		kind = k.SortTerm(&levelProduct{Domains: domains, Result: level})
	}
	return &FunctionType{Params: params, Result: result, Kind: kind}
}

func (k *Kernel) TypeOf(t Term) Term {
	if !k.Step() {
		return Unknown{}
	}
	switch t := k.Reduce(t).(type) {
	case Universe:
		return t + 1
	case *symbolicSort:
		return k.SortTerm(&LevelPlus{Base: t.Level, Offset: 1})
	case LevelConstant, *LevelPlus, *levelMaximum, *levelProduct:
		return Primitive("Level")
	case Primitive:
		return Universe(1)
	case Variable:
		return t.Type
	case Literal:
		return t.Type
	case *Hole:
		return t.Type
	case *GoalReference:
		return k.Substitute(t.Goal.Type, t.Arguments)
	case *Meta:
		return t.Type
	case *FunctionType:
		return t.Kind
	case *FunctionValue:
		return t.Type
	case *MultipleType:
		return t.Kind
	case *MultipleValue:
		return t.Type
	case *ResultProjection:
		return t.Type
	case *Operation:
		return t.Type
	case *Application:
		if typ, ok := k.Reduce(k.TypeOf(t.Function)).(*FunctionType); ok && len(typ.Params) == len(t.Args) {
			substitutions := make(map[uint64]Term, len(t.Args))
			for i, param := range typ.Params {
				substitutions[param.ID] = t.Args[i]
			}
			return k.Substitute(typ.Result, substitutions)
		}
	case *RecordType, *RecordValue, *FieldProjection, *ArrayType, *ArrayValue, *ArrayProjection, *DataType, *ConstructorValue, *Case, *recursor:
		return k.DataTypeOf(t)
	}
	return Unknown{}
}

func (k *Kernel) Substitute(t Term, replacements map[uint64]Term) Term {
	if !k.Step() {
		return Unknown{}
	}
	switch t := t.(type) {
	case *Reference:
		return t
	case *Let:
		signature, active := k.SubstituteSignature(&FunctionType{Params: []Parameter{t.Binding}, Result: Unknown{}}, replacements)
		return &Let{Binding: signature.Params[0], Value: k.Substitute(t.Value, replacements), Body: k.Substitute(t.Body, active)}
	case Variable:
		if value, ok := replacements[t.ID]; ok {
			return value
		}
		return Variable{ID: t.ID, Name: t.Name, Type: k.Substitute(t.Type, replacements), Open: t.Open}
	case *Meta:
		if t.Solution != nil {
			return k.Substitute(t.Solution, replacements)
		}
		return t
	case *Hole:
		return &Hole{ID: t.ID, Type: k.Substitute(t.Type, replacements)}
	case *GoalReference:
		return k.substituteGoal(t, replacements)
	case *FunctionType:
		typ, _ := k.SubstituteSignature(t, replacements)
		return typ
	case *FunctionValue:
		typ, active := k.SubstituteSignature(t.Type, replacements)
		self := t.Self
		if self != 0 {
			self = FreshIdentity()
			active[t.Self] = Variable{ID: self, Name: "self", Type: typ}
		}
		return &FunctionValue{Type: typ, Body: k.Substitute(t.Body, active), Self: self, Decreasing: t.Decreasing}
	case *Application:
		return &Application{Function: k.Substitute(t.Function, replacements), Args: k.SubstituteList(t.Args, replacements)}
	case *MultipleType:
		return &MultipleType{Types: k.SubstituteList(t.Types, replacements), Kind: t.Kind}
	case *MultipleValue:
		return &MultipleValue{Values: k.SubstituteList(t.Values, replacements), Type: k.Substitute(t.Type, replacements)}
	case *ResultProjection:
		return &ResultProjection{Value: k.Substitute(t.Value, replacements), Index: t.Index, Type: k.Substitute(t.Type, replacements)}
	case *Operation:
		return &Operation{Op: t.Op, Args: k.SubstituteList(t.Args, replacements), Type: k.Substitute(t.Type, replacements)}
	case *symbolicSort, *LevelPlus, *levelMaximum, *levelProduct:
		return k.LevelSubstitute(t, replacements)
	case *RecordType, *RecordValue, *FieldProjection, *ArrayType, *ArrayValue, *ArrayProjection, *DataType, *ConstructorValue, *Case, *recursor:
		return k.DataSubstitute(t, replacements)
	default:
		return t
	}
}

func (k *Kernel) SubstituteList(values []Term, replacements map[uint64]Term) []Term {
	result := make([]Term, len(values))
	for i, value := range values {
		result[i] = k.Substitute(value, replacements)
	}
	return result
}

func (k *Kernel) MultipleType(types []Term) *MultipleType {
	var kinds []Term
	for _, typ := range types {
		kind := k.Reduce(k.TypeOf(typ))
		if _, ok := k.SortLevel(kind); !ok {
			return &MultipleType{Types: types, Kind: Unknown{}}
		}
		kinds = append(kinds, kind)
	}
	return &MultipleType{Types: types, Kind: k.MaximumSort(kinds, 0)}
}

func (k *Kernel) SubstituteSignature(typ *FunctionType, replacements map[uint64]Term) (*FunctionType, map[uint64]Term) {
	active := make(map[uint64]Term, len(replacements)+len(typ.Params))
	for id, value := range replacements {
		active[id] = value
	}
	params := make([]Parameter, len(typ.Params))
	for i, param := range typ.Params {
		// Fresh binders also prevent capture when a definition is used twice.
		params[i] = Parameter{ID: FreshIdentity(), Name: param.Name, Type: k.Substitute(param.Type, active)}
		active[param.ID] = params[i]
	}
	return &FunctionType{Params: params, Result: k.Substitute(typ.Result, active), Kind: k.Substitute(typ.Kind, active)}, active
}

func (k *Kernel) Equal(left, right Term) bool {
	if !k.Step() {
		return false
	}
	left, right = k.Reduce(left), k.Reduce(right)
	if !k.Rigid && k.AssignGoal != nil {
		if ref, ok := left.(*GoalReference); ok && ref.Goal.Value == nil {
			other, same := right.(*GoalReference)
			if (!same || other.Goal != ref.Goal) && k.AssignGoal(ref, right) {
				return true
			}
		}
		if ref, ok := right.(*GoalReference); ok && ref.Goal.Value == nil {
			other, same := left.(*GoalReference)
			if (!same || other.Goal != ref.Goal) && k.AssignGoal(ref, left) {
				return true
			}
		}
	}
	if l, ok := k.SortLevel(left); ok {
		if r, ok := k.SortLevel(right); ok {
			return k.EqualLevels(l, r)
		}
	}
	if m, ok := left.(*Meta); ok && !m.Locked && !k.Rigid {
		return k.Solve(m, right)
	}
	if m, ok := right.(*Meta); ok && !m.Locked && !k.Rigid {
		return k.Solve(m, left)
	}

	// Proofs are interchangeable only after their proposition types agree.
	typ := k.TypeOf(left)
	if sort, ok := k.Reduce(k.TypeOf(typ)).(Universe); ok && sort == 0 && k.Equal(typ, k.TypeOf(right)) {
		return true
	}
	switch left := left.(type) {
	case LevelConstant, *LevelPlus, *levelMaximum, *levelProduct:
		return k.EqualLevels(left, right)
	case Universe:
		other, ok := right.(Universe)
		return ok && left == other
	case Primitive:
		other, ok := right.(Primitive)
		return ok && left == other
	case Variable:
		other, ok := right.(Variable)
		return ok && left.ID == other.ID
	case Literal:
		other, ok := right.(Literal)
		return ok && left == other
	case *Hole:
		other, ok := right.(*Hole)
		return ok && left.ID == other.ID
	case *GoalReference:
		other, ok := right.(*GoalReference)
		if !ok || left.Goal != other.Goal {
			return false
		}
		for _, v := range left.Goal.Context {
			var l, r Term = v, v
			if arg, exists := left.Arguments[v.ID]; exists {
				l = arg
			}
			if arg, exists := other.Arguments[v.ID]; exists {
				r = arg
			}
			if !k.Equal(l, r) {
				return false
			}
		}
		return true
	case *Meta:
		other, ok := right.(*Meta)
		return ok && left.ID == other.ID
	case *FunctionType:
		other, ok := right.(*FunctionType)
		if !ok || len(left.Params) != len(other.Params) {
			return false
		}
		renames := make(map[uint64]Term, len(left.Params))
		for i, param := range left.Params {
			if !k.Equal(param.Type, k.Substitute(other.Params[i].Type, renames)) {
				return false
			}
			renames[other.Params[i].ID] = param
		}
		return k.Equal(left.Result, k.Substitute(other.Result, renames))
	case *FunctionValue:
		other, ok := right.(*FunctionValue)
		if !ok || (left.Self == 0) != (other.Self == 0) || left.Decreasing != other.Decreasing || !k.Equal(left.Type, other.Type) {
			return false
		}
		renames := make(map[uint64]Term, len(left.Type.Params))
		for i, param := range left.Type.Params {
			renames[other.Type.Params[i].ID] = param
		}
		if left.Self != 0 {
			renames[other.Self] = Variable{ID: left.Self, Name: "self", Type: left.Type}
		}
		return k.Equal(left.Body, k.Substitute(other.Body, renames))
	case *Application:
		other, ok := right.(*Application)
		return ok && k.Equal(left.Function, other.Function) && k.EqualList(left.Args, other.Args)
	case *MultipleType:
		other, ok := right.(*MultipleType)
		return ok && k.EqualList(left.Types, other.Types)
	case *MultipleValue:
		other, ok := right.(*MultipleValue)
		return ok && k.Equal(left.Type, other.Type) && k.EqualList(left.Values, other.Values)
	case *ResultProjection:
		other, ok := right.(*ResultProjection)
		return ok && left.Index == other.Index && k.Equal(left.Value, other.Value)
	case *Operation:
		other, ok := right.(*Operation)
		return ok && left.Op == other.Op && k.EqualList(left.Args, other.Args)
	case *RecordType, *RecordValue, *FieldProjection, *ArrayType, *ArrayValue, *ArrayProjection, *DataType, *ConstructorValue, *Case, *recursor:
		return k.DataEqual(left, right)
	}
	return false
}

func (k *Kernel) EqualList(left, right []Term) bool {
	if len(left) != len(right) {
		return false
	}
	for i := range left {
		if !k.Equal(left[i], right[i]) {
			return false
		}
	}
	return true
}

func (k *Kernel) Solve(m *Meta, value Term) bool {
	if other, ok := value.(*Meta); ok && other.ID == m.ID {
		return true
	}
	if !k.Allowed(value, m.ID, m.Allowed, nil) || Uncertain(value) {
		return false
	}
	kind := k.TypeOf(value)
	if _, open := m.Type.(Unknown); open {
		if _, isType := k.SortLevel(kind); !isType {
			return false
		}
		m.Type = kind
	} else if !k.Equal(m.Type, kind) {
		return false
	}
	m.Solution = value
	return true
}

func (k *Kernel) Allowed(t Term, metaID uint64, allowed map[uint64]bool, bound map[uint64]bool) bool {
	if !k.Step() {
		return false
	}
	switch t := t.(type) {
	case *Reference:
		return k.Allowed(t.Value, metaID, allowed, nil) && k.Allowed(t.Type, metaID, allowed, nil)
	case *Let:
		if !k.Allowed(t.Binding.Type, metaID, allowed, bound) || !k.Allowed(t.Value, metaID, allowed, bound) {
			return false
		}
		inner := map[uint64]bool{}
		for id, b := range bound {
			inner[id] = b
		}
		inner[t.Binding.ID] = true
		return k.Allowed(t.Body, metaID, allowed, inner)
	case Variable:
		return !t.Open && (allowed[t.ID] || bound[t.ID])
	case *Meta:
		if t.ID == metaID {
			return false
		}
		return t.Solution != nil && k.Allowed(t.Solution, metaID, allowed, bound)
	case *FunctionType:
		inner := make(map[uint64]bool, len(bound)+len(t.Params))
		for id, present := range bound {
			inner[id] = present
		}
		for _, param := range t.Params {
			if !k.Allowed(param.Type, metaID, allowed, inner) {
				return false
			}
			inner[param.ID] = true
		}
		return k.Allowed(t.Result, metaID, allowed, inner)
	case *FunctionValue:
		if !k.Allowed(t.Type, metaID, allowed, bound) {
			return false
		}
		inner := make(map[uint64]bool, len(bound)+len(t.Type.Params))
		for id, present := range bound {
			inner[id] = present
		}
		for _, param := range t.Type.Params {
			inner[param.ID] = true
		}
		if t.Self != 0 {
			inner[t.Self] = true
		}
		return k.Allowed(t.Body, metaID, allowed, inner)
	case *Application:
		return k.Allowed(t.Function, metaID, allowed, bound) && k.AllowedList(t.Args, metaID, allowed, bound)
	case *MultipleType:
		return k.AllowedList(t.Types, metaID, allowed, bound)
	case *MultipleValue:
		return k.Allowed(t.Type, metaID, allowed, bound) && k.AllowedList(t.Values, metaID, allowed, bound)
	case *ResultProjection:
		return k.Allowed(t.Value, metaID, allowed, bound) && k.Allowed(t.Type, metaID, allowed, bound)
	case *Operation:
		return k.AllowedList(t.Args, metaID, allowed, bound)
	case *Hole, Unknown:
		return false
	case *GoalReference:
		return k.goalAllowed(t, metaID, allowed, bound)
	case *symbolicSort, *LevelPlus, *levelMaximum, *levelProduct:
		return k.AllowedList(levelChildren(t), metaID, allowed, bound)
	case *RecordType, *RecordValue, *FieldProjection, *ArrayType, *ArrayValue, *ArrayProjection, *DataType, *ConstructorValue, *Case, *recursor:
		return k.DataAllowed(t, metaID, allowed, bound)
	}
	return true
}

func (k *Kernel) AllowedList(values []Term, metaID uint64, allowed, bound map[uint64]bool) bool {
	for _, value := range values {
		if !k.Allowed(value, metaID, allowed, bound) {
			return false
		}
	}
	return true
}

func Uncertain(t Term) bool { return Uncertainty(t, true) }

func Uncertainty(t Term, includeFlexible bool) bool {
	switch t := t.(type) {
	case *Reference:
		return Uncertainty(t.Type, includeFlexible) || Uncertainty(t.Value, includeFlexible)
	case *Let:
		return Uncertainty(t.Binding.Type, includeFlexible) || Uncertainty(t.Value, includeFlexible) || Uncertainty(t.Body, includeFlexible)
	case nil, Unknown, *Hole:
		return true
	case *GoalReference:
		return t.Goal.Value == nil || Uncertainty(t.Goal.Value, includeFlexible)
	case Variable:
		return t.Open
	case *Meta:
		if t.Solution == nil {
			return includeFlexible || t.Locked
		}
		return Uncertainty(t.Solution, includeFlexible)
	case *FunctionType:
		for _, param := range t.Params {
			if Uncertainty(param.Type, includeFlexible) {
				return true
			}
		}
		return Uncertainty(t.Result, includeFlexible)
	case *FunctionValue:
		return Uncertainty(t.Type, includeFlexible) || Uncertainty(t.Body, includeFlexible)
	case *Application:
		return Uncertainty(t.Function, includeFlexible) || uncertainList(t.Args, includeFlexible)
	case *MultipleType:
		return uncertainList(t.Types, includeFlexible)
	case *MultipleValue:
		return Uncertainty(t.Type, includeFlexible) || uncertainList(t.Values, includeFlexible)
	case *ResultProjection:
		return Uncertainty(t.Value, includeFlexible) || Uncertainty(t.Type, includeFlexible)
	case *Operation:
		return uncertainList(t.Args, includeFlexible)
	case *symbolicSort, *LevelPlus, *levelMaximum, *levelProduct:
		return uncertainList(levelChildren(t), includeFlexible)
	case *RecordType, *RecordValue, *FieldProjection, *ArrayType, *ArrayValue, *ArrayProjection, *DataType, *ConstructorValue, *Case, *recursor:
		return dataUncertain(t, includeFlexible)
	}
	return false
}

func uncertainList(values []Term, includeFlexible bool) bool {
	for _, value := range values {
		if Uncertainty(value, includeFlexible) {
			return true
		}
	}
	return false
}

func fold(op token.Token, args []Term) Term {
	values := make([]Literal, len(args))
	for i, arg := range args {
		value, ok := arg.(Literal)
		if !ok {
			return nil
		}
		values[i] = value
	}
	if len(values) == 0 {
		return nil
	}
	a := values[0]
	boolean := func(value bool) Term {
		if value {
			return Literal{Type: "bool", Text: "true"}
		}
		return Literal{Type: "bool", Text: "false"}
	}
	if len(values) == 1 {
		if a.Type == "bool" && op == token.NOT {
			return boolean(a.Text == "false")
		}
		if a.Type == "int" {
			x, ok := new(big.Int).SetString(a.Text, 10)
			if !ok {
				return nil
			}
			switch op {
			case token.ADD:
				return a
			case token.SUB:
				return Literal{Type: "int", Text: x.Neg(x).String()}
			case token.XOR:
				return Literal{Type: "int", Text: x.Not(x).String()}
			}
		}
		return nil
	}
	b := values[1]
	if a.Type != b.Type {
		return nil
	}
	if op == token.EQL || op == token.NEQ {
		return boolean((a.Text == b.Text) == (op == token.EQL))
	}
	if a.Type == "bool" {
		switch op {
		case token.LAND:
			return boolean(a.Text == "true" && b.Text == "true")
		case token.LOR:
			return boolean(a.Text == "true" || b.Text == "true")
		}
	}
	comparison := 0
	if a.Type == "string" {
		if op == token.ADD {
			return Literal{Type: "string", Text: a.Text + b.Text}
		}
		comparison = strings.Compare(a.Text, b.Text)
	} else if a.Type == "int" {
		x, xOK := new(big.Int).SetString(a.Text, 10)
		y, yOK := new(big.Int).SetString(b.Text, 10)
		if !xOK || !yOK {
			return nil
		}
		comparison = x.Cmp(y)
		switch op {
		case token.ADD:
			return Literal{Type: "int", Text: x.Add(x, y).String()}
		case token.SUB:
			return Literal{Type: "int", Text: x.Sub(x, y).String()}
		case token.MUL:
			return Literal{Type: "int", Text: x.Mul(x, y).String()}
		case token.AND:
			return Literal{Type: "int", Text: x.And(x, y).String()}
		case token.OR:
			return Literal{Type: "int", Text: x.Or(x, y).String()}
		case token.XOR:
			return Literal{Type: "int", Text: x.Xor(x, y).String()}
		case token.AND_NOT:
			return Literal{Type: "int", Text: x.AndNot(x, y).String()}
		}
	} else {
		return nil
	}
	switch op {
	case token.LSS:
		return boolean(comparison < 0)
	case token.LEQ:
		return boolean(comparison <= 0)
	case token.GTR:
		return boolean(comparison > 0)
	case token.GEQ:
		return boolean(comparison >= 0)
	}
	return nil
}
