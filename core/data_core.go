package core

import (
	"fmt"
	"strings"
)

type RecordType struct {
	Fields []Parameter
	Kind   Term
}

type RecordValue struct {
	Type   Term
	Fields []Term
}
type FieldProjection struct {
	Value Term
	Index int
	Type  Term
}
type ArrayType struct{ Length, Element, Kind Term }
type ArrayValue struct {
	Type   *ArrayType
	Values []Term
}
type ArrayProjection struct{ Value, Index, Type Term }

// An inductive head is shared; applications supply its uniform parameters and indices.
type DataDefinition struct {
	ID              uint64
	Name            string
	Params, Indices []Parameter
	Constructors    []Constructor
	Kind            Term
	Complete        bool
	PositiveParams  []bool
}
type Constructor struct {
	Name    string
	Payload Term
	Indices []Term
}
type DataType struct {
	Definition *DataDefinition
	Args       []Term
}
type ConstructorValue struct {
	Type        *DataType
	Constructor int
	Payload     Term
}
type CaseArm struct {
	Params []Parameter
	Body   Term

	// SplitPayload binds the immediate record fields of a sum constructor.
	// Otherwise a sum arm binds its entire payload, even after specialization.
	SplitPayload bool
}
type Motive struct {
	Parameter Parameter
	Body      Term
}
type Case struct {
	Test   Term
	Motive Motive
	Arms   []CaseArm
}
type recursor struct {
	Definition     *DataDefinition
	Type           *FunctionType
	UniverseParams int
}

func (*RecordType) coreTerm()       {}
func (*RecordValue) coreTerm()      {}
func (*FieldProjection) coreTerm()  {}
func (*ArrayType) coreTerm()        {}
func (*ArrayValue) coreTerm()       {}
func (*ArrayProjection) coreTerm()  {}
func (*DataType) coreTerm()         {}
func (*ConstructorValue) coreTerm() {}
func (*Case) coreTerm()             {}
func (*recursor) coreTerm()         {}

func (k *Kernel) DataTypeOf(t Term) Term {
	switch t := t.(type) {
	case *RecordType:
		return t.Kind
	case *RecordValue:
		return t.Type
	case *FieldProjection:
		return t.Type
	case *ArrayType:
		return t.Kind
	case *ArrayValue:
		return t.Type
	case *ArrayProjection:
		return t.Type
	case *DataType:
		return k.Substitute(t.Definition.Kind, t.Arguments())
	case *ConstructorValue:
		return t.Type
	case *Case:
		return k.CaseType(t)
	case *recursor:
		return t.Type
	}
	return Unknown{}
}

func (t *DataType) Arguments() map[uint64]Term {
	result := map[uint64]Term{}
	params := append(append([]Parameter{}, t.Definition.Params...), t.Definition.Indices...)
	for i, param := range params {
		if i < len(t.Args) {
			result[param.ID] = t.Args[i]
		}
	}
	return result
}

func (k *Kernel) SubstituteRecord(t *RecordType, replacements map[uint64]Term) (*RecordType, map[uint64]Term) {
	active := map[uint64]Term{}
	for id, value := range replacements {
		active[id] = value
	}
	fields := make([]Parameter, len(t.Fields))
	for i, field := range t.Fields {
		fields[i] = Parameter{ID: FreshIdentity(), Name: field.Name, Type: k.Substitute(field.Type, active)}
		active[field.ID] = fields[i]
	}
	return &RecordType{Fields: fields, Kind: k.Substitute(t.Kind, replacements)}, active
}

func (k *Kernel) DataSubstitute(t Term, replacements map[uint64]Term) Term {
	switch t := t.(type) {
	case *RecordType:
		r, _ := k.SubstituteRecord(t, replacements)
		return r
	case *RecordValue:
		return &RecordValue{Type: k.Substitute(t.Type, replacements), Fields: k.SubstituteList(t.Fields, replacements)}
	case *FieldProjection:
		return &FieldProjection{Value: k.Substitute(t.Value, replacements), Index: t.Index, Type: k.Substitute(t.Type, replacements)}
	case *ArrayType:
		return &ArrayType{Length: k.Substitute(t.Length, replacements), Element: k.Substitute(t.Element, replacements), Kind: k.Substitute(t.Kind, replacements)}
	case *ArrayValue:
		typ := k.Substitute(t.Type, replacements).(*ArrayType)
		return &ArrayValue{Type: typ, Values: k.SubstituteList(t.Values, replacements)}
	case *ArrayProjection:
		return &ArrayProjection{Value: k.Substitute(t.Value, replacements), Index: k.Substitute(t.Index, replacements), Type: k.Substitute(t.Type, replacements)}
	case *DataType:
		return &DataType{Definition: t.Definition, Args: k.SubstituteList(t.Args, replacements)}
	case *ConstructorValue:
		return &ConstructorValue{Type: k.Substitute(t.Type, replacements).(*DataType), Constructor: t.Constructor, Payload: k.Substitute(t.Payload, replacements)}
	case *Case:
		arms := make([]CaseArm, len(t.Arms))
		for i, arm := range t.Arms {
			signature, active := k.SubstituteSignature(&FunctionType{Params: arm.Params, Result: k.CaseType(t)}, replacements)
			arms[i] = CaseArm{Params: signature.Params, Body: k.Substitute(arm.Body, active), SplitPayload: arm.SplitPayload}
		}
		parameter := Parameter{ID: FreshIdentity(), Name: t.Motive.Parameter.Name, Type: k.Substitute(t.Motive.Parameter.Type, replacements)}
		active := map[uint64]Term{}
		for id, value := range replacements {
			active[id] = value
		}
		active[t.Motive.Parameter.ID] = parameter
		return &Case{Test: k.Substitute(t.Test, replacements), Arms: arms,
			Motive: Motive{Parameter: parameter, Body: k.Substitute(t.Motive.Body, active)}}
	case *recursor:
		return &recursor{Definition: t.Definition, Type: k.Substitute(t.Type, replacements).(*FunctionType), UniverseParams: t.UniverseParams}
	}
	return Unknown{}
}

func (k *Kernel) DataEqual(left, right Term) bool {
	switch left := left.(type) {
	case *RecordType:
		right, ok := right.(*RecordType)
		if !ok || len(left.Fields) != len(right.Fields) || !k.Equal(left.Kind, right.Kind) {
			return false
		}
		renames := map[uint64]Term{}
		for i, field := range left.Fields {
			if field.Name != right.Fields[i].Name || !k.Equal(field.Type, k.Substitute(right.Fields[i].Type, renames)) {
				return false
			}
			renames[right.Fields[i].ID] = field
		}
		return true
	case *RecordValue:
		right, ok := right.(*RecordValue)
		return ok && k.Equal(left.Type, right.Type) && k.EqualList(left.Fields, right.Fields)
	case *FieldProjection:
		right, ok := right.(*FieldProjection)
		return ok && left.Index == right.Index && k.Equal(left.Value, right.Value)
	case *ArrayType:
		right, ok := right.(*ArrayType)
		return ok && k.Equal(left.Length, right.Length) && k.Equal(left.Element, right.Element)
	case *ArrayValue:
		right, ok := right.(*ArrayValue)
		return ok && k.Equal(left.Type, right.Type) && k.EqualList(left.Values, right.Values)
	case *ArrayProjection:
		right, ok := right.(*ArrayProjection)
		return ok && k.Equal(left.Value, right.Value) && k.Equal(left.Index, right.Index)
	case *DataType:
		right, ok := right.(*DataType)
		return ok && left.Definition.ID == right.Definition.ID && k.EqualList(left.Args, right.Args)
	case *ConstructorValue:
		right, ok := right.(*ConstructorValue)
		return ok && left.Constructor == right.Constructor && k.Equal(left.Type, right.Type) && k.Equal(left.Payload, right.Payload)
	case *recursor:
		right, ok := right.(*recursor)
		return ok && left.Definition.ID == right.Definition.ID && k.Equal(left.Type, right.Type)
	case *Case:
		right, ok := right.(*Case)
		if !ok || len(left.Arms) != len(right.Arms) || !k.Equal(left.Test, right.Test) || !k.Equal(&FunctionType{Params: []Parameter{left.Motive.Parameter}, Result: left.Motive.Body}, &FunctionType{Params: []Parameter{right.Motive.Parameter}, Result: right.Motive.Body}) {
			return false
		}
		for i, arm := range left.Arms {
			if arm.SplitPayload != right.Arms[i].SplitPayload {
				return false
			}
			if arm.Body == nil || right.Arms[i].Body == nil {
				if arm.Body != nil || right.Arms[i].Body != nil {
					return false
				}
				continue
			}
			if !k.Equal(&FunctionValue{Type: &FunctionType{Params: arm.Params, Result: k.CaseType(left)}, Body: arm.Body}, &FunctionValue{Type: &FunctionType{Params: right.Arms[i].Params, Result: k.CaseType(right)}, Body: right.Arms[i].Body}) {
				return false
			}
		}
		return true
	}
	return false
}

// Visit fields under their binders so inference cannot capture a record-local name.
func (k *Kernel) DataAllowed(t Term, metaID uint64, allowed, bound map[uint64]bool) bool {
	visit := func(t Term) bool { return k.Allowed(t, metaID, allowed, bound) }
	switch t := t.(type) {
	case *RecordType:
		return k.Allowed(&FunctionType{Params: t.Fields, Result: t.Kind}, metaID, allowed, bound)
	case *RecordValue:
		return visit(t.Type) && k.AllowedList(t.Fields, metaID, allowed, bound)
	case *FieldProjection:
		return visit(t.Value) && visit(t.Type)
	case *ArrayType:
		return visit(t.Length) && visit(t.Element) && visit(t.Kind)
	case *ArrayValue:
		return visit(t.Type) && k.AllowedList(t.Values, metaID, allowed, bound)
	case *ArrayProjection:
		return visit(t.Value) && visit(t.Index) && visit(t.Type)
	case *DataType:
		return k.AllowedList(t.Args, metaID, allowed, bound)
	case *ConstructorValue:
		return visit(t.Type) && visit(t.Payload)
	case *recursor:
		return visit(t.Type)
	case *Case:
		if !visit(t.Test) || !visit(&FunctionType{Params: []Parameter{t.Motive.Parameter}, Result: t.Motive.Body}) {
			return false
		}
		for _, arm := range t.Arms {
			if arm.Body != nil && !visit(&FunctionValue{Type: &FunctionType{Params: arm.Params, Result: k.CaseType(t)}, Body: arm.Body}) {
				return false
			}
		}
		return true
	}
	return false
}

func dataUncertain(t Term, flexible bool) bool {
	visit := func(t Term) bool { return Uncertainty(t, flexible) }
	switch t := t.(type) {
	case *RecordType:
		for _, f := range t.Fields {
			if visit(f.Type) {
				return true
			}
		}
		return visit(t.Kind)
	case *RecordValue:
		return visit(t.Type) || uncertainList(t.Fields, flexible)
	case *FieldProjection:
		return visit(t.Value) || visit(t.Type)
	case *ArrayType:
		return visit(t.Length) || visit(t.Element) || visit(t.Kind)
	case *ArrayValue:
		return visit(t.Type) || uncertainList(t.Values, flexible)
	case *ArrayProjection:
		return visit(t.Value) || visit(t.Index) || visit(t.Type)
	case *DataType:
		return uncertainList(t.Args, flexible)
	case *ConstructorValue:
		return visit(t.Type) || visit(t.Payload)
	case *recursor:
		return visit(t.Type)
	case *Case:
		if visit(t.Test) || visit(t.Motive.Parameter.Type) || visit(t.Motive.Body) {
			return true
		}
		for _, arm := range t.Arms {
			if arm.Body != nil && visit(arm.Body) {
				return true
			}
		}
	}
	return false
}

func (k *Kernel) FormatData(t Term, depth int) string {
	next := func(t Term) string { return k.Format(t, depth+1) }
	switch t := t.(type) {
	case *RecordType:
		fields := []string{}
		for _, f := range t.Fields {
			fields = append(fields, f.Name+" "+next(f.Type))
		}
		return "struct {" + strings.Join(fields, "; ") + "}"
	case *RecordValue:
		fields := []string{}
		for _, f := range t.Fields {
			fields = append(fields, next(f))
		}
		return next(t.Type) + "{" + strings.Join(fields, ", ") + "}"
	case *FieldProjection:
		if record, ok := k.Reduce(k.TypeOf(t.Value)).(*RecordType); ok && t.Index < len(record.Fields) {
			return next(t.Value) + "." + record.Fields[t.Index].Name
		}
		return "?"
	case *ArrayType:
		return "[" + next(t.Length) + "]" + next(t.Element)
	case *ArrayValue:
		values := []string{}
		for _, v := range t.Values {
			values = append(values, next(v))
		}
		return next(t.Type) + "{" + strings.Join(values, ", ") + "}"
	case *ArrayProjection:
		return next(t.Value) + "[" + next(t.Index) + "]"
	case *DataType:
		if len(t.Args) == 0 {
			return t.Definition.Name
		}
		args := []string{}
		for _, arg := range t.Args {
			args = append(args, next(arg))
		}
		return t.Definition.Name + "(" + strings.Join(args, ", ") + ")"
	case *ConstructorValue:
		return next(t.Type) + "{" + t.Type.Definition.Constructors[t.Constructor].Name + ": " + next(t.Payload) + "}"
	case *Case:
		var arms []string
		testType := k.Reduce(k.TypeOf(t.Test))
		for i, arm := range t.Arms {
			if arm.Body == nil {
				continue
			}
			names := make([]string, len(arm.Params))
			for j, param := range arm.Params {
				names[j] = param.Name
				if names[j] == "" {
					names[j] = "_"
				}
			}
			pattern := next(testType) + "{" + strings.Join(names, ", ") + "}"
			if testType == Primitive("bool") {
				pattern = fmt.Sprint(i == 1)
			} else if data, ok := testType.(*DataType); ok && i < len(data.Definition.Constructors) {
				payload := "{" + strings.Join(names, ", ") + "}"
				if !arm.SplitPayload && len(names) == 1 {
					payload = names[0]
				}
				pattern = next(testType) + "{" + data.Definition.Constructors[i].Name + ": " + payload + "}"
			}
			arms = append(arms, "case "+pattern+": "+next(arm.Body))
		}
		return "switch " + next(t.Test) + " { " + strings.Join(arms, "; ") + " }"
	case *recursor:
		return t.Definition.Name + ".Rec"
	}
	return fmt.Sprintf("?%T", t)
}
