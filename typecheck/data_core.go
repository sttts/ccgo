package typecheck

import (
	"fmt"
	"strings"
)

type recordType struct {
	fields []parameter
	kind   term
}

type recordValue struct {
	typ    term
	fields []term
}
type fieldProjection struct {
	value term
	index int
	typ   term
}
type arrayType struct{ length, element, kind term }
type arrayValue struct {
	typ    *arrayType
	values []term
}
type arrayProjection struct{ value, index, typ term }

// An inductive head is shared; applications supply its uniform parameters and indices.
type dataDefinition struct {
	id              uint64
	name            string
	params, indices []parameter
	constructors    []constructor
	kind            term
	complete        bool
	positiveParams  []bool
}
type constructor struct {
	name    string
	payload term
	indices []term
}
type dataType struct {
	definition *dataDefinition
	args       []term
}
type constructorValue struct {
	typ         *dataType
	constructor int
	payload     term
}
type matchArm struct {
	params []parameter
	body   term
}
type matchValue struct {
	test term
	arms []matchArm
	typ  term
}
type recursor struct {
	definition     *dataDefinition
	typ            *functionType
	universeParams int
}

func (*recordType) coreTerm()       {}
func (*recordValue) coreTerm()      {}
func (*fieldProjection) coreTerm()  {}
func (*arrayType) coreTerm()        {}
func (*arrayValue) coreTerm()       {}
func (*arrayProjection) coreTerm()  {}
func (*dataType) coreTerm()         {}
func (*constructorValue) coreTerm() {}
func (*matchValue) coreTerm()       {}
func (*recursor) coreTerm()         {}

func (k *kernel) dataTypeOf(t term) term {
	switch t := t.(type) {
	case *recordType:
		return t.kind
	case *recordValue:
		return t.typ
	case *fieldProjection:
		return t.typ
	case *arrayType:
		return t.kind
	case *arrayValue:
		return t.typ
	case *arrayProjection:
		return t.typ
	case *dataType:
		return k.substitute(t.definition.kind, t.arguments())
	case *constructorValue:
		return t.typ
	case *matchValue:
		return t.typ
	case *recursor:
		return t.typ
	}
	return unknown{}
}

func (t *dataType) arguments() map[uint64]term {
	result := map[uint64]term{}
	params := append(append([]parameter{}, t.definition.params...), t.definition.indices...)
	for i, param := range params {
		if i < len(t.args) {
			result[param.id] = t.args[i]
		}
	}
	return result
}

func (k *kernel) substituteRecord(t *recordType, replacements map[uint64]term) (*recordType, map[uint64]term) {
	active := map[uint64]term{}
	for id, value := range replacements {
		active[id] = value
	}
	fields := make([]parameter, len(t.fields))
	for i, field := range t.fields {
		fields[i] = parameter{id: freshIdentity(), name: field.name, typ: k.substitute(field.typ, active)}
		active[field.id] = fields[i]
	}
	return &recordType{fields: fields, kind: k.substitute(t.kind, replacements)}, active
}

func (k *kernel) dataSubstitute(t term, replacements map[uint64]term) term {
	switch t := t.(type) {
	case *recordType:
		r, _ := k.substituteRecord(t, replacements)
		return r
	case *recordValue:
		return &recordValue{typ: k.substitute(t.typ, replacements), fields: k.substituteList(t.fields, replacements)}
	case *fieldProjection:
		return &fieldProjection{value: k.substitute(t.value, replacements), index: t.index, typ: k.substitute(t.typ, replacements)}
	case *arrayType:
		return &arrayType{length: k.substitute(t.length, replacements), element: k.substitute(t.element, replacements), kind: k.substitute(t.kind, replacements)}
	case *arrayValue:
		typ := k.substitute(t.typ, replacements).(*arrayType)
		return &arrayValue{typ: typ, values: k.substituteList(t.values, replacements)}
	case *arrayProjection:
		return &arrayProjection{value: k.substitute(t.value, replacements), index: k.substitute(t.index, replacements), typ: k.substitute(t.typ, replacements)}
	case *dataType:
		return &dataType{definition: t.definition, args: k.substituteList(t.args, replacements)}
	case *constructorValue:
		return &constructorValue{typ: k.substitute(t.typ, replacements).(*dataType), constructor: t.constructor, payload: k.substitute(t.payload, replacements)}
	case *matchValue:
		arms := make([]matchArm, len(t.arms))
		for i, arm := range t.arms {
			signature, active := k.substituteSignature(&functionType{params: arm.params, result: t.typ}, replacements)
			arms[i] = matchArm{params: signature.params, body: k.substitute(arm.body, active)}
		}
		return &matchValue{test: k.substitute(t.test, replacements), arms: arms, typ: k.substitute(t.typ, replacements)}
	case *recursor:
		return &recursor{definition: t.definition, typ: k.substitute(t.typ, replacements).(*functionType), universeParams: t.universeParams}
	}
	return unknown{}
}

func (k *kernel) dataEqual(left, right term) bool {
	switch left := left.(type) {
	case *recordType:
		right, ok := right.(*recordType)
		if !ok || len(left.fields) != len(right.fields) || !k.equal(left.kind, right.kind) {
			return false
		}
		renames := map[uint64]term{}
		for i, field := range left.fields {
			if field.name != right.fields[i].name || !k.equal(field.typ, k.substitute(right.fields[i].typ, renames)) {
				return false
			}
			renames[right.fields[i].id] = field
		}
		return true
	case *recordValue:
		right, ok := right.(*recordValue)
		return ok && k.equal(left.typ, right.typ) && k.equalList(left.fields, right.fields)
	case *fieldProjection:
		right, ok := right.(*fieldProjection)
		return ok && left.index == right.index && k.equal(left.value, right.value)
	case *arrayType:
		right, ok := right.(*arrayType)
		return ok && k.equal(left.length, right.length) && k.equal(left.element, right.element)
	case *arrayValue:
		right, ok := right.(*arrayValue)
		return ok && k.equal(left.typ, right.typ) && k.equalList(left.values, right.values)
	case *arrayProjection:
		right, ok := right.(*arrayProjection)
		return ok && k.equal(left.value, right.value) && k.equal(left.index, right.index)
	case *dataType:
		right, ok := right.(*dataType)
		return ok && left.definition.id == right.definition.id && k.equalList(left.args, right.args)
	case *constructorValue:
		right, ok := right.(*constructorValue)
		return ok && left.constructor == right.constructor && k.equal(left.typ, right.typ) && k.equal(left.payload, right.payload)
	case *recursor:
		right, ok := right.(*recursor)
		return ok && left.definition.id == right.definition.id && k.equal(left.typ, right.typ)
	case *matchValue:
		right, ok := right.(*matchValue)
		if !ok || len(left.arms) != len(right.arms) || !k.equal(left.test, right.test) {
			return false
		}
		for i, arm := range left.arms {
			if arm.body == nil || right.arms[i].body == nil {
				if arm.body != nil || right.arms[i].body != nil {
					return false
				}
				continue
			}
			if !k.equal(&functionValue{typ: &functionType{params: arm.params, result: left.typ}, body: arm.body}, &functionValue{typ: &functionType{params: right.arms[i].params, result: right.typ}, body: right.arms[i].body}) {
				return false
			}
		}
		return true
	}
	return false
}

// Visit fields under their binders so inference cannot capture a record-local name.
func (k *kernel) dataAllowed(t term, metaID uint64, allowed, bound map[uint64]bool) bool {
	visit := func(t term) bool { return k.allowed(t, metaID, allowed, bound) }
	switch t := t.(type) {
	case *recordType:
		return k.allowed(&functionType{params: t.fields, result: t.kind}, metaID, allowed, bound)
	case *recordValue:
		return visit(t.typ) && k.allowedList(t.fields, metaID, allowed, bound)
	case *fieldProjection:
		return visit(t.value) && visit(t.typ)
	case *arrayType:
		return visit(t.length) && visit(t.element) && visit(t.kind)
	case *arrayValue:
		return visit(t.typ) && k.allowedList(t.values, metaID, allowed, bound)
	case *arrayProjection:
		return visit(t.value) && visit(t.index) && visit(t.typ)
	case *dataType:
		return k.allowedList(t.args, metaID, allowed, bound)
	case *constructorValue:
		return visit(t.typ) && visit(t.payload)
	case *recursor:
		return visit(t.typ)
	case *matchValue:
		if !visit(t.test) || !visit(t.typ) {
			return false
		}
		for _, arm := range t.arms {
			if arm.body != nil && !visit(&functionValue{typ: &functionType{params: arm.params, result: t.typ}, body: arm.body}) {
				return false
			}
		}
		return true
	}
	return false
}

func dataUncertain(t term, flexible bool) bool {
	visit := func(t term) bool { return uncertainty(t, flexible) }
	switch t := t.(type) {
	case *recordType:
		for _, f := range t.fields {
			if visit(f.typ) {
				return true
			}
		}
		return visit(t.kind)
	case *recordValue:
		return visit(t.typ) || uncertainList(t.fields, flexible)
	case *fieldProjection:
		return visit(t.value) || visit(t.typ)
	case *arrayType:
		return visit(t.length) || visit(t.element) || visit(t.kind)
	case *arrayValue:
		return visit(t.typ) || uncertainList(t.values, flexible)
	case *arrayProjection:
		return visit(t.value) || visit(t.index) || visit(t.typ)
	case *dataType:
		return uncertainList(t.args, flexible)
	case *constructorValue:
		return visit(t.typ) || visit(t.payload)
	case *recursor:
		return visit(t.typ)
	case *matchValue:
		if visit(t.test) || visit(t.typ) {
			return true
		}
		for _, arm := range t.arms {
			if arm.body != nil && visit(arm.body) {
				return true
			}
		}
	}
	return false
}

func (k *kernel) formatData(t term, depth int) string {
	next := func(t term) string { return k.format(t, depth+1) }
	switch t := t.(type) {
	case *recordType:
		fields := []string{}
		for _, f := range t.fields {
			fields = append(fields, f.name+" "+next(f.typ))
		}
		return "struct {" + strings.Join(fields, "; ") + "}"
	case *recordValue:
		fields := []string{}
		for _, f := range t.fields {
			fields = append(fields, next(f))
		}
		return next(t.typ) + "{" + strings.Join(fields, ", ") + "}"
	case *fieldProjection:
		if record, ok := k.reduce(k.typeOf(t.value)).(*recordType); ok && t.index < len(record.fields) {
			return next(t.value) + "." + record.fields[t.index].name
		}
		return "?"
	case *arrayType:
		return "[" + next(t.length) + "]" + next(t.element)
	case *arrayValue:
		values := []string{}
		for _, v := range t.values {
			values = append(values, next(v))
		}
		return next(t.typ) + "{" + strings.Join(values, ", ") + "}"
	case *arrayProjection:
		return next(t.value) + "[" + next(t.index) + "]"
	case *dataType:
		if len(t.args) == 0 {
			return t.definition.name
		}
		args := []string{}
		for _, arg := range t.args {
			args = append(args, next(arg))
		}
		return t.definition.name + "(" + strings.Join(args, ", ") + ")"
	case *constructorValue:
		return next(t.typ) + "{" + t.typ.definition.constructors[t.constructor].name + ": " + next(t.payload) + "}"
	case *matchValue:
		return "switch(" + next(t.test) + ")"
	case *recursor:
		return t.definition.name + ".Rec"
	}
	return fmt.Sprintf("?%T", t)
}
