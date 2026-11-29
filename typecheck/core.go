package typecheck

import (
	"go/token"
	"math/big"
	"strings"
	"sync/atomic"
)

var identities atomic.Uint64

func freshIdentity() uint64 { return identities.Add(1) }

// Sort 0 is Prop; sort n+1 is Type(n).
type term interface{ coreTerm() }
type universe int
type primitive string
type unknown struct{}

type variable struct {
	id   uint64
	name string
	typ  term
	open bool
}

type parameter = variable

type functionType struct {
	params []parameter
	result term
	kind   term
}

type functionValue struct {
	typ        *functionType
	body       term
	self       uint64
	decreasing int
}

type application struct {
	function term
	args     []term
}

// Multiple results form an ordered bundle, consumed by a return, call or binding.
type multipleType struct {
	types []term
	kind  term
}

type multipleValue struct {
	values []term
	typ    term
}

type resultProjection struct {
	value term
	index int
	typ   term
}

type literal struct {
	typ  primitive
	text string
}

type operation struct {
	op   token.Token
	args []term
	typ  term
}

type choice struct {
	test, yes, no term
	typ           term
}

type hole struct {
	id  uint64
	typ term
}

// Metas are internal inference variables, distinct from user-written ? holes.
type meta struct {
	id       uint64
	typ      term
	solution term
	allowed  map[uint64]bool
	locked   bool
}

func (universe) coreTerm()          {}
func (primitive) coreTerm()         {}
func (unknown) coreTerm()           {}
func (variable) coreTerm()          {}
func (*functionType) coreTerm()     {}
func (*functionValue) coreTerm()    {}
func (*application) coreTerm()      {}
func (*multipleType) coreTerm()     {}
func (*multipleValue) coreTerm()    {}
func (*resultProjection) coreTerm() {}
func (literal) coreTerm()           {}
func (*operation) coreTerm()        {}
func (*choice) coreTerm()           {}
func (*hole) coreTerm()             {}
func (*meta) coreTerm()             {}

// A bounded kernel keeps expensive conversion from blocking all later items.
type kernel struct {
	remaining int
	exhausted bool
	rigid     bool
}

func (k *kernel) step() bool {
	if k.remaining <= 0 {
		k.exhausted = true
		return false
	}
	k.remaining--
	return true
}

func (k *kernel) reduce(t term) term {
	for k.step() {
		switch value := t.(type) {
		case *symbolicSort, *levelPlus, *levelMaximum, *levelProduct:
			return k.reduceLevel(value)
		case *meta:
			if value.solution == nil {
				return value
			}
			t = value.solution
		case *application:
			function := k.reduce(value.function)
			if lambda, ok := function.(*functionValue); ok && len(lambda.typ.params) == len(value.args) {
				if lambda.self != 0 {
					if _, constructor := k.reduce(value.args[lambda.decreasing]).(*constructorValue); !constructor {
						return &application{function: function, args: value.args}
					}
				}
				substitutions := make(map[uint64]term, len(value.args))
				for i, param := range lambda.typ.params {
					substitutions[param.id] = value.args[i]
				}
				if lambda.self != 0 {
					substitutions[lambda.self] = lambda
				}
				t = k.substitute(lambda.body, substitutions)
			} else if rec, ok := function.(*recursor); ok && len(rec.typ.params) == len(value.args) {
				if result := k.reduceRecursor(rec, value.args); result != nil {
					t = result
				} else {
					return &application{function: function, args: value.args}
				}
			} else {
				return &application{function: function, args: value.args}
			}
		case *fieldProjection:
			base := k.reduce(value.value)
			if record, ok := base.(*recordValue); ok && value.index < len(record.fields) {
				t = record.fields[value.index]
			} else {
				return &fieldProjection{value: base, index: value.index, typ: value.typ}
			}
		case *arrayProjection:
			base, index := k.reduce(value.value), k.reduce(value.index)
			if array, ok := base.(*arrayValue); ok {
				if n, ok := index.(literal); ok {
					if i, ok := new(big.Int).SetString(n.text, 10); ok && i.IsInt64() && i.Sign() >= 0 && i.Int64() < int64(len(array.values)) {
						t = array.values[i.Int64()]
						continue
					}
				}
			}
			return &arrayProjection{value: base, index: index, typ: value.typ}
		case *matchValue:
			base := k.reduce(value.test)
			if record, ok := base.(*recordValue); ok && len(value.arms) == 1 {
				arm := value.arms[0]
				if len(arm.params) != len(record.fields) {
					return unknown{}
				}
				replacements := map[uint64]term{}
				for i, param := range arm.params {
					replacements[param.id] = record.fields[i]
				}
				t = k.substitute(arm.body, replacements)
				continue
			}
			if constructor, ok := base.(*constructorValue); ok && constructor.constructor < len(value.arms) {
				arm := value.arms[constructor.constructor]
				if arm.body == nil {
					return unknown{}
				}
				args := k.payloadValues(constructor.payload)
				if len(args) != len(arm.params) {
					return unknown{}
				}
				replacements := map[uint64]term{}
				for i, p := range arm.params {
					replacements[p.id] = args[i]
				}
				t = k.substitute(arm.body, replacements)
			} else {
				return &matchValue{test: base, arms: value.arms, typ: value.typ}
			}
		case *resultProjection:
			result := k.reduce(value.value)
			if results, ok := result.(*multipleValue); ok && value.index >= 0 && value.index < len(results.values) {
				t = results.values[value.index]
			} else {
				return &resultProjection{value: result, index: value.index, typ: value.typ}
			}
		case *choice:
			test := k.reduce(value.test)
			if boolean, ok := test.(literal); ok && boolean.typ == "bool" {
				if boolean.text == "true" {
					t = value.yes
				} else {
					t = value.no
				}
			} else {
				return &choice{test: test, yes: value.yes, no: value.no, typ: value.typ}
			}
		case *operation:
			args := make([]term, len(value.args))
			for i, arg := range value.args {
				args[i] = k.reduce(arg)
			}
			if folded := fold(value.op, args); folded != nil {
				return folded
			}
			return &operation{op: value.op, args: args, typ: value.typ}
		default:
			if t == nil {
				return unknown{}
			}
			return t
		}
	}
	return unknown{}
}

func (k *kernel) functionType(params []parameter, result term) *functionType {
	var kind term = unknown{}
	if level, ok := k.sortLevel(k.typeOf(result)); ok {
		var domains []term
		for _, param := range params {
			domain, ok := k.sortLevel(k.typeOf(param.typ))
			if !ok {
				return &functionType{params: params, result: result, kind: unknown{}}
			}
			domains = append(domains, domain)
		}
		kind = k.sortTerm(&levelProduct{domains: domains, result: level})
	}
	return &functionType{params: params, result: result, kind: kind}
}

func (k *kernel) typeOf(t term) term {
	if !k.step() {
		return unknown{}
	}
	switch t := k.reduce(t).(type) {
	case universe:
		return t + 1
	case *symbolicSort:
		return k.sortTerm(&levelPlus{base: t.level, offset: 1})
	case levelConstant, *levelPlus, *levelMaximum, *levelProduct:
		return primitive("Level")
	case primitive:
		return universe(1)
	case variable:
		return t.typ
	case literal:
		return t.typ
	case *hole:
		return t.typ
	case *meta:
		return t.typ
	case *functionType:
		return t.kind
	case *functionValue:
		return t.typ
	case *multipleType:
		return t.kind
	case *multipleValue:
		return t.typ
	case *resultProjection:
		return t.typ
	case *operation:
		return t.typ
	case *choice:
		return t.typ
	case *application:
		if typ, ok := k.reduce(k.typeOf(t.function)).(*functionType); ok && len(typ.params) == len(t.args) {
			substitutions := make(map[uint64]term, len(t.args))
			for i, param := range typ.params {
				substitutions[param.id] = t.args[i]
			}
			return k.substitute(typ.result, substitutions)
		}
	case *recordType, *recordValue, *fieldProjection, *arrayType, *arrayValue, *arrayProjection, *dataType, *constructorValue, *matchValue, *recursor:
		return k.dataTypeOf(t)
	}
	return unknown{}
}

func (k *kernel) substitute(t term, replacements map[uint64]term) term {
	if !k.step() {
		return unknown{}
	}
	switch t := t.(type) {
	case variable:
		if value, ok := replacements[t.id]; ok {
			return value
		}
		return variable{id: t.id, name: t.name, typ: k.substitute(t.typ, replacements), open: t.open}
	case *meta:
		if t.solution != nil {
			return k.substitute(t.solution, replacements)
		}
		return t
	case *hole:
		return &hole{id: t.id, typ: k.substitute(t.typ, replacements)}
	case *functionType:
		typ, _ := k.substituteSignature(t, replacements)
		return typ
	case *functionValue:
		typ, active := k.substituteSignature(t.typ, replacements)
		self := t.self
		if self != 0 {
			self = freshIdentity()
			active[t.self] = variable{id: self, name: "self", typ: typ}
		}
		return &functionValue{typ: typ, body: k.substitute(t.body, active), self: self, decreasing: t.decreasing}
	case *application:
		return &application{function: k.substitute(t.function, replacements), args: k.substituteList(t.args, replacements)}
	case *multipleType:
		return &multipleType{types: k.substituteList(t.types, replacements), kind: t.kind}
	case *multipleValue:
		return &multipleValue{values: k.substituteList(t.values, replacements), typ: k.substitute(t.typ, replacements)}
	case *resultProjection:
		return &resultProjection{value: k.substitute(t.value, replacements), index: t.index, typ: k.substitute(t.typ, replacements)}
	case *operation:
		return &operation{op: t.op, args: k.substituteList(t.args, replacements), typ: k.substitute(t.typ, replacements)}
	case *choice:
		return &choice{test: k.substitute(t.test, replacements), yes: k.substitute(t.yes, replacements), no: k.substitute(t.no, replacements), typ: k.substitute(t.typ, replacements)}
	case *symbolicSort, *levelPlus, *levelMaximum, *levelProduct:
		return k.levelSubstitute(t, replacements)
	case *recordType, *recordValue, *fieldProjection, *arrayType, *arrayValue, *arrayProjection, *dataType, *constructorValue, *matchValue, *recursor:
		return k.dataSubstitute(t, replacements)
	default:
		return t
	}
}

func (k *kernel) substituteList(values []term, replacements map[uint64]term) []term {
	result := make([]term, len(values))
	for i, value := range values {
		result[i] = k.substitute(value, replacements)
	}
	return result
}

func (k *kernel) multipleType(types []term) *multipleType {
	var kinds []term
	for _, typ := range types {
		kind := k.reduce(k.typeOf(typ))
		if _, ok := k.sortLevel(kind); !ok {
			return &multipleType{types: types, kind: unknown{}}
		}
		kinds = append(kinds, kind)
	}
	return &multipleType{types: types, kind: k.maximumSort(kinds, 0)}
}

func (k *kernel) substituteSignature(typ *functionType, replacements map[uint64]term) (*functionType, map[uint64]term) {
	active := make(map[uint64]term, len(replacements)+len(typ.params))
	for id, value := range replacements {
		active[id] = value
	}
	params := make([]parameter, len(typ.params))
	for i, param := range typ.params {
		// Fresh binders also prevent capture when a definition is used twice.
		params[i] = parameter{id: freshIdentity(), name: param.name, typ: k.substitute(param.typ, active)}
		active[param.id] = params[i]
	}
	return &functionType{params: params, result: k.substitute(typ.result, active), kind: k.substitute(typ.kind, active)}, active
}

func (k *kernel) equal(left, right term) bool {
	if !k.step() {
		return false
	}
	left, right = k.reduce(left), k.reduce(right)
	if l, ok := k.sortLevel(left); ok {
		if r, ok := k.sortLevel(right); ok {
			return k.equalLevels(l, r)
		}
	}
	if m, ok := left.(*meta); ok && !m.locked && !k.rigid {
		return k.solve(m, right)
	}
	if m, ok := right.(*meta); ok && !m.locked && !k.rigid {
		return k.solve(m, left)
	}

	// Proofs are interchangeable only after their proposition types agree.
	typ := k.typeOf(left)
	if sort, ok := k.reduce(k.typeOf(typ)).(universe); ok && sort == 0 && k.equal(typ, k.typeOf(right)) {
		return true
	}
	switch left := left.(type) {
	case levelConstant, *levelPlus, *levelMaximum, *levelProduct:
		return k.equalLevels(left, right)
	case universe:
		other, ok := right.(universe)
		return ok && left == other
	case primitive:
		other, ok := right.(primitive)
		return ok && left == other
	case variable:
		other, ok := right.(variable)
		return ok && left.id == other.id
	case literal:
		other, ok := right.(literal)
		return ok && left == other
	case *hole:
		other, ok := right.(*hole)
		return ok && left.id == other.id
	case *meta:
		other, ok := right.(*meta)
		return ok && left.id == other.id
	case *functionType:
		other, ok := right.(*functionType)
		if !ok || len(left.params) != len(other.params) {
			return false
		}
		renames := make(map[uint64]term, len(left.params))
		for i, param := range left.params {
			if !k.equal(param.typ, k.substitute(other.params[i].typ, renames)) {
				return false
			}
			renames[other.params[i].id] = param
		}
		return k.equal(left.result, k.substitute(other.result, renames))
	case *functionValue:
		other, ok := right.(*functionValue)
		if !ok || (left.self == 0) != (other.self == 0) || left.decreasing != other.decreasing || !k.equal(left.typ, other.typ) {
			return false
		}
		renames := make(map[uint64]term, len(left.typ.params))
		for i, param := range left.typ.params {
			renames[other.typ.params[i].id] = param
		}
		if left.self != 0 {
			renames[other.self] = variable{id: left.self, name: "self", typ: left.typ}
		}
		return k.equal(left.body, k.substitute(other.body, renames))
	case *application:
		other, ok := right.(*application)
		return ok && k.equal(left.function, other.function) && k.equalList(left.args, other.args)
	case *multipleType:
		other, ok := right.(*multipleType)
		return ok && k.equalList(left.types, other.types)
	case *multipleValue:
		other, ok := right.(*multipleValue)
		return ok && k.equal(left.typ, other.typ) && k.equalList(left.values, other.values)
	case *resultProjection:
		other, ok := right.(*resultProjection)
		return ok && left.index == other.index && k.equal(left.value, other.value)
	case *operation:
		other, ok := right.(*operation)
		return ok && left.op == other.op && k.equalList(left.args, other.args)
	case *choice:
		other, ok := right.(*choice)
		return ok && k.equal(left.test, other.test) && k.equal(left.yes, other.yes) && k.equal(left.no, other.no)
	case *recordType, *recordValue, *fieldProjection, *arrayType, *arrayValue, *arrayProjection, *dataType, *constructorValue, *matchValue, *recursor:
		return k.dataEqual(left, right)
	}
	return false
}

func (k *kernel) equalList(left, right []term) bool {
	if len(left) != len(right) {
		return false
	}
	for i := range left {
		if !k.equal(left[i], right[i]) {
			return false
		}
	}
	return true
}

func (k *kernel) solve(m *meta, value term) bool {
	if other, ok := value.(*meta); ok && other.id == m.id {
		return true
	}
	if !k.allowed(value, m.id, m.allowed, nil) || uncertain(value) {
		return false
	}
	kind := k.typeOf(value)
	if _, open := m.typ.(unknown); open {
		if _, isType := k.sortLevel(kind); !isType {
			return false
		}
		m.typ = kind
	} else if !k.equal(m.typ, kind) {
		return false
	}
	m.solution = value
	return true
}

func (k *kernel) allowed(t term, metaID uint64, allowed map[uint64]bool, bound map[uint64]bool) bool {
	if !k.step() {
		return false
	}
	switch t := t.(type) {
	case variable:
		return !t.open && (allowed[t.id] || bound[t.id])
	case *meta:
		if t.id == metaID {
			return false
		}
		return t.solution != nil && k.allowed(t.solution, metaID, allowed, bound)
	case *functionType:
		inner := make(map[uint64]bool, len(bound)+len(t.params))
		for id, present := range bound {
			inner[id] = present
		}
		for _, param := range t.params {
			if !k.allowed(param.typ, metaID, allowed, inner) {
				return false
			}
			inner[param.id] = true
		}
		return k.allowed(t.result, metaID, allowed, inner)
	case *functionValue:
		if !k.allowed(t.typ, metaID, allowed, bound) {
			return false
		}
		inner := make(map[uint64]bool, len(bound)+len(t.typ.params))
		for id, present := range bound {
			inner[id] = present
		}
		for _, param := range t.typ.params {
			inner[param.id] = true
		}
		if t.self != 0 {
			inner[t.self] = true
		}
		return k.allowed(t.body, metaID, allowed, inner)
	case *application:
		return k.allowed(t.function, metaID, allowed, bound) && k.allowedList(t.args, metaID, allowed, bound)
	case *multipleType:
		return k.allowedList(t.types, metaID, allowed, bound)
	case *multipleValue:
		return k.allowed(t.typ, metaID, allowed, bound) && k.allowedList(t.values, metaID, allowed, bound)
	case *resultProjection:
		return k.allowed(t.value, metaID, allowed, bound) && k.allowed(t.typ, metaID, allowed, bound)
	case *operation:
		return k.allowedList(t.args, metaID, allowed, bound)
	case *choice:
		return k.allowed(t.test, metaID, allowed, bound) && k.allowed(t.yes, metaID, allowed, bound) && k.allowed(t.no, metaID, allowed, bound)
	case *hole, unknown:
		return false
	case *symbolicSort, *levelPlus, *levelMaximum, *levelProduct:
		return k.allowedList(levelChildren(t), metaID, allowed, bound)
	case *recordType, *recordValue, *fieldProjection, *arrayType, *arrayValue, *arrayProjection, *dataType, *constructorValue, *matchValue, *recursor:
		return k.dataAllowed(t, metaID, allowed, bound)
	}
	return true
}

func (k *kernel) allowedList(values []term, metaID uint64, allowed, bound map[uint64]bool) bool {
	for _, value := range values {
		if !k.allowed(value, metaID, allowed, bound) {
			return false
		}
	}
	return true
}

func uncertain(t term) bool { return uncertainty(t, true) }

func uncertainty(t term, includeFlexible bool) bool {
	switch t := t.(type) {
	case nil, unknown, *hole:
		return true
	case variable:
		return t.open
	case *meta:
		if t.solution == nil {
			return includeFlexible || t.locked
		}
		return uncertainty(t.solution, includeFlexible)
	case *functionType:
		for _, param := range t.params {
			if uncertainty(param.typ, includeFlexible) {
				return true
			}
		}
		return uncertainty(t.result, includeFlexible)
	case *functionValue:
		return uncertainty(t.typ, includeFlexible) || uncertainty(t.body, includeFlexible)
	case *application:
		return uncertainty(t.function, includeFlexible) || uncertainList(t.args, includeFlexible)
	case *multipleType:
		return uncertainList(t.types, includeFlexible)
	case *multipleValue:
		return uncertainty(t.typ, includeFlexible) || uncertainList(t.values, includeFlexible)
	case *resultProjection:
		return uncertainty(t.value, includeFlexible) || uncertainty(t.typ, includeFlexible)
	case *operation:
		return uncertainList(t.args, includeFlexible)
	case *choice:
		return uncertainty(t.test, includeFlexible) || uncertainty(t.yes, includeFlexible) || uncertainty(t.no, includeFlexible)
	case *symbolicSort, *levelPlus, *levelMaximum, *levelProduct:
		return uncertainList(levelChildren(t), includeFlexible)
	case *recordType, *recordValue, *fieldProjection, *arrayType, *arrayValue, *arrayProjection, *dataType, *constructorValue, *matchValue, *recursor:
		return dataUncertain(t, includeFlexible)
	}
	return false
}

func uncertainList(values []term, includeFlexible bool) bool {
	for _, value := range values {
		if uncertainty(value, includeFlexible) {
			return true
		}
	}
	return false
}

func fold(op token.Token, args []term) term {
	values := make([]literal, len(args))
	for i, arg := range args {
		value, ok := arg.(literal)
		if !ok {
			return nil
		}
		values[i] = value
	}
	if len(values) == 0 {
		return nil
	}
	a := values[0]
	boolean := func(value bool) term {
		if value {
			return literal{typ: "bool", text: "true"}
		}
		return literal{typ: "bool", text: "false"}
	}
	if len(values) == 1 {
		if a.typ == "bool" && op == token.NOT {
			return boolean(a.text == "false")
		}
		if a.typ == "int" {
			x, ok := new(big.Int).SetString(a.text, 10)
			if !ok {
				return nil
			}
			switch op {
			case token.ADD:
				return a
			case token.SUB:
				return literal{typ: "int", text: x.Neg(x).String()}
			case token.XOR:
				return literal{typ: "int", text: x.Not(x).String()}
			}
		}
		return nil
	}
	b := values[1]
	if a.typ != b.typ {
		return nil
	}
	if op == token.EQL || op == token.NEQ {
		return boolean((a.text == b.text) == (op == token.EQL))
	}
	if a.typ == "bool" {
		switch op {
		case token.LAND:
			return boolean(a.text == "true" && b.text == "true")
		case token.LOR:
			return boolean(a.text == "true" || b.text == "true")
		}
	}
	comparison := 0
	if a.typ == "string" {
		if op == token.ADD {
			return literal{typ: "string", text: a.text + b.text}
		}
		comparison = strings.Compare(a.text, b.text)
	} else if a.typ == "int" {
		x, xOK := new(big.Int).SetString(a.text, 10)
		y, yOK := new(big.Int).SetString(b.text, 10)
		if !xOK || !yOK {
			return nil
		}
		comparison = x.Cmp(y)
		switch op {
		case token.ADD:
			return literal{typ: "int", text: x.Add(x, y).String()}
		case token.SUB:
			return literal{typ: "int", text: x.Sub(x, y).String()}
		case token.MUL:
			return literal{typ: "int", text: x.Mul(x, y).String()}
		case token.AND:
			return literal{typ: "int", text: x.And(x, y).String()}
		case token.OR:
			return literal{typ: "int", text: x.Or(x, y).String()}
		case token.XOR:
			return literal{typ: "int", text: x.Xor(x, y).String()}
		case token.AND_NOT:
			return literal{typ: "int", text: x.AndNot(x, y).String()}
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
