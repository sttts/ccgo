package typecheck

import (
	"fmt"
	"math/big"
	"strconv"

	"github.com/sttts/ccgo/parser"
)

func (c *checker) record(node *parser.StructType, env environment, forced term) judgment {
	inner := env
	inner.frame = c.fresh()
	fields := []parameter{}
	state := Checked
	var kinds []term
	for _, field := range node.Fields {
		for _, name := range field.Names {
			value := c.typeExpression(field.Type, inner)
			state = combine(state, value.status)
			kinds = append(kinds, value.typ)
			param := parameter{id: c.fresh(), name: name.Name, typ: value.value}
			if name.Name == "_" || inner.current(name.Name) {
				c.error(name.Range(), "duplicate-field", "record fields must have distinct nonblank names")
				state = Invalid
			}
			inner = inner.add(&symbol{variable: param, value: param, status: value.status, typeState: value.status, span: name.Range(), frame: inner.frame})
			fields = append(fields, param)
			c.info(name, param.typ, value.status, inner)
		}
	}
	kind := c.k.maximumSort(kinds, 1)
	if forced != nil {
		if !c.k.fitsSort(kind, forced) {
			c.error(node.Range(), "universe-level", "record fields do not fit the declared universe")
			state = Invalid
		}
		kind = forced
	}
	typ := &recordType{fields: fields, kind: kind}
	return judgment{value: typ, typ: kind, status: state}
}

func (c *checker) array(node *parser.ArrayType, env environment) judgment {
	length := c.check(node.Length, primitive("int"), env)
	element := c.typeExpression(node.Element, env)
	state := combine(length.status, element.status)
	if integer, ok := c.k.reduce(length.value).(literal); ok {
		n, valid := new(big.Int).SetString(integer.text, 10)
		if !valid || n.Sign() < 0 {
			c.error(node.Length.Range(), "array-length", "array length must be nonnegative")
			state = Invalid
		}
	}
	kind := c.k.maximumSort([]term{element.typ}, 1)
	return judgment{value: &arrayType{length: length.value, element: element.value, kind: kind}, typ: kind, status: state}
}

func fieldIndex(record *recordType, name string) int {
	for i, field := range record.fields {
		if field.name == name {
			return i
		}
	}
	return -1
}

func (c *checker) composite(node *parser.CompositeLiteral, expected term, env environment) judgment {
	typ, state := expected, Checked
	if node.Type != nil {
		value := c.typeExpression(node.Type, env)
		typ, state = value.value, value.status
	}
	switch shape := c.k.reduce(typ).(type) {
	case *recordType:
		values := make([]term, len(shape.fields))
		elements := make([]parser.Expr, len(shape.fields))
		keyed, positional := false, false
		for i, element := range node.Elements {
			index := i
			if element.Key != nil {
				keyed = true
				key, ok := element.Key.(*parser.Ident)
				if !ok {
					c.error(element.Key.Range(), "field-name", "expected a record field name")
					state = Invalid
					continue
				}
				index = fieldIndex(shape, key.Name)
			} else {
				positional = true
			}
			if index < 0 || index >= len(elements) {
				c.error(element.Range(), "unknown-field", "unknown or excess record field")
				state = Invalid
				continue
			}
			if elements[index] != nil {
				c.error(element.Range(), "duplicate-field", "record field supplied more than once")
				state = Invalid
				continue
			}
			elements[index] = element.Value
		}
		if keyed && positional {
			c.error(node.Range(), "mixed-fields", "use either keyed or positional record fields")
			state = Invalid
		}
		replacements := map[uint64]term{}
		for i, field := range shape.fields {
			want := c.k.substitute(field.typ, replacements)
			if elements[i] == nil {
				c.error(node.Range(), "missing-field", "missing required field "+field.name)
				state = Invalid
				values[i] = unknown{}
			} else {
				value := c.check(elements[i], want, env)
				values[i], state = value.value, combine(state, value.status)
			}
			replacements[field.id] = values[i]
		}
		return judgment{value: &recordValue{typ: shape, fields: values}, typ: shape, status: state}
	case *arrayType:
		values := make([]term, len(node.Elements))
		for i, element := range node.Elements {
			if element.Key != nil {
				c.error(element.Range(), "array-element", "supply every array element in order")
				state = Invalid
			}
			value := c.check(element.Value, shape.element, env)
			values[i], state = value.value, combine(state, value.status)
		}
		if !c.k.equal(shape.length, literal{typ: "int", text: strconv.Itoa(len(values))}) {
			c.error(node.Range(), "array-length", "array literal length does not match its type")
			state = Invalid
		}
		return judgment{value: &arrayValue{typ: shape, values: values}, typ: shape, status: state}
	case *dataType:
		if len(node.Elements) != 1 {
			c.error(node.Range(), "constructor-arity", "a sum value must choose exactly one constructor")
			return bad()
		}
		element := node.Elements[0]
		name, ok := element.Key.(*parser.Ident)
		if !ok {
			c.error(element.Range(), "constructor-name", "a sum value requires a named constructor")
			return bad()
		}
		index := -1
		for i, constructor := range shape.definition.constructors {
			if constructor.name == name.Name {
				index = i
				break
			}
		}
		if index < 0 {
			c.error(name.Range(), "constructor-name", "unknown constructor "+name.Name)
			return bad()
		}
		payloadType, indices := c.k.constructorType(shape, index)
		payload := c.check(element.Value, payloadType, env)
		state = combine(state, payload.status)
		if record, ok := payloadType.(*recordType); ok {
			replacements := map[uint64]term{}
			for i, field := range record.fields {
				replacements[field.id] = &fieldProjection{value: payload.value, index: i, typ: c.k.substitute(field.typ, replacements)}
			}
			indices = c.k.substituteList(indices, replacements)
		}
		args := append(append([]term{}, shape.args[:len(shape.definition.params)]...), indices...)
		resultType := &dataType{definition: shape.definition, args: args}
		if !c.k.equal(resultType, shape) && state == Checked {
			c.error(node.Range(), "constructor-index", "constructor result indices do not match "+display(shape))
			state = Invalid
		}
		c.info(name, payloadType, state, env)
		return judgment{value: &constructorValue{typ: resultType, constructor: index, payload: payload.value}, typ: resultType, status: state}
	default:
		for _, element := range node.Elements {
			c.infer(element.Value, env)
		}
		if state == Checked {
			c.error(node.Range(), "composite-type", "a composite literal needs a record, array or sum type")
		}
		return bad()
	}
}

func (k *kernel) constructorType(t *dataType, index int) (term, []term) {
	constructor := t.definition.constructors[index]
	replacements := map[uint64]term{}
	for i, param := range t.definition.params {
		replacements[param.id] = t.args[i]
	}
	if record, ok := constructor.payload.(*recordType); ok {
		payload, active := k.substituteRecord(record, replacements)
		return payload, k.substituteList(constructor.indices, active)
	}
	return k.substitute(constructor.payload, replacements), k.substituteList(constructor.indices, replacements)
}

func (k *kernel) payloadValues(payload term) []term {
	if record, ok := k.reduce(k.typeOf(payload)).(*recordType); ok && k.canEliminate(record, universe(1)) {
		result := make([]term, len(record.fields))
		replacements := map[uint64]term{}
		for i, field := range record.fields {
			result[i] = &fieldProjection{value: payload, index: i, typ: k.substitute(field.typ, replacements)}
			replacements[field.id] = result[i]
		}
		return result
	}
	return []term{payload}
}

func (c *checker) projection(node *parser.Selector, base judgment, env environment) judgment {
	if node.Field.Name == "Rec" {
		value := c.k.reduce(base.value)
		if fn, ok := value.(*functionValue); ok {
			value = c.k.reduce(fn.body)
		}
		if data, ok := value.(*dataType); ok {
			if !data.definition.complete {
				c.error(node.Range(), "inductive-definition", "an inductive type cannot be eliminated before its declaration is complete")
				return bad()
			}
			rec := c.makeRecursor(data.definition)
			c.info(node.Field, rec.typ, base.status, env)
			return judgment{value: rec, typ: rec.typ, status: base.status}
		}
	}
	if record, ok := c.k.reduce(base.typ).(*recordType); ok {
		index := fieldIndex(record, node.Field.Name)
		if index < 0 {
			c.error(node.Field.Range(), "unknown-field", "record has no field "+node.Field.Name)
			return bad()
		}
		if !c.k.canEliminate(record, record.fields[index].typ) {
			c.error(node.Range(), "prop-elimination", "this propositional record cannot expose computational fields; eliminate it into Prop")
			return bad()
		}

		// A dependent proof projection must not synthesize a forbidden witness projection.
		if !c.k.canEliminate(record, universe(1)) {
			for _, field := range record.fields[:index] {
				if !c.k.canEliminate(record, field.typ) && c.termHasVariable(record.fields[index].typ, field.id) {
					c.error(node.Range(), "prop-elimination", "this field depends on a hidden computational witness; match the proof into Prop instead")
					return bad()
				}
			}
		}
		replacements := map[uint64]term{}
		for i := 0; i < index; i++ {
			field := record.fields[i]
			replacements[field.id] = &fieldProjection{value: base.value, index: i, typ: c.k.substitute(field.typ, replacements)}
		}
		typ := c.k.substitute(record.fields[index].typ, replacements)
		c.info(node.Field, typ, base.status, env)
		return judgment{value: &fieldProjection{value: base.value, index: index, typ: typ}, typ: typ, status: base.status}
	}
	if base.status == Checked {
		c.error(node.Range(), "unknown-field", "this value has no field "+node.Field.Name)
		return bad()
	}
	return judgment{value: unknown{}, typ: unknown{}, status: base.status}
}

func (c *checker) index(node *parser.Index, env environment) judgment {
	base := c.infer(node.Value, env)
	index := c.check(node.Index, primitive("int"), env)
	array, ok := c.k.reduce(base.typ).(*arrayType)
	if !ok {
		c.error(node.Value.Range(), "index-type", "only arrays can be indexed")
		return bad()
	}
	state := combine(base.status, index.status)
	i, iOK := c.k.reduce(index.value).(literal)
	n, nOK := c.k.reduce(array.length).(literal)
	valid := false
	if iOK && nOK {
		i, a := new(big.Int).SetString(i.text, 10)
		n, b := new(big.Int).SetString(n.text, 10)
		valid = a && b && i.Sign() >= 0 && i.Cmp(n) < 0
	}
	if !valid {
		c.error(node.Range(), "index-bounds", "array indexing requires a statically known index within bounds")
		state = Invalid
	}
	return judgment{value: &arrayProjection{value: base.value, index: index.value, typ: array.element}, typ: array.element, status: state}
}

func (c *checker) dataDeclaration(node *parser.TypeDecl, env environment) (environment, Status) {
	levels, levelEnv := c.universeParameters(node, append(append([]parser.Parameter{}, node.Params...), node.Indices...), env)
	params, inner, state := c.parameters(node.Params, levelEnv)
	params = append(levels, params...)
	var forced term
	if node.Universe != nil {
		kind := c.infer(node.Universe, inner)
		state = combine(state, kind.status)
		if _, ok := c.k.sortLevel(kind.value); ok {
			forced = kind.value
		} else {
			c.error(node.Universe.Range(), "universe-level", "a data declaration requires a universe annotation")
			state = Invalid
		}
	}
	if record, ok := node.Type.(*parser.StructType); ok {
		body := c.record(record, inner, forced)
		state = combine(state, body.status)
		if len(node.Indices) > 0 {
			c.error(node.Range(), "record-index", "indices belong to sum constructors")
			state = Invalid
		}
		value, typ := body.value, body.typ
		if len(params) > 0 {
			signature := c.functionType(params, typ)
			value, typ = &functionValue{typ: signature, body: value}, signature
		}
		env, state = c.bind(node.Name, typ, value, state, state, env)
		c.info(node, typ, state, env)
		return env, state
	}
	sum := node.Type.(*parser.SumType)
	indices, _, indexState := c.parameters(node.Indices, inner)
	state = combine(state, indexState)

	// Lift captured locals into the inductive head so different instantiations stay distinct.
	var captures []parameter
	seenCaptures := map[uint64]bool{}
	for entry := env.head; entry != nil; entry = entry.parent {
		if entry.symbol.frame == 0 || entry.symbol.active || entry.symbol.imported {
			continue
		}
		if value, ok := c.k.reduce(entry.symbol.value).(variable); ok && !seenCaptures[value.id] {
			captures = append([]parameter{value}, captures...)
			seenCaptures[value.id] = true
		}
	}
	uniform := append(append([]parameter{}, captures...), params...)
	definition := &dataDefinition{id: c.fresh(), name: node.Name.Name, params: uniform, indices: indices, kind: universe(1)}
	all := append(append([]parameter{}, uniform...), indices...)
	public := append(append([]parameter{}, params...), indices...)
	args := make([]term, len(all))
	for i, p := range all {
		args[i] = p
	}
	self := &dataType{definition: definition, args: args}
	if forced != nil {
		definition.kind = forced
	}

	// Recheck recursive payloads with the inferred universe, including erased type applications.
	infoStart := len(c.result.Infos)
	checkConstructors := func() (term, Status) {
		var selfValue term = self
		var selfType term = definition.kind
		if len(public) > 0 {
			signature := c.functionType(public, definition.kind)
			selfValue, selfType = &functionValue{typ: signature, body: self}, signature
		}
		selfEnv := inner.add(&symbol{variable: variable{id: c.fresh(), name: node.Name.Name, typ: selfType}, value: selfValue, status: Checked, typeState: Checked, frame: env.frame})
		return c.constructors(sum, definition, selfEnv)
	}
	inferred, constructorState := checkConstructors()
	state = combine(state, constructorState)
	if forced == nil {
		previous := definition.kind
		definition.kind = inferred
		if state == Checked && !c.k.equal(previous, inferred) {
			c.result.Infos = c.result.Infos[:infoStart]
			definition.constructors = nil
			validated, nextState := checkConstructors()
			state = combine(state, nextState)
			if state == Checked && !c.k.equal(inferred, validated) {
				c.error(node.Range(), "universe-level", "recursive data universe does not stabilize")
				state = Invalid
			}
		}
	} else if !c.k.fitsSort(inferred, forced) {
		c.error(node.Universe.Range(), "universe-level", "constructor fields do not fit the declared universe")
		state = Invalid
	}
	var value term = self
	var typ term = definition.kind
	if len(public) > 0 {
		signature := c.functionType(public, definition.kind)
		value, typ = &functionValue{typ: signature, body: self}, signature
	}
	definition.complete = state == Checked
	for _, param := range definition.params {
		positive := true
		for _, constructor := range definition.constructors {
			positive = positive && c.positiveParameter(constructor.payload, param.id, definition)
		}
		definition.positiveParams = append(definition.positiveParams, positive)
	}
	env, state = c.bind(node.Name, typ, value, state, state, env)
	c.info(node, typ, state, env)
	return env, state
}

func (c *checker) constructors(sum *parser.SumType, definition *dataDefinition, env environment) (term, Status) {
	state := Checked
	var kinds []term
	names := map[string]bool{}
	for _, field := range sum.Alternatives {
		for _, name := range field.Names {
			if names[name.Name] {
				c.error(name.Range(), "duplicate-constructor", "duplicate constructor "+name.Name)
				state = Invalid
			}
			names[name.Name] = true
			payload := c.typeExpression(field.Type, env)
			state = combine(state, payload.status)
			kinds = append(kinds, payload.typ)
			constructorEnv := env
			if record, ok := payload.value.(*recordType); ok && c.k.canEliminate(record, universe(1)) {
				constructorEnv.frame = c.fresh()
				for _, field := range record.fields {
					constructorEnv = constructorEnv.add(&symbol{variable: field, value: field, status: Checked, typeState: Checked, frame: constructorEnv.frame})
				}
			}
			var resultIndices []term
			if field.Result != nil {
				result := c.typeExpression(field.Result, constructorEnv)
				state = combine(state, result.status)
				resultType, ok := c.k.reduce(result.value).(*dataType)
				if !ok || resultType.definition != definition || len(resultType.args) != len(definition.params)+len(definition.indices) {
					c.error(field.Result.Range(), "constructor-result", "constructor result must be an application of "+definition.name)
					state = Invalid
				} else {
					for i, param := range definition.params {
						if !c.k.equal(resultType.args[i], param) {
							c.error(field.Result.Range(), "uniform-parameter", "constructor parameters must remain unchanged")
							state = Invalid
						}
					}
					resultIndices = resultType.args[len(definition.params):]
				}
			} else if len(definition.indices) > 0 {
				c.error(field.Range(), "constructor-result", "indexed constructors require an explicit result type")
				state = Invalid
			}
			if !c.positive(payload.value, definition) {
				c.error(field.Type.Range(), "strict-positivity", "recursive occurrences must be strictly positive and preserve uniform parameters")
				state = Invalid
			}
			definition.constructors = append(definition.constructors, constructor{name: name.Name, payload: payload.value, indices: resultIndices})
			c.info(name, payload.value, payload.status, constructorEnv)
		}
	}
	return c.k.maximumSort(kinds, 1), state
}

func (c *checker) positive(t term, definition *dataDefinition) bool {
	if !c.k.step() {
		return false
	}
	switch t := c.k.reduce(t).(type) {
	case *dataType:
		if t.definition == definition {
			for i, param := range definition.params {
				if i >= len(t.args) || !c.k.equal(t.args[i], param) {
					return false
				}
			}
			for _, arg := range t.args {
				if c.occursData(arg, definition) {
					return false
				}
			}
			return true
		}
		for i, arg := range t.args {
			if c.occursData(arg, definition) && (i >= len(t.definition.positiveParams) || !t.definition.positiveParams[i] || !c.positive(arg, definition)) {
				return false
			}
		}
	case *recordType:
		for _, field := range t.fields {
			if !c.positive(field.typ, definition) {
				return false
			}
		}
	case *functionType:
		for _, param := range t.params {
			if c.occursData(param.typ, definition) {
				return false
			}
		}
		return c.positive(t.result, definition)
	case *arrayType:
		return !c.occursData(t.length, definition) && c.positive(t.element, definition)
	default:
		return !c.occursData(t, definition)
	}
	return true
}

func (c *checker) positiveParameter(t term, id uint64, owner *dataDefinition) bool {
	if !c.k.step() {
		return false
	}
	switch t := c.k.reduce(t).(type) {
	case variable:
		return t.id == id || !c.termHasVariable(t, id)
	case *recordType:
		for _, field := range t.fields {
			if !c.positiveParameter(field.typ, id, owner) {
				return false
			}
		}
		return true
	case *functionType:
		for _, param := range t.params {
			if c.termHasVariable(param.typ, id) {
				return false
			}
		}
		return c.positiveParameter(t.result, id, owner)
	case *arrayType:
		return !c.termHasVariable(t.length, id) && c.positiveParameter(t.element, id, owner)
	case *dataType:
		for i, arg := range t.args {
			if !c.termHasVariable(arg, id) {
				continue
			}
			if i >= len(t.definition.params) {
				return false
			}
			if t.definition == owner {
				continue
			}
			if i >= len(t.definition.positiveParams) || !t.definition.positiveParams[i] || !c.positiveParameter(arg, id, owner) {
				return false
			}
		}
		return true
	default:
		return !c.termHasVariable(t, id)
	}
}

func (c *checker) occursData(t term, definition *dataDefinition) bool {
	if !c.k.step() {
		return true
	}
	t = c.k.reduce(t)
	if head, ok := t.(*dataType); ok && head.definition == definition {
		return true
	}
	for _, child := range termChildren(t) {
		if c.occursData(child, definition) {
			return true
		}
	}
	return false
}

func (k *kernel) canEliminate(source, target term) bool {
	if level, ok := k.sortLevel(k.typeOf(source)); ok && k.nonzeroLevel(level) {
		return true
	}
	if sort, ok := k.reduce(k.typeOf(target)).(universe); ok && sort == 0 {
		return true
	}
	fields := []parameter{}
	switch source := k.reduce(source).(type) {
	case *recordType:
		fields = source.fields
	case *dataType:
		if len(source.definition.constructors) == 0 {
			return true
		}
		if len(source.definition.constructors) != 1 {
			return false
		}
		payload, indices := k.constructorType(source, 0)
		if record, ok := payload.(*recordType); ok {
			fields = record.fields
		} else {
			fields = []parameter{{typ: payload}}
		}
		for _, field := range fields {
			if kind, ok := k.reduce(k.typeOf(field.typ)).(universe); ok && kind == 0 {
				continue
			}
			determined := false
			for _, index := range indices {
				if variable, ok := k.reduce(index).(variable); ok && variable.id == field.id {
					determined = true
				}
			}
			if !determined {
				return false
			}
		}
		return true
	default:
		return false
	}
	for _, field := range fields {
		if kind, ok := k.reduce(k.typeOf(field.typ)).(universe); !ok || kind != 0 {
			return false
		}
	}
	return true
}

func intTerm(n int) term { return literal{typ: primitive("int"), text: fmt.Sprint(n)} }
