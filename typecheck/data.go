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
			param := parameter{ID: c.fresh(), Name: name.Name, Type: value.value}
			key := ""
			if name.DisplayName != "" {
				key, param.Name = name.Name, name.DisplayName
			}
			if param.Name == "_" || inner.current(name.Name) || inner.currentDisplay(param.Name) {
				c.error(name.Range(), "duplicate-field", "record fields must have distinct nonblank names")
				state = Invalid
			}
			inner = inner.add(&symbol{variable: param, key: key, value: param, status: value.status, typeState: value.status, span: name.Range(), frame: inner.frame})
			fields = append(fields, param)
			c.info(name, param.Type, value.status, inner)
		}
	}
	kind := c.k.MaximumSort(kinds, 1)
	if forced != nil {
		if !c.k.FitsSort(kind, forced) {
			c.error(node.Range(), "universe-level", "record fields do not fit the declared universe")
			state = Invalid
		}
		kind = forced
	}
	typ := &recordType{Fields: fields, Kind: kind}
	return judgment{value: typ, typ: kind, status: state}
}

func (c *checker) array(node *parser.ArrayType, env environment) judgment {
	length := c.check(node.Length, primitive("int"), env)
	element := c.typeExpression(node.Element, env)
	state := combine(length.status, element.status)
	if integer, ok := c.k.Reduce(length.value).(literal); ok {
		n, valid := new(big.Int).SetString(integer.Text, 10)
		if !valid || n.Sign() < 0 {
			c.error(node.Length.Range(), "array-length", "array length must be nonnegative")
			state = Invalid
		}
	}
	kind := c.k.MaximumSort([]term{element.typ}, 1)
	return judgment{value: &arrayType{Length: length.value, Element: element.value, Kind: kind}, typ: kind, status: state}
}

func fieldIndex(record *recordType, name string) int {
	for i, field := range record.Fields {
		if field.Name == name {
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
	switch shape := c.k.Reduce(typ).(type) {
	case *recordType:
		values := make([]term, len(shape.Fields))
		elements := make([]parser.Expr, len(shape.Fields))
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
		for i, field := range shape.Fields {
			want := c.k.Substitute(field.Type, replacements)
			if elements[i] == nil {
				c.error(node.Range(), "missing-field", "missing required field "+field.Name)
				state = Invalid
				values[i] = unknown{}
			} else {
				value := c.check(elements[i], want, env)
				values[i], state = value.value, combine(state, value.status)
			}
			replacements[field.ID] = values[i]
		}
		return judgment{value: &recordValue{Type: shape, Fields: values}, typ: shape, status: state}
	case *arrayType:
		values := make([]term, len(node.Elements))
		for i, element := range node.Elements {
			if element.Key != nil {
				c.error(element.Range(), "array-element", "supply every array element in order")
				state = Invalid
			}
			value := c.check(element.Value, shape.Element, env)
			values[i], state = value.value, combine(state, value.status)
		}
		if !c.k.Equal(shape.Length, literal{Type: "int", Text: strconv.Itoa(len(values))}) {
			c.error(node.Range(), "array-length", "array literal length does not match its type")
			state = Invalid
		}
		return judgment{value: &arrayValue{Type: shape, Values: values}, typ: shape, status: state}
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
		for i, constructor := range shape.Definition.Constructors {
			if constructor.Name == name.Name {
				index = i
				break
			}
		}
		if index < 0 {
			c.error(name.Range(), "constructor-name", "unknown constructor "+name.Name)
			return bad()
		}
		payloadType, indices := c.k.ConstructorType(shape, index)
		payload := c.check(element.Value, payloadType, env)
		state = combine(state, payload.status)
		if record, ok := payloadType.(*recordType); ok {
			replacements := map[uint64]term{}
			for i, field := range record.Fields {
				replacements[field.ID] = &fieldProjection{Value: payload.value, Index: i, Type: c.k.Substitute(field.Type, replacements)}
			}
			indices = c.k.SubstituteList(indices, replacements)
		}
		args := append(append([]term{}, shape.Args[:len(shape.Definition.Params)]...), indices...)
		resultType := &dataType{Definition: shape.Definition, Args: args}
		if !c.k.Equal(resultType, shape) && state == Checked {
			c.error(node.Range(), "constructor-index", "constructor result indices do not match "+display(shape))
			state = Invalid
		}
		c.info(name, payloadType, state, env)
		return judgment{value: &constructorValue{Type: resultType, Constructor: index, Payload: payload.value}, typ: resultType, status: state}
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

func (c *checker) projection(node *parser.Selector, base judgment, env environment) judgment {
	if node.Field.Name == "Rec" {
		value := c.k.Reduce(base.value)
		if fn, ok := value.(*functionValue); ok {
			value = c.k.Reduce(fn.Body)
		}
		if data, ok := value.(*dataType); ok {
			if !data.Definition.Complete {
				c.error(node.Range(), "inductive-definition", "an inductive type cannot be eliminated before its declaration is complete")
				return bad()
			}
			rec := c.k.MakeRecursor(data.Definition)
			c.info(node.Field, rec.Type, base.status, env)
			return judgment{value: rec, typ: rec.Type, status: base.status}
		}
	}
	if record, ok := c.k.Reduce(base.typ).(*recordType); ok {
		index := fieldIndex(record, node.Field.Name)
		if index < 0 {
			c.error(node.Field.Range(), "unknown-field", "record has no field "+node.Field.Name)
			return bad()
		}
		if !c.k.CanEliminate(record, record.Fields[index].Type) {
			c.error(node.Range(), "prop-elimination", "this propositional record cannot expose computational fields; eliminate it into Prop")
			return bad()
		}

		// A dependent proof projection must not synthesize a forbidden witness projection.
		if !c.k.CanEliminate(record, universe(1)) {
			for _, field := range record.Fields[:index] {
				if !c.k.CanEliminate(record, field.Type) && c.k.TermHasVariable(record.Fields[index].Type, field.ID) {
					c.error(node.Range(), "prop-elimination", "this field depends on a hidden computational witness; match the proof into Prop instead")
					return bad()
				}
			}
		}
		replacements := map[uint64]term{}
		for i := 0; i < index; i++ {
			field := record.Fields[i]
			replacements[field.ID] = &fieldProjection{Value: base.value, Index: i, Type: c.k.Substitute(field.Type, replacements)}
		}
		typ := c.k.Substitute(record.Fields[index].Type, replacements)
		c.info(node.Field, typ, base.status, env)
		return judgment{value: &fieldProjection{Value: base.value, Index: index, Type: typ}, typ: typ, status: base.status}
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
	array, ok := c.k.Reduce(base.typ).(*arrayType)
	if !ok {
		c.error(node.Value.Range(), "index-type", "only arrays can be indexed")
		return bad()
	}
	state := combine(base.status, index.status)
	i, iOK := c.k.Reduce(index.value).(literal)
	n, nOK := c.k.Reduce(array.Length).(literal)
	valid := false
	if iOK && nOK {
		i, a := new(big.Int).SetString(i.Text, 10)
		n, b := new(big.Int).SetString(n.Text, 10)
		valid = a && b && i.Sign() >= 0 && i.Cmp(n) < 0
	}
	if !valid {
		c.error(node.Range(), "index-bounds", "array indexing requires a statically known index within bounds")
		state = Invalid
	}
	return judgment{value: &arrayProjection{Value: base.value, Index: index.value, Type: array.Element}, typ: array.Element, status: state}
}

func (c *checker) dataDeclaration(node *parser.TypeDecl, env environment) (environment, Status) {
	levels, levelEnv := c.universeParameters(node, append(append([]parser.Parameter{}, node.Params...), node.Indices...), env)
	params, inner, state := c.parameters(node.Params, levelEnv)
	params = append(levels, params...)
	var forced term
	if node.Universe != nil {
		kind := c.infer(node.Universe, inner)
		state = combine(state, kind.status)
		if _, ok := c.k.SortLevel(kind.value); ok {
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
			value, typ = &functionValue{Type: signature, Body: value}, signature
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
		if value, ok := c.k.Reduce(entry.symbol.value).(variable); ok && !seenCaptures[value.ID] {
			captures = append([]parameter{value}, captures...)
			seenCaptures[value.ID] = true
		}
	}
	uniform := append(append([]parameter{}, captures...), params...)
	definition := &dataDefinition{ID: c.fresh(), Name: node.Name.Name, Params: uniform, Indices: indices, Kind: universe(1)}
	all := append(append([]parameter{}, uniform...), indices...)
	public := append(append([]parameter{}, params...), indices...)
	args := make([]term, len(all))
	for i, p := range all {
		args[i] = p
	}
	self := &dataType{Definition: definition, Args: args}
	if forced != nil {
		definition.Kind = forced
	}

	// Recheck recursive payloads with the inferred universe, including erased type applications.
	infoStart := len(c.result.Infos)
	checkConstructors := func() (term, Status) {
		var selfValue term = self
		var selfType term = definition.Kind
		if len(public) > 0 {
			signature := c.functionType(public, definition.Kind)
			selfValue, selfType = &functionValue{Type: signature, Body: self}, signature
		}
		selfEnv := inner.add(&symbol{variable: variable{ID: c.fresh(), Name: node.Name.Name, Type: selfType}, value: selfValue, status: Checked, typeState: Checked, frame: env.frame})
		return c.constructors(sum, definition, selfEnv)
	}
	inferred, constructorState := checkConstructors()
	state = combine(state, constructorState)
	if forced == nil {
		previous := definition.Kind
		definition.Kind = inferred
		if state == Checked && !c.k.Equal(previous, inferred) {
			c.result.Infos = c.result.Infos[:infoStart]
			definition.Constructors = nil
			validated, nextState := checkConstructors()
			state = combine(state, nextState)
			if state == Checked && !c.k.Equal(inferred, validated) {
				c.error(node.Range(), "universe-level", "recursive data universe does not stabilize")
				state = Invalid
			}
		}
	} else if !c.k.FitsSort(inferred, forced) {
		c.error(node.Universe.Range(), "universe-level", "constructor fields do not fit the declared universe")
		state = Invalid
	}
	var value term = self
	var typ term = definition.Kind
	if len(public) > 0 {
		signature := c.functionType(public, definition.Kind)
		value, typ = &functionValue{Type: signature, Body: self}, signature
	}
	definition.Complete = state == Checked
	for _, param := range definition.Params {
		positive := true
		for _, constructor := range definition.Constructors {
			positive = positive && c.k.PositiveParameter(constructor.Payload, param.ID, definition)
		}
		definition.PositiveParams = append(definition.PositiveParams, positive)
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
			if record, ok := payload.value.(*recordType); ok && c.k.CanEliminate(record, universe(1)) {
				constructorEnv.frame = c.fresh()
				for _, field := range record.Fields {
					constructorEnv = constructorEnv.add(&symbol{variable: field, value: field, status: Checked, typeState: Checked, frame: constructorEnv.frame})
				}
			}
			var resultIndices []term
			if field.Result != nil {
				result := c.typeExpression(field.Result, constructorEnv)
				state = combine(state, result.status)
				resultType, ok := c.k.Reduce(result.value).(*dataType)
				if !ok || resultType.Definition != definition || len(resultType.Args) != len(definition.Params)+len(definition.Indices) {
					c.error(field.Result.Range(), "constructor-result", "constructor result must be an application of "+definition.Name)
					state = Invalid
				} else {
					for i, param := range definition.Params {
						if !c.k.Equal(resultType.Args[i], param) {
							c.error(field.Result.Range(), "uniform-parameter", "constructor parameters must remain unchanged")
							state = Invalid
						}
					}
					resultIndices = resultType.Args[len(definition.Params):]
				}
			} else if len(definition.Indices) > 0 {
				c.error(field.Range(), "constructor-result", "indexed constructors require an explicit result type")
				state = Invalid
			}
			if !c.k.Positive(payload.value, definition) {
				c.error(field.Type.Range(), "strict-positivity", "recursive occurrences must be strictly positive and preserve uniform parameters")
				state = Invalid
			}
			definition.Constructors = append(definition.Constructors, constructor{Name: name.Name, Payload: payload.value, Indices: resultIndices})
			c.info(name, payload.value, payload.status, constructorEnv)
		}
	}
	return c.k.MaximumSort(kinds, 1), state
}

func intTerm(n int) term { return literal{Type: primitive("int"), Text: fmt.Sprint(n)} }
