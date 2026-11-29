package typecheck

func (c *checker) makeRecursor(definition *dataDefinition) *recursor {
	params := append([]parameter{}, definition.params...)
	args := []term{}
	for _, param := range append(append([]parameter{}, definition.params...), definition.indices...) {
		args = append(args, param)
	}
	source := &dataType{definition: definition, args: args}
	var target term = universe(0)
	universeParams := 0
	if c.k.canEliminate(source, universe(1)) {
		level := parameter{id: c.fresh(), name: "u", typ: primitive("Level")}
		params = append([]parameter{level}, params...)
		target = c.k.sortTerm(level)
		universeParams = 1
	}
	scrutinee := parameter{id: c.fresh(), name: "value", typ: source}
	motiveParams := append(append([]parameter{}, definition.indices...), scrutinee)
	motive := parameter{id: c.fresh(), name: "P", typ: c.functionType(motiveParams, target)}
	params = append(params, motive)
	for i, constructor := range definition.constructors {
		payload, indices := c.k.constructorType(source, i)
		fields, value := c.payloadParameters(payload)
		caseParams := append([]parameter{}, fields...)
		for _, field := range fields {
			for _, typ := range c.inductionTypes(field.typ, field, definition, motive) {
				caseParams = append(caseParams, parameter{id: c.fresh(), name: "ih" + field.name, typ: typ})
			}
		}
		constructorType := &dataType{definition: definition, args: append(append([]term{}, args[:len(definition.params)]...), indices...)}
		constructed := &constructorValue{typ: constructorType, constructor: i, payload: value}
		result := term(&application{function: motive, args: append(append([]term{}, indices...), constructed)})
		if len(caseParams) > 0 {
			result = c.functionType(caseParams, result)
		}
		params = append(params, parameter{id: c.fresh(), name: constructor.name, typ: result})
	}
	params = append(params, definition.indices...)
	params = append(params, scrutinee)
	indices := []term{}
	for _, index := range definition.indices {
		indices = append(indices, index)
	}
	result := &application{function: motive, args: append(indices, scrutinee)}
	signature, _ := c.k.substituteSignature(c.functionType(params, result), nil)
	return &recursor{definition: definition, typ: signature, universeParams: universeParams}
}

func (c *checker) payloadParameters(payload term) ([]parameter, term) {
	if record, ok := payload.(*recordType); ok && c.k.canEliminate(record, universe(1)) {
		values := make([]term, len(record.fields))
		for i, field := range record.fields {
			values[i] = field
		}
		return record.fields, &recordValue{typ: record, fields: values}
	}
	param := parameter{id: c.fresh(), name: "value", typ: payload}
	return []parameter{param}, param
}

func (c *checker) inductionTypes(typ, value term, definition *dataDefinition, motive term) []term {
	if !c.k.step() {
		return nil
	}
	switch typ := c.k.reduce(typ).(type) {
	case *dataType:
		if typ.definition == definition {
			return []term{&application{function: motive, args: append(append([]term{}, typ.args[len(definition.params):]...), value)}}
		}
	case *recordType:
		if !c.k.canEliminate(typ, universe(1)) {
			return nil
		}
		var result []term
		for _, field := range c.k.payloadValues(value) {
			result = append(result, c.inductionTypes(c.k.typeOf(field), field, definition, motive)...)
		}
		return result
	case *functionType:
		signature, _ := c.k.substituteSignature(typ, nil)
		args := []term{}
		for _, p := range signature.params {
			args = append(args, p)
		}
		applied := &application{function: value, args: args}
		var result []term
		for _, child := range c.inductionTypes(signature.result, applied, definition, motive) {
			result = append(result, c.functionType(signature.params, child))
		}
		return result
	}
	return nil
}

func (k *kernel) reduceRecursor(rec *recursor, args []term) term {
	definition := rec.definition
	value, ok := k.reduce(args[len(args)-1]).(*constructorValue)
	if !ok || value.typ.definition != definition {
		return nil
	}
	caseStart := rec.universeParams + len(definition.params) + 1
	selected := args[caseStart+value.constructor]
	fields := k.payloadValues(value.payload)
	caseArgs := append([]term{}, fields...)
	for _, field := range fields {
		caseArgs = append(caseArgs, k.inductionValues(k.typeOf(field), field, rec, args)...)
	}
	if len(caseArgs) == 0 {
		return selected
	}
	return &application{function: selected, args: caseArgs}
}

func (k *kernel) inductionValues(typ, value term, rec *recursor, args []term) []term {
	if !k.step() {
		return nil
	}
	definition := rec.definition
	switch typ := k.reduce(typ).(type) {
	case *dataType:
		if typ.definition == definition {
			prefix := rec.universeParams + len(definition.params) + 1 + len(definition.constructors)
			call := append(append([]term{}, args[:prefix]...), typ.args[len(definition.params):]...)
			return []term{&application{function: rec, args: append(call, value)}}
		}
	case *recordType:
		if !k.canEliminate(typ, universe(1)) {
			return nil
		}
		var result []term
		for _, field := range k.payloadValues(value) {
			result = append(result, k.inductionValues(k.typeOf(field), field, rec, args)...)
		}
		return result
	case *functionType:
		signature, _ := k.substituteSignature(typ, nil)
		values := []term{}
		for _, p := range signature.params {
			values = append(values, p)
		}
		applied := &application{function: value, args: values}
		var result []term
		for _, body := range k.inductionValues(signature.result, applied, rec, args) {
			result = append(result, &functionValue{typ: k.functionType(signature.params, k.typeOf(body)), body: body})
		}
		return result
	}
	return nil
}
