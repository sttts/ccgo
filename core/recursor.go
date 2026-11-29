package core

func (k *Kernel) MakeRecursor(definition *DataDefinition) *recursor {
	params := append([]Parameter{}, definition.Params...)
	args := []Term{}
	for _, param := range append(append([]Parameter{}, definition.Params...), definition.Indices...) {
		args = append(args, param)
	}
	source := &DataType{Definition: definition, Args: args}
	var target Term = Universe(0)
	universeParams := 0
	if k.CanEliminate(source, Universe(1)) {
		level := Parameter{ID: FreshIdentity(), Name: "u", Type: Primitive("Level")}
		params = append([]Parameter{level}, params...)
		target = k.SortTerm(level)
		universeParams = 1
	}
	scrutinee := Parameter{ID: FreshIdentity(), Name: "value", Type: source}
	motiveParams := append(append([]Parameter{}, definition.Indices...), scrutinee)
	motive := Parameter{ID: FreshIdentity(), Name: "P", Type: k.FunctionType(motiveParams, target)}
	params = append(params, motive)
	for i, constructor := range definition.Constructors {
		payload, indices := k.ConstructorType(source, i)
		fields, value := k.PayloadParameters(payload)
		caseParams := append([]Parameter{}, fields...)
		for _, field := range fields {
			for _, typ := range k.InductionTypes(field.Type, field, definition, motive) {
				caseParams = append(caseParams, Parameter{ID: FreshIdentity(), Name: "ih" + field.Name, Type: typ})
			}
		}
		constructorType := &DataType{Definition: definition, Args: append(append([]Term{}, args[:len(definition.Params)]...), indices...)}
		constructed := &ConstructorValue{Type: constructorType, Constructor: i, Payload: value}
		result := Term(&Application{Function: motive, Args: append(append([]Term{}, indices...), constructed)})
		if len(caseParams) > 0 {
			result = k.FunctionType(caseParams, result)
		}
		params = append(params, Parameter{ID: FreshIdentity(), Name: constructor.Name, Type: result})
	}
	params = append(params, definition.Indices...)
	params = append(params, scrutinee)
	indices := []Term{}
	for _, index := range definition.Indices {
		indices = append(indices, index)
	}
	result := &Application{Function: motive, Args: append(indices, scrutinee)}
	signature, _ := k.SubstituteSignature(k.FunctionType(params, result), nil)
	return &recursor{Definition: definition, Type: signature, UniverseParams: universeParams}
}

func (k *Kernel) PayloadParameters(payload Term) ([]Parameter, Term) {
	if record, ok := k.Reduce(payload).(*RecordType); ok && k.CanEliminate(record, Universe(1)) {
		values := make([]Term, len(record.Fields))
		for i, field := range record.Fields {
			values[i] = field
		}
		return record.Fields, &RecordValue{Type: record, Fields: values}
	}
	param := Parameter{ID: FreshIdentity(), Name: "value", Type: payload}
	return []Parameter{param}, param
}

func (k *Kernel) InductionTypes(typ, value Term, definition *DataDefinition, motive Term) []Term {
	if !k.Step() {
		return nil
	}
	switch typ := k.Reduce(typ).(type) {
	case *DataType:
		if typ.Definition == definition {
			return []Term{&Application{Function: motive, Args: append(append([]Term{}, typ.Args[len(definition.Params):]...), value)}}
		}
	case *RecordType:
		if !k.CanEliminate(typ, Universe(1)) {
			return nil
		}
		var result []Term
		for _, field := range k.PayloadValues(value) {
			result = append(result, k.InductionTypes(k.TypeOf(field), field, definition, motive)...)
		}
		return result
	case *FunctionType:
		signature, _ := k.SubstituteSignature(typ, nil)
		args := []Term{}
		for _, p := range signature.Params {
			args = append(args, p)
		}
		applied := &Application{Function: value, Args: args}
		var result []Term
		for _, child := range k.InductionTypes(signature.Result, applied, definition, motive) {
			result = append(result, k.FunctionType(signature.Params, child))
		}
		return result
	}
	return nil
}

func (k *Kernel) ReduceRecursor(rec *recursor, args []Term) Term {
	definition := rec.Definition
	value, ok := k.Reduce(args[len(args)-1]).(*ConstructorValue)
	if !ok || value.Type.Definition != definition {
		return nil
	}
	caseStart := rec.UniverseParams + len(definition.Params) + 1
	selected := args[caseStart+value.Constructor]
	fields := k.PayloadValues(value.Payload)
	caseArgs := append([]Term{}, fields...)
	for _, field := range fields {
		caseArgs = append(caseArgs, k.InductionValues(k.TypeOf(field), field, rec, args)...)
	}
	if len(caseArgs) == 0 {
		return selected
	}
	return &Application{Function: selected, Args: caseArgs}
}

func (k *Kernel) InductionValues(typ, value Term, rec *recursor, args []Term) []Term {
	if !k.Step() {
		return nil
	}
	definition := rec.Definition
	switch typ := k.Reduce(typ).(type) {
	case *DataType:
		if typ.Definition == definition {
			prefix := rec.UniverseParams + len(definition.Params) + 1 + len(definition.Constructors)
			call := append(append([]Term{}, args[:prefix]...), typ.Args[len(definition.Params):]...)
			return []Term{&Application{Function: rec, Args: append(call, value)}}
		}
	case *RecordType:
		if !k.CanEliminate(typ, Universe(1)) {
			return nil
		}
		var result []Term
		for _, field := range k.PayloadValues(value) {
			result = append(result, k.InductionValues(k.TypeOf(field), field, rec, args)...)
		}
		return result
	case *FunctionType:
		signature, _ := k.SubstituteSignature(typ, nil)
		values := []Term{}
		for _, p := range signature.Params {
			values = append(values, p)
		}
		applied := &Application{Function: value, Args: values}
		var result []Term
		for _, body := range k.InductionValues(signature.Result, applied, rec, args) {
			result = append(result, &FunctionValue{Type: k.FunctionType(signature.Params, k.TypeOf(body)), Body: body})
		}
		return result
	}
	return nil
}
