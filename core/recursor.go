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
	hypothesisType := func(indices []Term, child Term) Term {
		return &Application{Function: motive, Args: append(indices, child)}
	}
	functionType := func(params []Parameter, result Term) Term {
		return k.FunctionType(params, result)
	}
	for i, constructor := range definition.Constructors {
		payload, indices := k.ConstructorType(source, i)
		fields, value := k.PayloadParameters(payload)
		caseParams := append([]Parameter{}, fields...)
		for _, field := range fields {
			for _, typ := range k.inductionTerms(field.Type, field, nil, definition, hypothesisType, functionType) {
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
	if record := k.payloadRecord(payload); record != nil {
		values := make([]Term, len(record.Fields))
		for i, field := range record.Fields {
			values[i] = field
		}
		return record.Fields, &RecordValue{Type: record, Fields: values}
	}
	param := Parameter{ID: FreshIdentity(), Name: "value", Type: payload}
	return []Parameter{param}, param
}

func (k *Kernel) payloadRecord(payload Term) *RecordType {
	if record, ok := k.Reduce(payload).(*RecordType); ok && k.CanEliminate(record, Universe(1)) {
		return record
	}
	return nil
}

func (k *Kernel) ReduceRecursor(rec *recursor, args []Term) Term {
	definition := rec.Definition
	value, ok := k.Reduce(args[len(args)-1]).(*ConstructorValue)
	if !ok || value.Type.Definition != definition || value.Constructor < 0 || value.Constructor >= len(definition.Constructors) {
		return nil
	}
	caseStart := rec.UniverseParams + len(definition.Params) + 1
	selected := args[caseStart+value.Constructor]
	replacements := make(map[uint64]Term, len(definition.Params))
	for i, parameter := range definition.Params {
		replacements[parameter.ID] = args[rec.UniverseParams+i]
	}
	hypothesisValue := func(indices []Term, child Term) Term {
		prefix := caseStart + len(definition.Constructors)
		call := append(append([]Term{}, args[:prefix]...), indices...)
		return &Application{Function: rec, Args: append(call, child)}
	}
	functionValue := func(params []Parameter, body Term) Term {
		return &FunctionValue{Type: k.FunctionType(params, k.TypeOf(body)), Body: body}
	}

	// The case signature is built before the uniform parameters are supplied.
	// Use that same payload form and recursive occurrences after instantiation.
	payload := definition.Constructors[value.Constructor].Payload
	var caseArgs []Term
	if record := k.payloadRecord(payload); record != nil {
		fields, active := k.projectRecord(record, value.Payload, replacements)
		caseArgs = append(caseArgs, fields...)
		for i, field := range record.Fields {
			caseArgs = append(caseArgs, k.inductionTerms(field.Type, fields[i], active, definition, hypothesisValue, functionValue)...)
		}
	} else {
		caseArgs = []Term{value.Payload}
		caseArgs = append(caseArgs, k.inductionTerms(payload, value.Payload, replacements, definition, hypothesisValue, functionValue)...)
	}
	if len(caseArgs) == 0 {
		return selected
	}
	return &Application{Function: selected, Args: caseArgs}
}

// inductionTerms walks the declared shape. Substitution only instantiates
// indices and binder types, and cannot add fields or recursive occurrences.
func (k *Kernel) inductionTerms(typ, value Term, replacements map[uint64]Term, definition *DataDefinition,
	recursive func([]Term, Term) Term, function func([]Parameter, Term) Term,
) []Term {
	switch typ := k.Reduce(typ).(type) {
	case *DataType:
		if typ.Definition == definition {
			return []Term{recursive(k.SubstituteList(typ.Args[len(definition.Params):], replacements), value)}
		}
	case *RecordType:
		if !k.CanEliminate(typ, Universe(1)) {
			return nil
		}
		fields, active := k.projectRecord(typ, value, replacements)
		var result []Term
		for i, field := range typ.Fields {
			result = append(result, k.inductionTerms(field.Type, fields[i], active, definition, recursive, function)...)
		}
		return result
	case *FunctionType:
		signature, active := k.SubstituteSignature(typ, replacements)
		values := []Term{}
		for _, p := range signature.Params {
			values = append(values, p)
		}
		applied := &Application{Function: value, Args: values}
		var result []Term
		for _, child := range k.inductionTerms(typ.Result, applied, active, definition, recursive, function) {
			result = append(result, function(signature.Params, child))
		}
		return result
	}
	return nil
}
