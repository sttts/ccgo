package core

func (k *Kernel) ConstructorType(t *DataType, index int) (Term, []Term) {
	constructor := t.Definition.Constructors[index]
	replacements := map[uint64]Term{}
	for i, param := range t.Definition.Params {
		replacements[param.ID] = t.Args[i]
	}
	if record, ok := k.Reduce(constructor.Payload).(*RecordType); ok {
		payload, active := k.SubstituteRecord(record, replacements)
		return payload, k.SubstituteList(constructor.Indices, active)
	}
	return k.Substitute(constructor.Payload, replacements), k.SubstituteList(constructor.Indices, replacements)
}

// projectRecord instantiates the field telescope in order, so a field's
// projection type may depend on projections of earlier fields.
func (k *Kernel) projectRecord(record *RecordType, value Term, replacements map[uint64]Term) ([]Term, map[uint64]Term) {
	fields := make([]Term, len(record.Fields))
	active := make(map[uint64]Term, len(replacements)+len(fields))
	for id, t := range replacements {
		active[id] = t
	}
	for i, field := range record.Fields {
		fields[i] = &FieldProjection{Value: value, Index: i, Type: k.Substitute(field.Type, active)}
		active[field.ID] = fields[i]
	}
	return fields, active
}

func (k *Kernel) Positive(t Term, definition *DataDefinition) bool {
	if !k.Step() {
		return false
	}
	switch t := k.Reduce(t).(type) {
	case *DataType:
		if t.Definition == definition {
			for i, param := range definition.Params {
				if i >= len(t.Args) || !k.Equal(t.Args[i], param) {
					return false
				}
			}
			for _, arg := range t.Args {
				if k.OccursData(arg, definition) {
					return false
				}
			}
			return true
		}
		for i, arg := range t.Args {
			if k.OccursData(arg, definition) && (i >= len(t.Definition.PositiveParams) || !t.Definition.PositiveParams[i] || !k.Positive(arg, definition)) {
				return false
			}
		}
	case *RecordType:
		for _, field := range t.Fields {
			if !k.Positive(field.Type, definition) {
				return false
			}
		}
	case *FunctionType:
		for _, param := range t.Params {
			if k.OccursData(param.Type, definition) {
				return false
			}
		}
		return k.Positive(t.Result, definition)
	case *ArrayType:
		return !k.OccursData(t.Length, definition) && k.Positive(t.Element, definition)
	default:
		return !k.OccursData(t, definition)
	}
	return true
}

func (k *Kernel) PositiveParameter(t Term, id uint64, owner *DataDefinition) bool {
	if !k.Step() {
		return false
	}
	switch t := k.Reduce(t).(type) {
	case Variable:
		return t.ID == id || !k.TermHasVariable(t, id)
	case *RecordType:
		for _, field := range t.Fields {
			if !k.PositiveParameter(field.Type, id, owner) {
				return false
			}
		}
		return true
	case *FunctionType:
		for _, param := range t.Params {
			if k.TermHasVariable(param.Type, id) {
				return false
			}
		}
		return k.PositiveParameter(t.Result, id, owner)
	case *ArrayType:
		return !k.TermHasVariable(t.Length, id) && k.PositiveParameter(t.Element, id, owner)
	case *DataType:
		for i, arg := range t.Args {
			if !k.TermHasVariable(arg, id) {
				continue
			}
			if i >= len(t.Definition.Params) {
				return false
			}
			if t.Definition == owner {
				continue
			}
			if i >= len(t.Definition.PositiveParams) || !t.Definition.PositiveParams[i] || !k.PositiveParameter(arg, id, owner) {
				return false
			}
		}
		return true
	default:
		return !k.TermHasVariable(t, id)
	}
}

func (k *Kernel) OccursData(t Term, definition *DataDefinition) bool {
	if !k.Step() {
		return true
	}
	t = k.Reduce(t)
	if head, ok := t.(*DataType); ok && head.Definition == definition {
		return true
	}
	for _, child := range termChildren(t) {
		if k.OccursData(child, definition) {
			return true
		}
	}
	return false
}

func (k *Kernel) CanEliminate(source, target Term) bool {
	if level, ok := k.SortLevel(k.TypeOf(source)); ok && k.NonzeroLevel(level) {
		return true
	}
	if sort, ok := k.Reduce(k.TypeOf(target)).(Universe); ok && sort == 0 {
		return true
	}
	fields := []Parameter{}
	switch source := k.Reduce(source).(type) {
	case *RecordType:
		fields = source.Fields
	case *DataType:
		if len(source.Definition.Constructors) == 0 {
			return true
		}
		if len(source.Definition.Constructors) != 1 {
			return false
		}
		payload, indices := k.ConstructorType(source, 0)
		if record, ok := payload.(*RecordType); ok {
			fields = record.Fields
		} else {
			fields = []Parameter{{Type: payload}}
		}
		for _, field := range fields {
			if kind, ok := k.Reduce(k.TypeOf(field.Type)).(Universe); ok && kind == 0 {
				continue
			}
			determined := false
			for _, index := range indices {
				if variable, ok := k.Reduce(index).(Variable); ok && variable.ID == field.ID {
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
		if kind, ok := k.Reduce(k.TypeOf(field.Type)).(Universe); !ok || kind != 0 {
			return false
		}
	}
	return true
}
