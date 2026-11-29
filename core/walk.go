package core

// Inductive definitions are shared heads, not children; their applications carry all captures.
func termChildren(t Term) []Term {
	switch t := t.(type) {
	case *GoalReference:
		children := []Term{t.Goal.Type}
		if t.Goal.Value != nil {
			children = append(children, t.Goal.Value)
		}
		for _, arg := range t.Arguments {
			children = append(children, arg)
		}
		return children
	case *Reference:
		return []Term{t.Type, t.Value}
	case *Let:
		return []Term{t.Binding.Type, t.Value, t.Body}
	case Variable:
		return []Term{t.Type}
	case *FunctionType:
		children := []Term{t.Result}
		for _, p := range t.Params {
			children = append(children, p.Type)
		}
		return children
	case *FunctionValue:
		return []Term{t.Type, t.Body}
	case *Application:
		return append(append([]Term{}, t.Args...), t.Function)
	case *MultipleType:
		return t.Types
	case *MultipleValue:
		return append(append([]Term{}, t.Values...), t.Type)
	case *ResultProjection:
		return []Term{t.Value, t.Type}
	case *Operation:
		return append(append([]Term{}, t.Args...), t.Type)
	case *Hole:
		return []Term{t.Type}
	case *Meta:
		if t.Solution != nil {
			return []Term{t.Solution, t.Type}
		}
		return []Term{t.Type}
	case *RecordType:
		children := []Term{t.Kind}
		for _, f := range t.Fields {
			children = append(children, f.Type)
		}
		return children
	case *RecordValue:
		return append(append([]Term{}, t.Fields...), t.Type)
	case *FieldProjection:
		return []Term{t.Value, t.Type}
	case *ArrayType:
		return []Term{t.Length, t.Element, t.Kind}
	case *ArrayValue:
		return append(append([]Term{}, t.Values...), t.Type)
	case *ArrayProjection:
		return []Term{t.Value, t.Index, t.Type}
	case *DataType:
		return t.Args
	case *ConstructorValue:
		return []Term{t.Type, t.Payload}
	case *recursor:
		return []Term{t.Type}
	case *Case:
		children := []Term{t.Test, t.Motive.Parameter.Type, t.Motive.Body}
		for _, arm := range t.Arms {
			if arm.Body != nil {
				children = append(children, arm.Body)
			}
			for _, p := range arm.Params {
				children = append(children, p.Type)
			}
		}
		return children
	case *symbolicSort, *LevelPlus, *levelMaximum, *levelProduct:
		return levelChildren(t)
	}
	return nil
}
