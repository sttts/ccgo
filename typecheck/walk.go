package typecheck

// Inductive definitions are shared heads, not children; their applications carry all captures.
func termChildren(t term) []term {
	switch t := t.(type) {
	case variable:
		return []term{t.typ}
	case *functionType:
		children := []term{t.result}
		for _, p := range t.params {
			children = append(children, p.typ)
		}
		return children
	case *functionValue:
		return []term{t.typ, t.body}
	case *application:
		return append(append([]term{}, t.args...), t.function)
	case *multipleType:
		return t.types
	case *multipleValue:
		return append(append([]term{}, t.values...), t.typ)
	case *resultProjection:
		return []term{t.value, t.typ}
	case *operation:
		return append(append([]term{}, t.args...), t.typ)
	case *choice:
		return []term{t.test, t.yes, t.no, t.typ}
	case *hole:
		return []term{t.typ}
	case *meta:
		if t.solution != nil {
			return []term{t.solution, t.typ}
		}
		return []term{t.typ}
	case *recordType:
		children := []term{t.kind}
		for _, f := range t.fields {
			children = append(children, f.typ)
		}
		return children
	case *recordValue:
		return append(append([]term{}, t.fields...), t.typ)
	case *fieldProjection:
		return []term{t.value, t.typ}
	case *arrayType:
		return []term{t.length, t.element, t.kind}
	case *arrayValue:
		return append(append([]term{}, t.values...), t.typ)
	case *arrayProjection:
		return []term{t.value, t.index, t.typ}
	case *dataType:
		return t.args
	case *constructorValue:
		return []term{t.typ, t.payload}
	case *recursor:
		return []term{t.typ}
	case *matchValue:
		children := []term{t.test, t.typ}
		for _, arm := range t.arms {
			if arm.body != nil {
				children = append(children, arm.body)
			}
			for _, p := range arm.params {
				children = append(children, p.typ)
			}
		}
		return children
	case *symbolicSort, *levelPlus, *levelMaximum, *levelProduct:
		return levelChildren(t)
	}
	return nil
}
