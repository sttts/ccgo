package core

// BranchEquation refines a possible branch using equalities between data values.
func (k *Kernel) BranchEquation(left, right Term, replacements map[uint64]Term) bool {
	if !k.Step() {
		return true
	}
	left, right = k.Reduce(k.Substitute(left, replacements)), k.Reduce(k.Substitute(right, replacements))
	wasRigid := k.Rigid
	k.Rigid = true
	equal := k.Equal(left, right)
	k.Rigid = wasRigid
	if equal {
		return true
	}

	// Proofs can become interchangeable when other index equations make their
	// types equal. An open sort can also specialize to Prop.
	if !k.hasNonProofType(left) || !k.hasNonProofType(right) {
		return true
	}
	if variable, ok := right.(Variable); ok {
		if !k.TermHasVariable(left, variable.ID) {
			replacements[variable.ID] = left
			return true
		}
	}
	if variable, ok := left.(Variable); ok {
		if !k.TermHasVariable(right, variable.ID) {
			replacements[variable.ID] = right
			return true
		}
	}
	if left, ok := left.(*ConstructorValue); ok {
		if right, ok := right.(*ConstructorValue); ok {
			if left.Type.Definition != right.Type.Definition || left.Constructor != right.Constructor {
				return false
			}
			return k.BranchEquation(left.Payload, right.Payload, replacements)
		}
	}
	if left, ok := left.(*RecordValue); ok {
		if right, ok := right.(*RecordValue); ok && len(left.Fields) == len(right.Fields) {
			for i := range left.Fields {
				if !k.BranchEquation(left.Fields[i], right.Fields[i], replacements) {
					return false
				}
			}
			return true
		}
	}
	if left, ok := left.(Literal); ok {
		if right, ok := right.(Literal); ok {
			return left == right
		}
	}
	return true
}

func (k *Kernel) hasNonProofType(t Term) bool {
	level, ok := k.SortLevel(k.TypeOf(k.TypeOf(t)))
	return ok && k.NonzeroLevel(level)
}

func (k *Kernel) TermHasVariable(t Term, id uint64) bool {
	if !k.Step() {
		return true
	}
	t = k.Reduce(t)
	if variable, ok := t.(Variable); ok && variable.ID == id {
		return true
	}
	if _, open := t.(*Meta); open {
		return true
	}
	for _, child := range termChildren(t) {
		if k.TermHasVariable(child, id) {
			return true
		}
	}
	return false
}
