package core

// IsSubterm follows stored components of a known strict subterm. Reduction may
// expose such a component, but the result of a neutral call need not be stored
// in the function being called.
func (k *Kernel) IsSubterm(t Term, known func(uint64) bool) bool {
	switch t := k.Reduce(t).(type) {
	case Variable:
		return known(t.ID)
	case *FieldProjection:
		return k.IsSubterm(t.Value, known)
	case *ArrayProjection:
		return k.IsSubterm(t.Value, known)
	}
	return false
}
