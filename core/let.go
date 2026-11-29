package core

// Let binds a computation once. Surface assignments create successive bindings.
type Let struct {
	Binding     Parameter
	Value, Body Term
}

// Reference names a closed definition. Its immutable body is shared across uses.
type Reference struct {
	Name        string
	Type, Value Term
}

func (*Let) coreTerm()       {}
func (*Reference) coreTerm() {}

func (k *Kernel) definition(id uint64, value Term) func() {
	if k.Definitions == nil {
		k.Definitions = map[uint64]Term{}
	}
	old, present := k.Definitions[id]
	k.Definitions[id] = value
	return func() {
		if present {
			k.Definitions[id] = old
		} else {
			delete(k.Definitions, id)
		}
	}
}
