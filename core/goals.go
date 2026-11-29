package core

// GoalDeclaration is an elaboration-time contextual metavariable. Context and
// Type are fixed at creation; only a checked assignment may populate Value.
type GoalDeclaration struct {
	ID          uint64
	Context     []Parameter
	Type, Value Term
}

// GoalReference keeps the explicit substitution belonging to one use site.
// Completed constructions must erase these nodes before independent verification.
type GoalReference struct {
	Goal      *GoalDeclaration
	Arguments map[uint64]Term
}

func (*GoalReference) coreTerm() {}

func (k *Kernel) substituteGoal(ref *GoalReference, replacements map[uint64]Term) Term {
	arguments := map[uint64]Term{}
	for _, variable := range ref.Goal.Context {
		var value Term = variable
		if arg, exists := ref.Arguments[variable.ID]; exists {
			value = arg
		}
		arguments[variable.ID] = k.Substitute(value, replacements)
	}
	if ref.Goal.Value != nil {
		return k.Substitute(ref.Goal.Value, arguments)
	}
	return &GoalReference{Goal: ref.Goal, Arguments: arguments}
}

func (k *Kernel) goalAllowed(ref *GoalReference, id uint64, allowed, bound map[uint64]bool) bool {
	if ref.Goal.Value != nil {
		return k.Allowed(k.Substitute(ref.Goal.Value, ref.Arguments), id, allowed, bound)
	}
	for _, variable := range ref.Goal.Context {
		var value Term = variable
		if arg, exists := ref.Arguments[variable.ID]; exists {
			value = arg
		}
		if !k.Allowed(value, id, allowed, bound) {
			return false
		}
	}
	return true
}

// Children returns a fresh slice for read-only elaboration and validation walks.
func Children(t Term) []Term { return append([]Term(nil), termChildren(t)...) }
