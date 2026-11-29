package core

// NewCase records an explicit result family. Constructor arms retain the
// payload binding mode selected during elaboration, rather than binding folds.
func (k *Kernel) NewCase(test, result Term, arms []CaseArm) *Case {
	parameter := Parameter{ID: FreshIdentity(), Name: "$case", Type: k.TypeOf(test)}
	if value, ok := test.(Variable); ok {
		result = k.Substitute(result, map[uint64]Term{value.ID: parameter})
	}
	return &Case{Test: test, Arms: arms, Motive: Motive{Parameter: parameter, Body: result}}
}

func (k *Kernel) CaseType(value *Case) Term {
	return k.Substitute(value.Motive.Body, map[uint64]Term{value.Motive.Parameter.ID: value.Test})
}
