package core

func (v *verifier) definition(d *DataDefinition) {
	if d == nil || d.ID == 0 || !d.Complete {
		v.fail("unfinished inductive definition")
	}
	if known := v.identities[d.ID]; known != nil && known != d {
		v.fail("reused inductive identity")
	}
	v.identities[d.ID] = d
	if v.definitions[d] != 0 {
		if v.definitions[d] == 1 && v.owner != d {
			v.fail("mutually recursive inductive definitions require a joint positivity check")
		}
		return
	}
	v.definitions[d] = 1
	previousOwner := v.owner
	v.owner = d
	defer func() { v.owner = previousOwner }()
	env := v.telescope(d.Params, verificationScope{})
	v.sort(d.Kind, env)
	if _, ok := v.k.SortLevel(d.Kind); !ok {
		v.fail("invalid inductive universe")
	}
	v.telescope(d.Indices, env)
	kinds := []Term{}
	for _, ctor := range d.Constructors {
		v.shape(ctor.Payload, map[Term]bool{}, 0)
		kinds = append(kinds, v.sort(ctor.Payload, env))
		if !v.k.Positive(ctor.Payload, d) {
			v.fail("nonpositive inductive definition")
		}
		inner := env
		if record, ok := ctor.Payload.(*RecordType); ok && v.k.CanEliminate(record, Universe(1)) {
			inner = v.telescope(record.Fields, inner)
		}
		if len(ctor.Indices) != len(d.Indices) {
			v.fail("invalid constructor index arity")
		}
		replacements := map[uint64]Term{}
		for i, p := range d.Indices {
			v.check(ctor.Indices[i], v.k.Substitute(p.Type, replacements), inner)
			replacements[p.ID] = ctor.Indices[i]
		}
	}
	if !v.k.FitsSort(v.k.MaximumSort(kinds, 1), d.Kind) {
		v.fail("inductive universe too small")
	}
	if len(d.PositiveParams) != len(d.Params) {
		v.fail("invalid variance metadata")
	}
	for i, p := range d.Params {
		positive := true
		for _, ctor := range d.Constructors {
			positive = positive && v.k.PositiveParameter(ctor.Payload, p.ID, d)
		}
		if positive != d.PositiveParams[i] {
			v.fail("incorrect variance metadata")
		}
	}
	v.definitions[d] = 2
}

func (v *verifier) refined(env verificationScope, eq map[uint64]Term) verificationScope {
	result := verificationScope{}
	for id, t := range env {
		result[id] = v.k.Substitute(t, eq)
	}
	return result
}
func (v *verifier) caseTerm(t *Case, env verificationScope) Term {
	source := v.infer(t.Test, env)
	v.equal(t.Motive.Parameter.Type, source)
	v.sort(t.Motive.Body, v.bind(env, t.Motive.Parameter))
	result := v.k.CaseType(t)
	if !v.k.CanEliminate(source, result) {
		v.fail("forbidden case elimination from Prop")
	}
	switch shape := v.k.Reduce(source).(type) {
	case Primitive:
		if shape != "bool" || len(t.Arms) != 2 {
			v.fail("invalid boolean case")
		}
		for i, arm := range t.Arms {
			if len(arm.Params) != 0 || arm.Body == nil {
				v.fail("missing boolean branch")
			}
			text := "false"
			if i == 1 {
				text = "true"
			}
			constructed := Literal{Type: "bool", Text: text}
			eq := map[uint64]Term{t.Motive.Parameter.ID: constructed}
			if variable, ok := t.Test.(Variable); ok {
				eq[variable.ID] = constructed
			}
			v.branch(arm.Body, t.Motive.Body, env, eq)
		}
	case *RecordType:
		if len(t.Arms) != 1 {
			v.fail("invalid record case")
		}
		arm := t.Arms[0]
		inner, replacements := v.armParameters(shape.Fields, arm.Params, env)
		fields := make([]Term, len(arm.Params))
		for i, p := range arm.Params {
			fields[i] = p
		}
		constructed := &RecordValue{Type: shape, Fields: fields}
		replacements[t.Motive.Parameter.ID] = constructed
		if variable, ok := t.Test.(Variable); ok {
			replacements[variable.ID] = constructed
		}
		v.branch(arm.Body, t.Motive.Body, inner, replacements)
	case *DataType:
		d := shape.Definition
		if v.definitions[d] != 2 || len(t.Arms) != len(d.Constructors) {
			v.fail("invalid inductive case")
		}
		for index, arm := range t.Arms {
			payload, indices := v.k.ConstructorType(shape, index)
			canonical, value := v.k.PayloadParameters(payload)
			equations := map[uint64]Term{}
			possible := true
			for i, actual := range shape.Args[len(d.Params):] {
				if !v.k.BranchEquation(actual, indices[i], equations) {
					possible = false
					break
				}
			}
			if !possible {
				if arm.Body != nil {
					v.fail("nonempty impossible constructor branch")
				}
				continue
			}
			if arm.Body == nil {
				v.fail("missing constructor branch")
			}
			inner, renames := v.armParameters(canonical, arm.Params, env)
			value = v.k.Substitute(value, renames)
			indices = v.k.SubstituteList(indices, renames)
			equations = map[uint64]Term{}
			for i, actual := range shape.Args[len(d.Params):] {
				if !v.k.BranchEquation(actual, indices[i], equations) {
					v.fail("inconsistent branch binders")
				}
			}
			constructedType := &DataType{Definition: d, Args: append(append([]Term{}, shape.Args[:len(d.Params)]...), indices...)}
			constructed := &ConstructorValue{Type: constructedType, Constructor: index, Payload: value}
			equations[t.Motive.Parameter.ID] = constructed
			if variable, ok := t.Test.(Variable); ok {
				equations[variable.ID] = constructed
			}
			v.branch(arm.Body, t.Motive.Body, inner, equations)
		}
	default:
		v.fail("case over a noninductive type")
	}
	return result
}
func (v *verifier) armParameters(canonical, actual []Parameter, env verificationScope) (verificationScope, map[uint64]Term) {
	if len(canonical) != len(actual) {
		v.fail("incorrect constructor branch arity")
	}
	renames := map[uint64]Term{}
	for i, p := range canonical {
		v.equal(actual[i].Type, v.k.Substitute(p.Type, renames))
		v.sort(actual[i].Type, env)
		env = v.bind(env, actual[i])
		renames[p.ID] = actual[i]
	}
	return env, renames
}

// The guard reconstructs descent from case fields. The elaborator's chosen
// parameter is only a candidate; it is never itself evidence of termination.
func (v *verifier) guard(t Term, self uint64, index int, root uint64, d *DataDefinition, small map[uint64]bool, head bool) {
	if !v.k.Step() {
		v.fail("recursion verification budget exhausted")
	}
	if ref, ok := t.(*Reference); ok {
		v.guard(ref.Type, self, index, root, d, small, false)
		return
	}
	if let, ok := t.(*Let); ok {
		v.guard(let.Binding.Type, self, index, root, d, small, false)
		if lambda, ok := let.Value.(*FunctionValue); !ok || !v.containsSelf(lambda.Body, self) {
			v.guard(let.Value, self, index, root, d, small, false)
		}
		restore := v.k.definition(let.Binding.ID, let.Value)
		defer restore()
		v.guard(let.Body, self, index, root, d, small, false)
		return
	}
	if variable, ok := t.(Variable); ok && variable.ID == self {
		if !head {
			v.fail("recursive function escaped a direct call")
		}
		return
	}
	if app, ok := t.(*Application); ok {
		if variable, ok := app.Function.(Variable); ok && variable.ID == self {
			if index >= len(app.Args) || !v.smaller(app.Args[index], small) {
				v.fail("recursive argument does not decrease")
			}
			for _, arg := range app.Args {
				v.guard(arg, self, index, root, d, small, false)
			}
			return
		}
	}
	if app, ok := t.(*Application); ok {
		if lambda, ok := v.k.Reduce(app.Function).(*FunctionValue); ok && lambda.Self != self && len(lambda.Type.Params) == len(app.Args) && v.containsSelf(lambda.Body, self) {
			replacements := map[uint64]Term{}
			for i, p := range lambda.Type.Params {
				replacements[p.ID] = app.Args[i]
				v.guard(app.Args[i], self, index, root, d, small, false)
			}
			v.guard(v.k.Substitute(lambda.Body, replacements), self, index, root, d, small, false)
			return
		}
	}
	if variable, ok := t.(Variable); ok {
		if definition := v.k.Definitions[variable.ID]; definition != nil {
			v.guard(definition, self, index, root, d, small, false)
			return
		}
	}

	if c, ok := t.(*Case); ok {
		v.guard(c.Test, self, index, root, d, small, false)
		v.guard(c.Motive.Parameter.Type, self, index, root, d, small, false)
		v.guard(c.Motive.Body, self, index, root, d, small, false)
		descends := v.smaller(c.Test, small)
		if variable, ok := v.k.Reduce(c.Test).(Variable); ok && variable.ID == root {
			descends = true
		}
		for _, arm := range c.Arms {
			next := map[uint64]bool{}
			for id, b := range small {
				next[id] = b
			}
			for _, p := range arm.Params {
				v.guard(p.Type, self, index, root, d, small, false)
				if descends && v.k.OccursData(p.Type, d) {
					next[p.ID] = true
				}
			}
			if arm.Body != nil {
				v.guard(arm.Body, self, index, root, d, next, false)
			}
		}
		return
	}
	for _, child := range termChildren(t) {
		v.guard(child, self, index, root, d, small, false)
	}
}
func (v *verifier) smaller(t Term, small map[uint64]bool) bool {
	if !v.k.Step() {
		return false
	}
	switch t := v.k.Reduce(t).(type) {
	case Variable:
		return small[t.ID]
	case *FieldProjection:
		return v.smaller(t.Value, small)
	case *ArrayProjection:
		return v.smaller(t.Value, small)
	case *Application:
		return v.smaller(t.Function, small)
	}
	return false
}

func (v *verifier) containsSelf(t Term, self uint64) bool {
	if !v.k.Step() {
		v.fail("recursion verification budget exhausted")
	}
	if variable, ok := t.(Variable); ok {
		return variable.ID == self
	}
	if _, ok := t.(*Reference); ok {
		return false
	}
	for _, child := range termChildren(t) {
		if v.containsSelf(child, self) {
			return true
		}
	}
	return false
}

// CheckRecursion checks structural descent independently of surface annotations.
// Full Verify additionally checks the function's typing and closed context.
func CheckRecursion(function *FunctionValue) (err error) {
	defer func() {
		if failure := recover(); failure != nil {
			if e, ok := failure.(verificationError); ok {
				err = e
			} else {
				panic(failure)
			}
		}
	}()
	v := &verifier{k: &Kernel{Remaining: 100000, Rigid: true}, shaped: map[Term]bool{}}
	v.shape(function, map[Term]bool{}, 0)
	if function.Self == 0 {
		return nil
	}
	if function.Decreasing < 0 || function.Decreasing >= len(function.Type.Params) {
		v.fail("invalid decreasing parameter")
	}
	root := function.Type.Params[function.Decreasing]
	data, ok := v.k.Reduce(root.Type).(*DataType)
	if !ok {
		v.fail("recursion requires an inductive parameter")
	}
	v.guard(function.Body, function.Self, function.Decreasing, root.ID, data.Definition, map[uint64]bool{}, false)
	return nil
}

func (v *verifier) branch(body, result Term, env verificationScope, equations map[uint64]Term) {
	previous := v.k.Definitions
	refined := map[uint64]Term{}
	for id, value := range previous {
		refined[id] = v.k.Substitute(value, equations)
	}
	v.k.Definitions = refined
	defer func() { v.k.Definitions = previous }()
	v.check(body, v.k.Substitute(result, equations), v.refined(env, equations))
}
