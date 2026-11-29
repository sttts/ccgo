package core

import "testing"

func TestCaseInspectsOnlyTheOutermostConstructor(t *testing.T) {
	unit := &RecordType{Kind: Universe(1)}
	definition := &DataDefinition{ID: FreshIdentity(), Name: "Nat", Kind: Universe(1), Complete: true}
	nat := &DataType{Definition: definition}
	definition.Constructors = []Constructor{{Name: "Zero", Payload: unit}, {Name: "Succ", Payload: nat}}
	var number Term = &ConstructorValue{Type: nat, Payload: &RecordValue{Type: unit}}
	for range 100000 {
		number = &ConstructorValue{Type: nat, Constructor: 1, Payload: number}
	}
	kernel := &Kernel{Remaining: 100}
	predecessor := Parameter{ID: FreshIdentity(), Name: "predecessor", Type: nat}
	value := kernel.NewCase(number, Primitive("bool"), []CaseArm{
		{Body: Literal{Type: "bool", Text: "true"}, SplitPayload: true},
		{Params: []Parameter{predecessor}, Body: Literal{Type: "bool", Text: "false"}},
	})
	if got := kernel.Reduce(value); got != (Literal{Type: "bool", Text: "false"}) || kernel.Exhausted {
		t.Fatalf("Case traversed recursive fields: %T, budget=%d", got, kernel.Remaining)
	}
}

func TestConstructorCasePreservesItsPayloadBindingsAfterSpecialization(t *testing.T) {
	k := &Kernel{Remaining: 100000}
	a := Parameter{ID: FreshIdentity(), Name: "A", Type: Universe(1)}
	definition := &DataDefinition{
		ID: FreshIdentity(), Name: "Box", Params: []Parameter{a}, Kind: Universe(1), Complete: true,
		Constructors: []Constructor{{Name: "Mk", Payload: a}}, PositiveParams: []bool{true},
	}
	box := func(typ Term) *DataType {
		return &DataType{Definition: definition, Args: []Term{typ}}
	}
	scrutinee := Parameter{ID: FreshIdentity(), Name: "box", Type: box(a)}
	payload := Parameter{ID: FreshIdentity(), Name: "payload", Type: a}
	match := k.NewCase(scrutinee, a, []CaseArm{{Params: []Parameter{payload}, Body: payload}})
	open := &FunctionValue{Type: k.FunctionType([]Parameter{a, scrutinee}, a), Body: match}
	if err := Verify(open, open.Type); err != nil {
		t.Fatal(err)
	}

	flag := Parameter{ID: FreshIdentity(), Name: "Flag", Type: Primitive("bool")}
	count := Parameter{ID: FreshIdentity(), Name: "Count", Type: Primitive("int")}
	truth := Literal{Type: "bool", Text: "true"}
	two := Literal{Type: "int", Text: "2"}
	for _, test := range []struct {
		name   string
		fields []Parameter
		values []Term
	}{
		{name: "empty"},
		{name: "single field", fields: []Parameter{flag}, values: []Term{truth}},
		{name: "multiple fields", fields: []Parameter{count, flag}, values: []Term{two, truth}},
	} {
		t.Run(test.name, func(t *testing.T) {
			record := &RecordType{Kind: Universe(1), Fields: test.fields}
			value := &RecordValue{Type: record, Fields: test.values}
			constructed := &ConstructorValue{Type: box(record), Payload: value}
			specialized := k.Substitute(match, map[uint64]Term{a.ID: record, scrutinee.ID: constructed})
			if err := Verify(specialized, record); err != nil {
				t.Fatalf("specialized whole-payload case: %v", err)
			}
			params, rebuilt := k.PayloadParameters(record)
			split := k.NewCase(constructed, record, []CaseArm{{Params: params, Body: rebuilt, SplitPayload: true}})
			for _, term := range []Term{
				specialized, split, &Application{Function: open, Args: []Term{record, constructed}},
			} {
				reduced := k.Reduce(term)
				if !k.Equal(reduced, value) || !k.Equal(k.TypeOf(reduced), record) {
					t.Fatalf("reduction changed the payload or its type: %s : %s", Display(reduced), Display(k.TypeOf(reduced)))
				}
				if got, err := Evaluate(term, record, nil, 100000); err != nil || got != Display(value) {
					t.Fatalf("evaluation got %q, %v; want %s", got, err, Display(value))
				}
			}

			// The single-field variant has the same number of binders in both
			// modes. The verifier must still check the selected binder types.
			forged := specialized.(*Case)
			forged.Arms[0].SplitPayload = true
			if err := Verify(forged, record); err == nil {
				t.Fatal("accepted a whole binder annotated as a record split")
			}
		})
	}
}

func TestVerifierRejectsSplittingAnOpaquePropositionalPayload(t *testing.T) {
	k := &Kernel{Remaining: 10000}
	flag := Parameter{ID: FreshIdentity(), Name: "Flag", Type: Primitive("bool")}
	hidden := &RecordType{Kind: Universe(0), Fields: []Parameter{flag}}
	definition := &DataDefinition{
		ID: FreshIdentity(), Name: "Wrapper", Kind: Universe(1), Complete: true,
		Constructors: []Constructor{{Name: "Mk", Payload: hidden}},
	}
	wrapper := &DataType{Definition: definition}
	tested := Parameter{ID: FreshIdentity(), Type: wrapper}
	match := k.NewCase(tested, Primitive("bool"), []CaseArm{{Params: []Parameter{flag}, Body: flag, SplitPayload: true}})
	if err := VerifyIn(match, Primitive("bool"), []Parameter{tested}); err == nil || err.Error() != "constructor payload does not expose record fields" {
		t.Fatalf("expected rejection of an opaque payload split, got %v", err)
	}
}
