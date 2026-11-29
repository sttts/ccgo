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
		{Body: Literal{Type: "bool", Text: "true"}},
		{Params: []Parameter{predecessor}, Body: Literal{Type: "bool", Text: "false"}},
	})
	if got := kernel.Reduce(value); got != (Literal{Type: "bool", Text: "false"}) || kernel.Exhausted {
		t.Fatalf("Case traversed recursive fields: %T, budget=%d", got, kernel.Remaining)
	}
}
