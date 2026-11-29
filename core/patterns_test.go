package core

import (
	"go/token"
	"testing"
)

func TestVerifierChecksImpossibleCasesAtDependentSorts(t *testing.T) {
	for _, test := range []struct {
		name     string
		kind     func(Term) Term
		possible bool
	}{
		{name: "proof", kind: func(Term) Term { return Universe(0) }, possible: true},
		{name: "open sort", kind: func(level Term) Term { return &symbolicSort{Level: level} }, possible: true},
		{name: "data", kind: func(level Term) Term { return &symbolicSort{Level: &LevelPlus{Base: level, Offset: 1}} }},
	} {
		t.Run(test.name, func(t *testing.T) {
			k := &Kernel{Remaining: 100000}
			boolean, levelType := Primitive("bool"), Primitive("Level")
			unit := &RecordType{Kind: Universe(1)}
			bitLevel := Parameter{ID: FreshIdentity(), Type: levelType}
			flag := Parameter{ID: FreshIdentity(), Type: boolean}
			bit := &DataDefinition{
				ID: FreshIdentity(), Name: "Bit", Kind: test.kind(bitLevel), Complete: true,
				Params: []Parameter{bitLevel, flag}, PositiveParams: []bool{true, true},
				Constructors: []Constructor{{Name: "L", Payload: unit}, {Name: "R", Payload: unit}},
			}
			bitType := func(level, flag Term) *DataType {
				return &DataType{Definition: bit, Args: []Term{level, flag}}
			}
			bitValue := func(level, flag Term, tag int) *ConstructorValue {
				return &ConstructorValue{Type: bitType(level, flag), Constructor: tag, Payload: &RecordValue{Type: unit}}
			}

			markLevel := Parameter{ID: FreshIdentity(), Type: levelType}
			index := Parameter{ID: FreshIdentity(), Type: boolean}
			proof := Parameter{ID: FreshIdentity(), Type: bitType(markLevel, index)}
			n := Parameter{ID: FreshIdentity(), Name: "N", Type: boolean}
			negated := &Operation{Op: token.NOT, Args: []Term{n}, Type: boolean}
			payload := &RecordType{Fields: []Parameter{n}, Kind: Universe(1)}
			mark := &DataDefinition{
				ID: FreshIdentity(), Name: "Mark", Kind: Universe(0), Complete: true,
				Params: []Parameter{markLevel}, PositiveParams: []bool{true}, Indices: []Parameter{index, proof},
				Constructors: []Constructor{{Name: "Found", Payload: payload, Indices: []Term{negated, bitValue(markLevel, negated, 0)}}},
			}
			truth := Literal{Type: boolean, Text: "true"}
			target := func(level Term) *DataType {
				return &DataType{Definition: mark, Args: []Term{level, truth, bitValue(level, truth, 1)}}
			}
			level := Parameter{ID: FreshIdentity(), Name: "u", Type: levelType}
			tested := Parameter{ID: FreshIdentity(), Name: "w", Type: target(level)}
			conclusion := &RecordType{Kind: Universe(0)}
			match := k.NewCase(tested, conclusion, []CaseArm{{}})
			context := []Parameter{level, tested}
			err := VerifyIn(match, conclusion, context)
			if !test.possible {
				if err != nil {
					t.Fatalf("disjoint data constructors must permit an empty case: %v", err)
				}
				return
			}
			if err == nil || err.Error() != "missing constructor branch" {
				t.Fatalf("expected a missing constructor branch, got %v", err)
			}

			// The closed witness specializes the open sort to Prop.
			witnessType := target(LevelConstant(0))
			witness := &ConstructorValue{Type: witnessType, Payload: &RecordValue{
				Type: payload, Fields: []Term{Literal{Type: boolean, Text: "false"}},
			}}
			if err := Verify(witness, witnessType); err != nil {
				t.Fatalf("the target has a valid witness: %v", err)
			}
			constructorType, _ := k.ConstructorType(target(level), 0)
			params, _ := k.PayloadParameters(constructorType)
			match.Arms[0] = CaseArm{Params: params, Body: &RecordValue{Type: conclusion}, SplitPayload: true}
			if err := VerifyIn(match, conclusion, context); err != nil {
				t.Fatalf("complete case rejected: %v", err)
			}
		})
	}
}
