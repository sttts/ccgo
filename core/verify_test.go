package core

import (
	"go/token"
	"testing"
)

func TestIndependentVerification(t *testing.T) {
	k := &Kernel{Remaining: 100000}
	x := Parameter{ID: FreshIdentity(), Name: "x", Type: Primitive("int")}
	signature := k.FunctionType([]Parameter{x}, Primitive("int"))
	identity := &FunctionValue{Type: signature, Body: x}
	if err := Verify(identity, signature); err != nil {
		t.Fatal(err)
	}
	tests := map[string]Term{
		"forged variable type":  &FunctionValue{Type: signature, Body: Variable{ID: x.ID, Type: Primitive("bool")}},
		"unbound variable":      &FunctionValue{Type: signature, Body: Variable{ID: FreshIdentity(), Type: Primitive("int")}},
		"wrong body":            &FunctionValue{Type: signature, Body: Literal{Type: "bool", Text: "true"}},
		"forged operation type": &Operation{Op: token.EQL, Args: []Term{Literal{Type: "int", Text: "1"}, Literal{Type: "int", Text: "2"}}, Type: Primitive("int")},
		"partial primitive":     &Operation{Op: token.QUO, Args: []Term{Literal{Type: "int", Text: "1"}, Literal{Type: "int", Text: "0"}}, Type: Primitive("int")},
		"hole":                  &Hole{ID: FreshIdentity(), Type: Primitive("int")},
		"missing case":          k.NewCase(Literal{Type: "bool", Text: "true"}, Primitive("int"), []CaseArm{{Body: Literal{Type: "int", Text: "1"}}}),
	}
	for name, value := range tests {
		t.Run(name, func(t *testing.T) {
			if Verify(value, k.TypeOf(value)) == nil {
				t.Fatal("forged term passed independent verification")
			}
		})
	}
	cyclic := &Operation{Op: token.ADD, Type: Primitive("int")}
	cyclic.Args = []Term{cyclic}
	if Verify(cyclic, Primitive("int")) == nil {
		t.Fatal("cyclic term accepted")
	}
}

func TestVerifierRechecksStructuralRecursion(t *testing.T) {
	d := &DataDefinition{ID: FreshIdentity(), Name: "Nat", Kind: Universe(1), Complete: true}
	nat := &DataType{Definition: d}
	unit := &RecordType{Kind: Universe(1)}
	d.Constructors = []Constructor{{Name: "Zero", Payload: unit}, {Name: "Succ", Payload: nat}}
	k := &Kernel{Remaining: 100000}
	n := Parameter{ID: FreshIdentity(), Name: "n", Type: nat}
	signature := k.FunctionType([]Parameter{n}, nat)
	self := Variable{ID: FreshIdentity(), Name: "loop", Type: signature}
	predecessor := Parameter{ID: FreshIdentity(), Name: "k", Type: nat}
	zero := &ConstructorValue{Type: nat, Payload: &RecordValue{Type: unit}}
	body := k.NewCase(n, nat, []CaseArm{
		{Body: zero, SplitPayload: true},
		{Params: []Parameter{predecessor}, Body: &Application{Function: self, Args: []Term{predecessor}}},
	})
	value := &FunctionValue{Type: signature, Body: body, Self: self.ID}
	if err := Verify(value, signature); err != nil {
		t.Fatal(err)
	}
	body.Arms[1].Body = &Application{Function: self, Args: []Term{n}}
	if Verify(value, signature) == nil {
		t.Fatal("unchanged recursive argument accepted")
	}
	body.Arms[1].Body = &Application{Function: self, Args: []Term{&ConstructorValue{Type: nat, Constructor: 1, Payload: n}}}
	if Verify(value, signature) == nil {
		t.Fatal("growing recursive argument accepted")
	}
	d.Constructors[1].Payload = k.FunctionType([]Parameter{{ID: FreshIdentity(), Type: nat}}, Primitive("int"))
	if Verify(zero, nat) == nil {
		t.Fatal("forged negative definition accepted")
	}
}

func TestVerifierRejectsNegativeMutualDefinitions(t *testing.T) {
	k := &Kernel{Remaining: 100000}
	a := &DataDefinition{ID: FreshIdentity(), Name: "A", Kind: Universe(1), Complete: true}
	b := &DataDefinition{ID: FreshIdentity(), Name: "B", Kind: Universe(1), Complete: true}
	at, bt := &DataType{Definition: a}, &DataType{Definition: b}
	a.Constructors = []Constructor{{Name: "C", Payload: bt}}
	b.Constructors = []Constructor{{Name: "D", Payload: k.FunctionType([]Parameter{{ID: FreshIdentity(), Type: at}}, Primitive("int"))}}
	if Verify(at, Universe(1)) == nil {
		t.Fatal("negative mutual cycle bypassed independent positivity checking")
	}
}

func TestVerifierRejectsRecursionThroughUnrelatedFunctionField(t *testing.T) {
	k := &Kernel{Remaining: 100000}
	d := &DataDefinition{ID: FreshIdentity(), Name: "D", Kind: Universe(0), Complete: true}
	data := &DataType{Definition: d}
	p := Parameter{ID: FreshIdentity(), Name: "P", Type: Universe(0)}
	idType := k.FunctionType([]Parameter{p, {ID: FreshIdentity(), Type: p}}, p)
	children := &ArrayType{Length: Literal{Type: "int", Text: "0"}, Element: data, Kind: Universe(1)}
	boxType := &RecordType{Kind: Universe(1), Fields: []Parameter{
		{ID: FreshIdentity(), Name: "Children", Type: children},
		{ID: FreshIdentity(), Name: "Id", Type: idType},
	}}
	payload := &RecordType{Kind: Universe(1), Fields: []Parameter{{ID: FreshIdentity(), Name: "Box", Type: boxType}}}
	d.Constructors = []Constructor{{Name: "Wrap", Payload: payload}}
	root := Parameter{ID: FreshIdentity(), Name: "root", Type: data}
	box := Parameter{ID: FreshIdentity(), Name: "box", Type: boxType}
	result := k.FunctionType([]Parameter{p}, p)
	signature := k.FunctionType([]Parameter{root}, result)
	self := Parameter{ID: FreshIdentity(), Name: "loop", Type: signature}
	argument := &Application{Function: &FieldProjection{Value: box, Index: 1, Type: idType}, Args: []Term{data, root}}
	call := &Application{Function: self, Args: []Term{argument}}
	body := k.NewCase(root, result, []CaseArm{{Params: []Parameter{box}, Body: call, SplitPayload: true}})
	value := &FunctionValue{Type: signature, Body: body, Self: self.ID}
	if CheckRecursion(value) == nil {
		t.Error("calling a function field cannot establish structural descent")
	}
	if err := Verify(value, signature); err == nil || err.Error() != "recursive argument does not decrease" {
		t.Fatalf("expected the kernel to reject the recursive argument, got %v", err)
	}
}
