package core

import "testing"

func TestContextualGoalsAreErasedBeforeVerification(t *testing.T) {
	k := &Kernel{Remaining: 100000}
	x := Variable{ID: FreshIdentity(), Name: "x", Type: Primitive("int")}
	goal := &GoalDeclaration{ID: FreshIdentity(), Context: []Parameter{x}, Type: Primitive("int")}
	ref := &GoalReference{Goal: goal}
	fn := &FunctionValue{Type: k.FunctionType([]Parameter{x}, Primitive("int")), Body: ref}
	instantiated := k.Reduce(&Application{Function: fn, Args: []Term{Literal{Type: "int", Text: "42"}}})
	if Verify(instantiated, Primitive("int")) == nil {
		t.Fatal("kernel accepted an open goal")
	}
	goal.Value = x
	if Verify(instantiated, Primitive("int")) == nil {
		t.Fatal("kernel accepted an elaboration goal without materialization")
	}
	closed := k.Substitute(instantiated, nil)
	if err := Verify(closed, Primitive("int")); err != nil {
		t.Fatal(err)
	}
	if Display(k.Reduce(closed)) != "42" {
		t.Fatal("goal substitution captured the declaration context")
	}
}
