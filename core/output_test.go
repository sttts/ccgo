package core

import (
	"go/token"
	"strings"
	"testing"
)

func TestTermValuePreservesBodyAndStillVerifies(t *testing.T) {
	integer := Primitive("int")
	x := Parameter{ID: FreshIdentity(), Name: "x", Type: integer}
	k := &Kernel{Remaining: 10000}
	typ := k.FunctionType([]Parameter{x}, integer)
	body := &Operation{Op: token.ADD, Args: []Term{Literal{Type: integer, Text: "1"}, Literal{Type: integer, Text: "2"}}, Type: integer}
	f := &FunctionValue{Type: typ, Body: body}
	shown, err := TermValue(f, typ, nil, 100000)
	if err != nil || !strings.Contains(shown, "return (1 + 2)") {
		t.Fatalf("function body was normalized by term: %s, %v", shown, err)
	}
	normal, err := Evaluate(f, typ, nil, 100000)
	if err != nil || !strings.Contains(normal, "return 3") {
		t.Fatalf("eval did not normalize under the binder: %s, %v", normal, err)
	}
	invalid := &FunctionValue{Type: typ, Body: Literal{Type: Primitive("bool"), Text: "true"}}
	if _, err := TermValue(invalid, typ, nil, 100000); err == nil {
		t.Fatal("term bypassed the independent kernel verifier")
	}
}
