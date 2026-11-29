package typecheck

import (
	"testing"
)

func TestBooleanDefaultOrder(t *testing.T) {
	checked(t, `func F(b bool) int {
 switch b { default: return 0; case true: return 1 }
}`)
	result := Check("test.ccgo", []byte("func F(b bool) int { switch b { default: return 0; default: return 1 } }"))
	if result.Status != Invalid || !hasCode(result, "duplicate-case") {
		t.Fatal("multiple default cases were accepted")
	}
}

func TestProofIrrelevanceDoesNotIdentifyPropositions(t *testing.T) {
	checked(t, `func Irrelevance(P Prop, p P, q P, F func(P) Type, value F(p)) F(q) {
    return value
}`)
	result := Check("test.ccgo", []byte("func Invalid(P Prop, Q Prop, p P) Q { return p }"))
	if result.Status != Invalid || !hasCode(result, "type-mismatch") {
		t.Fatalf("distinct propositions became equal: %+v", result.Diagnostics)
	}
}

func TestDependentBooleanElimination(t *testing.T) {
	result := checked(t, `func Select(b bool, A Type, B Type) Type {
    switch b { case true: return A; case false: return B }
}
func Identity(b bool, value Select(b, int, string)) Select(b, int, string) {
    switch b { case true: return value; case false: return value }
}
var i int = Identity(true, 42)
var s string = Identity(false, "hello")
`)
	if binding(t, result, "i").Type != "int" {
		t.Fatal("dependent boolean elimination lost the specialized result")
	}
	open := Check("test.ccgo", []byte(`func Select(b bool, A Type, B Type) Type {
 switch b { case true: return A; case false: return B }
}
func F(b bool, value Select(b, int, string)) Select(b, int, string) {
 switch b { case true: return ?; case false: return ? }
}`))
	if open.Status != Incomplete || len(open.Goals) != 2 || open.Goals[0].Expected != "int" || open.Goals[1].Expected != "string" {
		t.Fatalf("branch goals were not refined: %+v, %+v", open.Diagnostics, open.Goals)
	}
	for i, goal := range open.Goals {
		last := goal.Context[len(goal.Context)-1]
		if last.Name != "value" || last.Type != goal.Expected {
			t.Fatalf("branch %d context was not refined: %+v", i, goal.Context)
		}
	}
}

func TestPrimitiveConversion(t *testing.T) {
	prefix := `func Select(b bool, A Type, B Type) Type {
 switch b { case true: return A; case false: return B }
}
`
	for _, expression := range []string{
		"1 + 2 * 3 == 7", "-2 + 5 == 3", "0xff == 255", "0b10 + 0o10 == 10",
		`"a" + "b" == "ab"`, `"a" < "b"`, `"b" >= "a"`, "3 != 4", "3 <= 3", "4 > 3",
		"!false && true || false", "(6 & 3) == 2", "(6 | 3) == 7", "(6 ^ 3) == 5", "(6 &^ 3) == 4", "^0 == -1",
		`'\xff' == 255`, `'\u03bb' == 955`, `'?' == 63`, "+42 == 42",
	} {
		t.Run(expression, func(t *testing.T) {
			checked(t, prefix+"var result Select("+expression+", int, string) = 1")
		})
	}
	checked(t, prefix+`var result Select(1 == 2, int, string) = "false branch"`)
}
