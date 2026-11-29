package typecheck

import "testing"

func TestFunctionalIfInValuesTypesAndArguments(t *testing.T) {
	checked(t, `func Select(b bool, A Type, B Type) Type { return if b { A } else { B } }
func Id(b bool, x Select(b, int, string)) Select(b, int, string) {
 return if b { x } else { x }
}
func Identity(T Type, x T) T { return x }
var inferred = if true { 40 + 2 } else { 0 }
var nested int = Identity(if true { int } else { string }, if false { 0 } else { inferred })
var text string = Id(false, "hello")
`)
}

func TestFunctionalSwitchDependentIndicesAndDefault(t *testing.T) {
	checked(t, naturalNumbers+vectors+`func Pred(n Nat) Nat {
 return switch n { case Nat{Zero: _}: zero; case Nat{Succ: k}: k }
}
func Head(T Type, n Nat, v Vec(T, Nat{Succ: n})) T {
 return switch v { case Vec(T, Nat{Succ: n}){Cons: {Head: x}}: x }
}
func IsZero(n Nat) bool { return switch n { case Nat{Zero: _}: true; default: false } }
var result int = if IsZero(Pred(one)) { 42 } else { 0 }
var reduced [result - 42]int = [0]int{}
`)
}

func TestFunctionalCasesPreserveGoalsAndIndependentErrors(t *testing.T) {
	result := Check("cases.ccgo", []byte(`func Keep(T Type, b bool, x T) T { return if b { ? } else { x } }
var wrong = if true { 1 } else { "bad" }
var later int = 42
`))
	if result.Status != Invalid || len(result.Goals) != 1 || result.Goals[0].Expected != "T" || !hasCode(result, "type-mismatch") || binding(t, result, "later").Status != Checked {
		t.Fatalf("functional cases lost a goal, mismatch or later declaration: %+v", result.Diagnostics)
	}
	for _, source := range []string{
		naturalNumbers + `func Missing(n Nat) bool { return switch n { case Nat{Zero: _}: true } }`,
		`func Bad(b bool) int { return if b { true } else { 1 } }`,
	} {
		if result := Check("bad.ccgo", []byte(source)); result.Status != Invalid {
			t.Fatalf("bad case expression accepted: %+v", result.Diagnostics)
		}
	}
}
