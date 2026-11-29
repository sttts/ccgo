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

func TestIndexedBranchesRespectProofIrrelevance(t *testing.T) {
	const prelude = `type False func(P Prop) P
type Unit struct{}
`
	for _, test := range []struct {
		name, definitions, input, witness string
	}{
		{
			name: "dependent proof index",
			definitions: `type Bit(b bool) = Prop sum { L Unit; R Unit }
type Mark(; b bool, p Bit(b)) = Prop sum {
    Found struct { N bool } -> Mark(!N, Bit(!N){L: Unit{}})
}
type Target Mark(true, Bit(true){R: Unit{}})
`,
			input:   "w Target",
			witness: `var witness Target = Target{Found: {N: false}}`,
		},
		{
			name: "dependent proof field",
			definitions: `type Bit(b bool) = Prop sum { L Unit; R Unit }
type Packed struct { Tag bool; Proof Bit(Tag) }
type Mark(; p Packed) = Prop sum {
    Found struct { N bool } -> Mark(Packed{Tag: !N, Proof: Bit(!N){L: Unit{}}})
}
type Target Mark(Packed{Tag: true, Proof: Bit(true){R: Unit{}}})
`,
			input:   "w Target",
			witness: `var witness Target = Target{Found: {N: false}}`,
		},
		{
			name: "open sort",
			definitions: `type Bit(b bool) = Sort(u) sum { L Unit; R Unit }
type Mark(T Sort(u); b bool, p Bit(u, b)) = Prop sum {
    Found struct { N bool } -> Mark(u, T, !N, Bit(u, !N){L: Unit{}})
}
type Target(T Sort(u)) Mark(u, T, true, Bit(u, true){R: Unit{}})
`,
			input:   "T Sort(u), w Target(u, T)",
			witness: `var witness Target(0, Bit(0, true)) = Target(0, Bit(0, true)){Found: {N: false}}`,
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			source := prelude + test.definitions + test.witness + "\n"
			checked(t, source)
			result := Check("proof-index.ccgo", []byte(source+"func Absurd("+test.input+") False { switch w {} }"))
			if result.Status != Invalid || !hasCode(result, "non-exhaustive") {
				t.Fatalf("omitted a constructor of an inhabited type: %+v", result.Diagnostics)
			}
		})
	}

	checked(t, prelude+`type Bit(b bool) = Type(u) sum { L Unit; R Unit }
type Mark(T Type(u); b bool, p Bit(u, b)) = Prop sum {
    Found struct { N bool } -> Mark(u, T, !N, Bit(u, !N){L: Unit{}})
}
func NoConfusion(T Type(u), w Mark(u, T, true, Bit(u, true){R: Unit{}})) False { switch w {} }
`)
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
