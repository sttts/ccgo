package typecheck

import (
	"strings"
	"testing"
)

const swapSource = `func Swap(A, B Type, a A, b B) (B, A) { return b, a }
`

func TestMultipleResults(t *testing.T) {
	result := checked(t, swapSource+`
var text, number = Swap(int, string, 42, "hello")
var inferredText, inferredNumber = Swap(42, "hello")
func Forward(A, B Type, a A, b B) (B, A) { return Swap(A, B, a, b) }
var forwardedText, forwardedNumber = Forward(42, "hello")
func Local() string {
    var text, number = Swap(42, "hello")
    return text
}
type Swapper func(A, B Type, a A, b B) (B, A)
var swap Swapper = func(A, B Type, a A, b B) (B, A) { return b, a }
var anonymousText, anonymousNumber = swap(42, "hello")
var first, second int = 1, 2
var _, kept = Swap(42, "hello")
`)
	for _, name := range []string{"text", "inferredText", "forwardedText", "anonymousText"} {
		if binding(t, result, name).Type != "string" {
			t.Fatalf("%s lost the first result type", name)
		}
	}
	for _, name := range []string{"number", "inferredNumber", "forwardedNumber", "anonymousNumber", "first", "second", "kept"} {
		if binding(t, result, name).Type != "int" {
			t.Fatalf("%s lost its integer type", name)
		}
	}
	if binding(t, result, "Swap").Type != "func(A Type(0), B Type(0), a A, b B) (B, A)" {
		t.Fatalf("unexpected displayed signature: %s", binding(t, result, "Swap").Type)
	}
}

func TestMultipleResultConversionAndCallExpansion(t *testing.T) {
	checked(t, swapSource+`
func IntPair() (int, int) { return 2, 1 }
var two, one = IntPair()
var universe Type(3) = Type(two)
var swappedOne, swappedTwo = Swap(two, one)
var anotherUniverse Type(2) = Type(swappedOne)
func TypeAndValue() (Type, int) { return int, 42 }
var T, value = TypeAndValue()
var typed T = value
func Join(text string, number int) string { return text }
var message string = Join(Swap(42, "hello"))
var parenthesized string = Join((Swap(42, "hello")))
func Add(a, b int) int { return a + b }
var level Type(4) = Type(Add(IntPair()))
func Identity(T Type, x T) T { return x }
var reused int = Identity(Add(IntPair()))
func Single() (int,) { return 1 }
var single int = Single()
func Make(T Type, x T) func(A Type, a A) (T, A) {
    return func(A Type, a A) (T, A) { return x, a }
}
var capturedText, capturedNumber = Make(string, "hello")(int, 42)
var captured string = capturedText
var capturedInt int = capturedNumber
`)
}

func TestMultipleResultGoals(t *testing.T) {
	source := `func Swap(A, B Type, a A, b B) (B, A) { return ?, ? }
var after = 42
`
	result := Check("goals.ccgo", []byte(source))
	if result.Status != Incomplete || len(result.Diagnostics) != 0 || len(result.Goals) != 2 {
		t.Fatalf("lost individual result goals: %+v", result)
	}
	for i, want := range []string{"B", "A"} {
		goal := result.Goals[i]
		if goal.Expected != want || source[goal.Span.Start.Offset:goal.Span.End.Offset] != "?" || len(goal.Context) != 4 {
			t.Fatalf("incorrect result goal: %+v", goal)
		}
	}
	if binding(t, result, "after").Status != Checked {
		t.Fatal("multiple result holes stopped later checking")
	}
	whole := Check("goals.ccgo", []byte("func F() (int, string) { return ? }"))
	if whole.Status != Incomplete || len(whole.Goals) != 1 || whole.Goals[0].Expected != "(int, string)" {
		t.Fatalf("lost whole-return goal: %+v", whole)
	}
}

func TestDependentMultipleResults(t *testing.T) {
	result := checked(t, `func Select(b bool, A, B Type) Type {
    switch b { case true: return A; case false: return B }
}
func Branch(b bool, value Select(b, int, string)) (Select(b, int, string), bool) {
    switch b {
    case true: return value, true
    case false: return value, false
    }
}
var number, yes = Branch(true, 42)
var text, no = Branch(false, "hello")
var checkedNumber int = number
var checkedText string = text
func Both(P, Q Prop, p P, q Q) (P, Q) { return p, q }
type ProofPair func(P, Q Prop, p P, q Q) (P, Q)
type MixedPair func(P Prop, p P) (P, int)
`)
	if binding(t, result, "ProofPair").Type != "Prop" || binding(t, result, "MixedPair").Type != "Type(0)" {
		t.Fatalf("multiple results lost their universe distinction: %+v", result.Bindings)
	}
}

func TestInvalidMultipleResults(t *testing.T) {
	for _, source := range []string{
		"func F() (int, string) { return 1 }",
		"func F() (int, string) { return 1, 2 }",
		"func F() (int, string) { return 1, \"ok\", true }",
		"func F() int { return 1, 2 }",
		"var value = Swap(42, \"ok\")",
		"var a, b = 1",
		"var a, b = 1, 2, 3",
		"var a, b int = Swap(42, \"ok\")",
		"var a, b = Swap(42, \"ok\"), 1",
		"func F() (int, int) { return Swap(1, 2), 3 }",
		"func F(x int, y int) int { return x }; var x = F(Swap(1, 2), 3)",
		"func F(x int) int { return x }; var x = F(Swap(1, 2))",
		"var same, same = Swap(1, 2)",
	} {
		t.Run(source, func(t *testing.T) {
			result := Check("bad.ccgo", []byte(swapSource+source+"\nvar after = 42"))
			if result.Status != Invalid || len(result.Diagnostics) == 0 || binding(t, result, "after").Status != Checked {
				t.Fatalf("invalid multiple results accepted or later checking stopped: %+v", result)
			}
		})
	}
	source := "func F() (int, string) { return 1, false }"
	result := Check("bad.ccgo", []byte(source))
	if !hasCode(result, "type-mismatch") || source[result.Diagnostics[0].Span.Start.Offset:result.Diagnostics[0].Span.End.Offset] != "false" {
		t.Fatalf("mismatching result was not underlined precisely: %+v", result.Diagnostics)
	}
	blocked := Check("bad.ccgo", []byte("func F() (int, string) { return 1, false }\nvar a, b = F()"))
	if binding(t, blocked, "a").Status != Blocked || binding(t, blocked, "b").Status != Blocked || !strings.Contains(binding(t, blocked, "F").Type, "(int, string)") {
		t.Fatalf("invalid result body became available for reduction: %+v", blocked.Bindings)
	}
	duplicate := Check("bad.ccgo", []byte("var x, x = 1, 2\nvar y = x"))
	if binding(t, duplicate, "x").Status != Invalid || binding(t, duplicate, "y").Status != Blocked {
		t.Fatalf("a duplicate binding acquired a reducible definition: %+v", duplicate.Bindings)
	}
}
