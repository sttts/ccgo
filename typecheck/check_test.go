package typecheck

import (
	"fmt"
	"strings"
	"testing"
)

func checked(t *testing.T, source string) *Result {
	t.Helper()
	result := Check("test.ccgo", []byte(source))
	if result.Status != Checked || len(result.Diagnostics) != 0 || len(result.Goals) != 0 {
		t.Fatalf("expected a checked program, got %s: %+v, goals = %+v", result.Status, result.Diagnostics, result.Goals)
	}
	return result
}

func binding(t *testing.T, result *Result, name string) Binding {
	t.Helper()
	for _, binding := range result.Bindings {
		if binding.Name == name {
			return binding
		}
	}
	t.Fatalf("missing binding %q: %+v", name, result.Bindings)
	return Binding{}
}

func hasCode(result *Result, code string) bool {
	for _, diagnostic := range result.Diagnostics {
		if diagnostic.Code == code {
			return true
		}
	}
	return false
}

func TestUniverses(t *testing.T) {
	result := checked(t, `var i Type = int
var b Type(0) = bool
var p Type(0) = Prop
var t Type(1) = Type
var higher Type(2) = Type(1)
var s0 Type(0) = Sort(0)
var s1 Type(1) = Sort(1)
type F func(int) int
type I func(T Type, value T) T
type Q func(P Prop, p P) P
`)
	for name, typ := range map[string]string{"i": "Type(0)", "t": "Type(1)", "higher": "Type(2)", "F": "Type(0)", "I": "Type(1)", "Q": "Prop"} {
		if got := binding(t, result, name).Type; got != typ {
			t.Errorf("%s: got %s, want %s", name, got, typ)
		}
	}
	for _, source := range []string{"var x Type = Type", "var x Prop = Prop", "var x Type(1) = Type(1)", "Type(-1)", "Sort(-1)", "Type(true)"} {
		t.Run(source, func(t *testing.T) {
			if result := Check("test.ccgo", []byte(source)); result.Status != Invalid {
				t.Fatalf("accepted an invalid universe judgment: %+v", result)
			}
		})
	}
}

func TestDependentFunctions(t *testing.T) {
	result := checked(t, `type Identity func(T Type, value T) T
var identity Identity = func(A Type, x A) A { return x }
var i int = identity(int, 42)
var s string = identity(string, "hello")
var inferred int = identity(42)
type Endomorphism(T Type) func(T) T
var increment Endomorphism(int) = func(n int) int { return n + 1 }
var result int = increment(i)
type Apply(F func(Type) Type, T Type) F(T)
var higher Apply(Endomorphism, int) = increment
`)
	if binding(t, result, "inferred").Type != "int" {
		t.Fatal("omitted type arguments did not specialize the result")
	}
}

func TestExplicitFunctionsReturningFunctions(t *testing.T) {
	checked(t, `func MakeAdder(x int) func(int) int {
    return func(y int) int { return x + y }
}
var total int = MakeAdder(1)(2)
func Add(x int, y int) int { return x + y }
var total2 int = Add(1, 2)
`)
	for _, source := range []string{
		"func Add(x int, y int) int { return x + y }; Add(1)",
		"func Add(x int, y int) int { return x + y }; Add(1)(2)",
		"func Add(x int, y int) int { return x + y }; Add(1, 2, 3)",
		"var f func(int, int) int = func(x int) func(int) int { return func(y int) int { return x + y } }",
	} {
		if result := Check("test.ccgo", []byte(source)); result.Status != Invalid {
			t.Fatalf("accepted implicit currying: %s", source)
		}
	}
}

func TestTypeLevelComputation(t *testing.T) {
	checked(t, `func Select(b bool, A Type, B Type) Type {
    switch b {
    case true: return A
    case false: return B
    }
}

var x Select(true, int, string) = 42
var y Select(false, int, string) = "hello"
func Choose(T Type) Type {
    var Alias Type = T
    return Alias
}
var z Choose(int) = 42
var identityType Type(1) = func(T Type, value T) T
`)
	result := Check("test.ccgo", []byte(`func Select(b bool, A Type, B Type) Type {
 switch b { case true: return A; case false: return B }
}
var wrong Select(true, int, string) = "wrong"
var good = 1
`))
	if !hasCode(result, "type-mismatch") || binding(t, result, "good").Status != Checked {
		t.Fatalf("conversion failed to detect the mismatch and continue: %+v", result.Diagnostics)
	}
}

func TestProofsAndImpredicativity(t *testing.T) {
	checked(t, `type TrueChurch func(P Prop, p P) P
var truth TrueChurch = func(Q Prop, proof Q) Q { return proof }
type FalseChurch func(P Prop) P
type Implies(P Prop, Q Prop) func(P) Q
func ApplyProof(P Prop, Q Prop, f Implies(P, Q), proof P) Q {
    return f(proof)
}
type ForAll(T Type, P func(T) Prop) func(x T) P(x)
`)
	result := Check("test.ccgo", []byte("type FalseChurch func(P Prop) P\nfunc fake() FalseChurch { return fake() }\nvar later = 1"))
	if !hasCode(result, "non-structural-recursion") || binding(t, result, "fake").Status == Checked || binding(t, result, "later").Status != Checked {
		t.Fatalf("a diverging proof became checked: %+v", result)
	}
}

func TestHolesAndContext(t *testing.T) {
	source := "var global int = 1\nfunc Identity(T Type, value T) T { return ? }\nvar later int = 2\n"
	result := Check("holes.ccgo", []byte(source))
	if result.Status != Incomplete || len(result.Goals) != 1 || len(result.Diagnostics) != 0 {
		t.Fatalf("unexpected hole result: %s, %+v, %+v", result.Status, result.Diagnostics, result.Goals)
	}
	goal := result.Goals[0]
	if goal.Expected != "T" || source[goal.Span.Start.Offset:goal.Span.End.Offset] != "?" {
		t.Fatalf("lost hole expectation or location: %+v", goal)
	}
	if len(goal.Context) != 3 || goal.Context[0].Name != "global" || goal.Context[1].Name != "T" || goal.Context[2].Name != "value" || goal.Context[2].Type != "T" {
		t.Fatalf("incorrect local context: %+v", goal.Context)
	}
	if binding(t, result, "later").Status != Checked {
		t.Fatal("an open proof prevented independent later checking")
	}
	if info := result.At(goal.Span.Start.Offset); info == nil || info.Type != "T" || info.Status != Incomplete {
		t.Fatalf("incorrect cursor info: %+v", info)
	}
	if result.At(len(source)+10) != nil || result.ContextAt(-1) != nil {
		t.Fatal("an out-of-range cursor must not select an expression")
	}
}

func TestHoleInference(t *testing.T) {
	for _, source := range []string{"var x int = ? + 1", "var x = ? + 1", "var x bool = !?"} {
		result := Check("test.ccgo", []byte(source))
		if result.Status != Incomplete || len(result.Goals) != 1 || len(result.Diagnostics) != 0 {
			t.Fatalf("unexpected inference for %q: %s, %+v", source, result.Status, result.Diagnostics)
		}
		want := "int"
		if strings.Contains(source, "bool") {
			want = "bool"
		}
		if result.Goals[0].Expected != want {
			t.Fatalf("got expected %s, want %s", result.Goals[0].Expected, want)
		}
	}
	result := Check("test.ccgo", []byte("func F(T Type, x T) T { return x }; var x int = F(int, ?); var y = ?"))
	if len(result.Goals) != 2 || result.Goals[0].Expected != "int" || result.Status != Incomplete {
		t.Fatalf("lost independent goals: %+v", result)
	}
	if result := Check("test.ccgo", []byte("var x _ = 1")); !hasCode(result, "blank-value") {
		t.Fatal("_ was still accepted as a hole")
	}
}

func TestErrorsDoNotStopChecking(t *testing.T) {
	source := `var before int = 1
var syntax = @
var bad int = "wrong"
func Broken(x int) string { return false }
var use string = Broken(1)
var unknown = missing
var after bool = true
`
	result := Check("test.ccgo", []byte(source))
	for _, code := range []string{"syntax", "type-mismatch", "unknown-name", "blocked-dependency"} {
		if !hasCode(result, code) {
			t.Errorf("missing %s: %+v", code, result.Diagnostics)
		}
	}
	for _, name := range []string{"before", "after"} {
		if binding(t, result, name).Status != Checked {
			t.Errorf("lost independent definition %s", name)
		}
	}
	if got := binding(t, result, "Broken"); got.Type != "func(x int) string" || got.Status != Invalid || got.TypeStatus != Checked {
		t.Fatalf("lost a valid signature after a body error: %+v", got)
	}
	if binding(t, result, "use").Status != Blocked {
		t.Fatal("a use of an invalid body was treated as checked")
	}
	for i, diagnostic := range result.Diagnostics {
		if diagnostic.Span.Start.Offset < 0 || diagnostic.Span.End.Offset > len(source) || diagnostic.Span.Start.Offset > diagnostic.Span.End.Offset {
			t.Fatalf("invalid underline range: %+v", diagnostic)
		}
		if i > 0 && result.Diagnostics[i-1].Span.Start.Offset > diagnostic.Span.Start.Offset {
			t.Fatal("diagnostics are not in source order")
		}
	}
}

func TestContextDoesNotIncludeLaterDefinitions(t *testing.T) {
	source := "var before = 1\nfunc F(x int) int { return x }\nvar after = 2\n"
	result := checked(t, source)
	offset := strings.Index(source, "return x") + len("return ")
	context := result.ContextAt(offset)
	if len(context) != 2 || context[0].Name != "before" || context[1].Name != "x" {
		t.Fatalf("context contains future or unavailable definitions: %+v", context)
	}
	localSource := "func F(x int) int {\nvar before = 1\n  \nvar after = 2\nreturn x\n}"
	local := checked(t, localSource)
	gap := strings.Index(localSource, "  \n")
	localContext := local.ContextAt(gap)
	if len(localContext) != 2 || localContext[0].Name != "x" || localContext[1].Name != "before" {
		t.Fatalf("whitespace context contains future local bindings: %+v", localContext)
	}
}

func TestConversionLimitContinuesWithLaterDefinitions(t *testing.T) {
	var source strings.Builder
	source.WriteString("func Twice(f func(int) int) func(int) int { return func(x int) int { return f(f(x)) } }\n")
	source.WriteString("var f0 = func(x int) int { return x + 1 }\n")
	for i := 1; i <= 18; i++ {
		fmt.Fprintf(&source, "var f%d = Twice(f%d)\n", i, i-1)
	}
	source.WriteString("var level = Type(f18(0))\nvar after = 42\n")
	result := Check("expensive.ccgo", []byte(source.String()))
	if !hasCode(result, "resource-limit") || binding(t, result, "after").Status != Checked {
		t.Fatalf("conversion exhaustion stopped independent checking: %+v", result.Diagnostics)
	}
	if binding(t, result, "level").Status != Invalid {
		t.Fatal("conversion exhaustion produced a checked definition")
	}
}

func TestNoCascadingTypeErrors(t *testing.T) {
	for _, source := range []string{
		"var bad missing = 1; var dependent bad = 2; var good = 3",
		"func Bad() Type { return false }; var dependent Bad() = 2; var good = 3",
		"var x 42 = true; var good = 3",
	} {
		result := Check("test.ccgo", []byte(source))
		errors := 0
		for _, diagnostic := range result.Diagnostics {
			if diagnostic.Severity == "error" {
				errors++
			}
		}
		if errors != 1 || binding(t, result, "good").Status != Checked {
			t.Fatalf("cascaded errors for %q: %+v", source, result.Diagnostics)
		}
	}
}

func TestScopeAndCaptureAvoidance(t *testing.T) {
	checked(t, `var outer int = 1
func Good(T Type, x T) T { return x }
func Make(T Type, x T) func(U Type) T {
    return func(U Type) T { return x }
}
var result int = Make(int, 42)(string)
func Use(int Type, x int) int { return x }
var same bool = Use(bool, true)
`)
	result := Check("test.ccgo", []byte(`func Wrong(T Type, x T) func(T Type) T {
    return func(T Type) T { return x }
}
var later = 1
`))
	if result.Status != Invalid || !hasCode(result, "type-mismatch") {
		t.Fatalf("name-based comparison captured a different T: %+v", result.Diagnostics)
	}
}

func TestIndependentArgumentErrors(t *testing.T) {
	result := Check("test.ccgo", []byte(`func Add(x int, y int) int { return x + y }
var bad = Add(true, "wrong")
var good = 1
`))
	count := 0
	for _, diagnostic := range result.Diagnostics {
		if diagnostic.Code == "type-mismatch" {
			count++
		}
	}
	if count != 2 || binding(t, result, "good").Status != Checked {
		t.Fatalf("did not check both independent arguments: %+v", result.Diagnostics)
	}
}

func TestIncompleteDefinitionsDoNotReduce(t *testing.T) {
	result := Check("test.ccgo", []byte(`func Choose(T Type) Type { return ? }
var dependent Choose(int) = 42
func Open() int { return ? }
var use int = Open()
var good = 1
`))
	if result.Status != Incomplete || binding(t, result, "dependent").Status == Checked || binding(t, result, "use").Status == Checked || binding(t, result, "good").Status != Checked {
		t.Fatalf("an unfinished definition was trusted: %+v, %+v", result.Diagnostics, result.Bindings)
	}
}

func TestUnsupportedFeaturesAreDiagnostics(t *testing.T) {
	for _, source := range []string{
		"type Bad sum { Node func(Bad) int }", "type Vec(T Type; n int) sum { Nil int }",
		"import \"example.com/lib\"", "var x = 1 / 0", "func Missing() int", "var x = 1.5",
	} {
		result := Check("test.ccgo", []byte(source+"\nvar after = 42\n"))
		if result.Status != Invalid || len(result.Diagnostics) == 0 || binding(t, result, "after").Status != Checked {
			t.Fatalf("unsupported syntax was silently accepted or stopped checking: %s: %+v", source, result.Diagnostics)
		}
	}
}

func TestInvalidDefinitions(t *testing.T) {
	for i, source := range []string{
		"var x int = true", "var x Type = 42", "var x = 1; var x = 2", "func F(x int, x int) int { return x }",
		"func F() int {}", "func F() int { switch true { case true: return 1 } }",
		"func F() int { switch true { case true: return 1; case true: return 2; case false: return 3 } }",
		"func F(T Type) int { return 1 }; F()",
		"func Identity(T Type, x T) T { return x }; Identity(Type)",
	} {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			result := Check("test.ccgo", []byte(source))
			if result.Status != Invalid {
				t.Fatalf("accepted invalid source: %s: %+v", source, result)
			}
		})
	}
}

func FuzzCheck(f *testing.F) {
	for _, seed := range []string{
		"func F(b bool) int {var x=0;if b {x=?};return x}",
		"func F(b bool) Type {return if b {int} else {string}}",
		"type N sum {Z struct{};S N};func F(n rec N) N {return switch n {case N{Z:_}:n;case N{S:k}:F(k)}}",
		"type N sum {Z struct{};S N};func F(n N) int {var x=0;for {switch n {case N{Z:_}:return x;case N{S:k}:n=k;x++}}}",

		"", "?", "var x int = ?", "var x = @\nvar good = 1", "func F(T Type, x T) T { return x }; F(42)",
		"Type(0)", "func F() int { switch true { case true: return ?; default: return 1 } }",
		"type Endo(T Type) func(T) T; var f Endo(int) = func(x int) int { return x }; f(42)",
		"func F(x int) func(int) int { return func(y int) int { return x + y } }; F(1)(2)",
		"func Swap(A, B Type, a A, b B) (B, A) { return b, a }; var b, a = Swap(1, true)",
		"func F() (int, string) { return ?, ? }; var number, text = F()",
		"type U struct{}; type N sum { Z U; S N }; var n N = N{Z: U{}}; func F(x N) N { switch x { case N{Z: _}: return x; case N{S: k}: return F(k) } }; F(n)",
		"type V(T Type; n int) sum { C struct { X T } -> V(T, 0) }; var v V(int, 0) = V(int, 0){C: {X: 1}}",
		"func Id(T Type(u), x T) T { return x }; Id(42)",
		"type R struct { T Type; Value T }; var r R = R{T: int, Value: 42}; r.Value",
	} {
		f.Add([]byte(seed))
	}
	f.Fuzz(func(t *testing.T, src []byte) {
		result := Check("fuzz.ccgo", src)
		if result.Status == Checked && (len(result.Goals) != 0 || len(result.Diagnostics) != 0) {
			t.Fatal("checked input contains unresolved goals or diagnostics")
		}
		if result.Status == Incomplete && len(result.Goals) == 0 {
			t.Fatal("incomplete input has no open goal")
		}
		for _, diagnostic := range result.Diagnostics {
			if diagnostic.Span.Start.Offset < 0 || diagnostic.Span.Start.Offset > diagnostic.Span.End.Offset || diagnostic.Span.End.Offset > len(src) {
				t.Fatalf("invalid diagnostic range: %+v", diagnostic)
			}
		}
	})
}

func FuzzUniverseHierarchy(f *testing.F) {
	for _, level := range []uint16{0, 1, 2, 255, 65535} {
		f.Add(level)
	}
	f.Fuzz(func(t *testing.T, level uint16) {
		invalid := Check("universe.ccgo", []byte(fmt.Sprintf("var x Type(%d) = Type(%d)", level, level)))
		if invalid.Status != Invalid || !hasCode(invalid, "type-mismatch") {
			t.Fatal("a universe inhabited itself")
		}
		checked(t, fmt.Sprintf("var x Type(%d) = Type(%d)", uint64(level)+1, level))
	})
}
