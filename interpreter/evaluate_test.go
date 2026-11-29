package interpreter

import (
	"bytes"
	"fmt"
	"strings"
	"testing"

	"github.com/sttts/ccgo/typecheck"
)

func TestSessionComputesValuesTypesAndDependentFunctions(t *testing.T) {
	session := New()
	for _, test := range []struct{ source, value, typ string }{
		{"40 + 2", "42", "int"},
		{"var answer int = 6 * 7", "42", "int"},
		{"answer + 1", "43", "int"},
		{"func Identity(T Type, x T) T { return x }\nIdentity(42)", "42", "int"},
		{"Identity(\"hello\")", `"hello"`, "string"},
		{"func Swap(A, B Type, a A, b B) (B, A) { return b, a }\nSwap(42, \"hello\")", `("hello", 42)`, "(string, int)"},
		{"var text, number = Swap(42, \"hello\")\nnumber", "42", "int"},
		{"func Select(b bool, A Type, B Type) Type { switch b { case true: return A; case false: return B } }\nSelect(true, int, string)", "int", "Type(0)"},
		{"type Pair struct { Left int; Right string }\nPair{Left: answer, Right: \"x\"}.Left", "42", "int"},
		{"[2]int{40, 42}[1]", "42", "int"},
	} {
		values, err := session.Eval(test.source)
		if err != nil {
			t.Fatalf("%s: %v", test.source, err)
		}
		last := values[len(values)-1]
		if last.Value != test.value || last.Type != test.typ {
			t.Fatalf("%s: got %+v, want %s : %s", test.source, last, test.value, test.typ)
		}
	}
}

func TestEvaluationUsesCheckedLexicalContextAndRejectsOpenTerms(t *testing.T) {
	source := "var answer = 40 + 2\nfunc Add(x int) int { return x + answer }\nvar unfinished int = ?\nvar blocked = unfinished\nvar wrong int = \"no\"\n"
	result := typecheck.Check("test.ccgo", []byte(source))
	closed := Evaluate(result, strings.Index(source, "answer"), strings.Index(source, "answer"))
	if closed.Error != "" || closed.Values[0].Value != "42" {
		t.Fatalf("later errors prevented an independent value: %+v", closed)
	}
	start := strings.Index(source, "x + answer")
	selected := Evaluate(result, start, start+len("x + answer"))
	if selected.Error != "" || selected.Values[0].Value != "(x + 42)" {
		t.Fatalf("selection lost local context: %+v", selected)
	}
	for _, fragment := range []string{"var unfinished", "var blocked", "var wrong"} {
		position := strings.Index(source, fragment)
		if value := Evaluate(result, position, position); value.Error == "" || len(value.Values) != 0 {
			t.Fatalf("unchecked term evaluated: %+v", value)
		}
	}
	if value := Evaluate(result, start+1, start+3); value.Error == "" {
		t.Fatal("accepted a partial token selection")
	}
}

func TestCanEvaluateUsesTheSameTargetsAndPrerequisites(t *testing.T) {
	source := "package demo\n// no term here\nvar answer = 42\n\nvar text = \"hello\"\nfunc F(x int) int { return x + ? }\n"
	result := typecheck.Check("test.ccgo", []byte(source))
	for _, test := range []struct {
		fragment       string
		selected, want bool
	}{
		{"package demo", false, false},
		{"no term here", false, false},
		{"\n\n", false, false},
		{"var answer", false, true},
		{"\"hello\"", false, true},
		{"func F", false, false},
		{"x + ?", true, false},
		{"x", true, false},
		{"42", true, true},
	} {
		start := strings.Index(source, test.fragment)
		if test.fragment == "\n\n" {
			start++
		}
		end := start
		if test.selected {
			end += len(test.fragment)
		}
		if got := CanEvaluate(result, start, end); got != test.want {
			t.Fatalf("%q selection=%v: got evaluable=%v, want %v", test.fragment, test.selected, got, test.want)
		}
		if got := Evaluate(result, start, end); (got.Error == "") != test.want {
			t.Fatalf("availability disagrees with evaluation for %q: %+v", test.fragment, got)
		}
	}
}

func TestRecursiveInductiveValuesEvaluate(t *testing.T) {
	session := New()
	values, err := session.Eval(`type Unit struct {}
type Nat sum { Zero Unit; Succ Nat }
var zero Nat = Nat{Zero: Unit{}}
func Add(a, b Nat) Nat {
    switch a {
    case Nat{Zero: _}: return b
    case Nat{Succ: k}: return Nat{Succ: Add(k, b)}
    }
}
Add(Nat{Succ: zero}, Nat{Succ: zero})`)
	if err != nil {
		t.Fatal(err)
	}
	last := values[len(values)-1]
	if strings.Count(last.Value, "Succ:") != 2 || !strings.Contains(last.Value, "Zero:") || last.Type != "Nat" {
		t.Fatalf("recursive value did not reduce: %+v", last)
	}
}

func TestFailedSubmissionsDoNotPoisonTheSession(t *testing.T) {
	session := New()
	if _, err := session.Eval("var answer = 42"); err != nil {
		t.Fatal(err)
	}
	for _, source := range []string{"var bad int = ?", "var bad = missing", "var answer = 9", "var bad int = \"no\"", "var bad ="} {
		if _, err := session.Eval(source); err == nil {
			t.Fatalf("accepted %q", source)
		}
	}
	values, err := session.Eval("var bad = answer + 1")
	if err != nil || values[0].Value != "43" {
		t.Fatalf("failed input changed the environment: %+v, %v", values, err)
	}
	session.Reset()
	if _, err := session.Eval("answer"); err == nil {
		t.Fatal("reset retained session bindings")
	}
}

func TestREPLMultilineErrorsAndCommands(t *testing.T) {
	var output bytes.Buffer
	err := REPL(strings.NewReader("func Inc(x int) int {\nreturn x + 1\n}\nInc(41)\nmissing\nInc(42)\n:context\n:reset\n:quit\n"), &output, nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, expected := range []string{"… ", "42 : int", "unknown name missing", "43 : int", "Inc : func(x int) int", "Session reset."} {
		if !strings.Contains(output.String(), expected) {
			t.Fatalf("missing %q in REPL output:\n%s", expected, &output)
		}
	}
	if err := REPL(strings.NewReader("func Inc(x int) int {\n"), &bytes.Buffer{}, nil); err == nil {
		t.Fatal("unfinished input at EOF was silently accepted")
	}
}

func TestModuleSessionUsesImportedValuesAndResetKeepsPreloadedBindings(t *testing.T) {
	files := map[string][]byte{
		"ccgo.mod":            []byte("module example.com/demo\n"),
		"main.ccgo":           []byte("package main\nimport \"example.com/demo/logic\"\nvar answer = logic.Identity(42)\n"),
		"logic/identity.ccgo": []byte("package logic\nfunc Identity(T Type, x T) T { return x }\n"),
	}
	session, err := Open("main.ccgo", files["main.ccgo"], files)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := session.Eval("var extra = ?"); err == nil {
		t.Fatal("accepted unfinished module submission")
	}
	values, err := session.Eval("answer + 1")
	if err != nil || values[0].Value != "43" {
		t.Fatalf("module evaluation failed: %+v, %v", values, err)
	}
	session.Reset()
	values, err = session.Eval("logic.Identity(answer)")
	if err != nil || values[0].Value != "42" {
		t.Fatalf("reset lost preloaded bindings: %+v, %v", values, err)
	}
}

func TestImperativeEvaluationAndDeepTailLoop(t *testing.T) {
	source := `type Unit struct{}
type Nat sum {Zero Unit;Succ Nat}
var zero Nat=Nat{Zero:Unit{}}
func Add(n rec Nat,m Nat) Nat {return switch n {case Nat{Zero:_}:m;case Nat{Succ:k}:Nat{Succ:Add(k,m)}}}
func Double(n Nat) Nat {return Add(n,n)}
func Count(rest Nat) int {
 var count=0
 for {switch rest {case Nat{Zero:_}:return count;case Nat{Succ:k}:rest=k;count++}}
}
var n0 Nat=Nat{Succ:zero}
`
	for i := 1; i <= 16; i++ {
		source += fmt.Sprintf("var n%d=Double(n%d)\n", i, i-1)
	}
	source += "Count(n16)"
	result := typecheck.Check("deep.ccgo", []byte(source))
	if result.Status != typecheck.Checked {
		t.Fatalf("deep source failed checking: %+v", result.Diagnostics)
	}
	position := strings.LastIndex(source, "Count(n16)")
	evaluated := Evaluate(result, position, position)
	if evaluated.Error != "" || len(evaluated.Values) != 1 || evaluated.Values[0].Value != "65536" {
		t.Fatalf("deep loop did not evaluate: %+v", evaluated)
	}
}

func TestFunctionalCasesRecursorAndLocalEvaluation(t *testing.T) {
	session := New()
	source := `type Unit struct{}
type Nat sum {Zero Unit;Succ Nat}
var zero Nat=Nat{Zero:Unit{}}
var one Nat=Nat{Succ:zero}
func AsInt(n Nat) int {return Nat.Rec(func(Nat)Type{return int},0,func(k Nat,ih int)int{return ih+1},n)}
func F(b bool) int {var x=1;var y=10;if b {x=2;y=20};return x+y}
F(true)+AsInt(one)`
	values, err := session.Eval(source)
	if err != nil || values[len(values)-1].Value != "23" {
		t.Fatalf("case, state or recursor evaluation failed: %+v, %v", values, err)
	}
	local := `func F() int {var T Type=int;var x T=42;return x}`
	result := typecheck.Check("local.ccgo", []byte(local))
	start := strings.LastIndex(local, "x}")
	value := Evaluate(result, start, start+1)
	if value.Error != "" || value.Values[0].Value != "42" {
		t.Fatalf("local versions lost their definitions: %+v", value)
	}
}

func TestGenericConstructorPayloadsEvaluateWithTheirDeclaredBindings(t *testing.T) {
	session := New()
	_, err := session.Eval(`type Unit struct{}
type Inner struct { Count int; Flag bool }
type Outer struct { X Inner }
type Box(A Type) sum { Mk A }
func Open(A Type, box Box(A)) A {
    switch box { case Box(A){Mk: value}: return value }
}
func OpenRec(A Type, box Box(A)) A {
    return Box.Rec(A, func(Box(A)) Type { return A }, func(x A) A { return x }, box)
}
func ReadUnit(unit Unit) int {
    switch unit { case Unit{}: return 42 }
}
func MatchConcrete(box Box(Outer)) bool {
    switch box { case Box(Outer){Mk: {X: {Flag: flag}}}: return flag }
}
var empty Box(Unit) = Box(Unit){Mk: Unit{}}
var value Outer = Outer{X: {Count: 42, Flag: false}}
var single Box(Outer) = Box(Outer){Mk: value}
var multiple Box(Inner) = Box(Inner){Mk: value.X}
var nested Box(Box(Inner)) = Box(Box(Inner)){Mk: multiple}
type Concrete sum { Empty Unit; One Outer; Many Inner }
func ConcreteRec(value Concrete) int {
    return Concrete.Rec(func(Concrete) Type { return int }, 7,
        func(x Inner) int { return x.Count },
        func(count int, flag bool) int { return count }, value)
}
`)
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct{ source, value, typ string }{
		{"ReadUnit(Open(Unit, empty))", "42", "int"},
		{"ReadUnit(OpenRec(Unit, empty))", "42", "int"},
		{"Open(Outer, single).X.Flag", "false", "bool"},
		{"OpenRec(Outer, single).X.Flag", "false", "bool"},
		{"Open(Inner, multiple).Count", "42", "int"},
		{"OpenRec(Inner, multiple).Count", "42", "int"},
		{"Open(Inner, OpenRec(Box(Inner), nested)).Count", "42", "int"},
		{"MatchConcrete(single)", "false", "bool"},
		{"ConcreteRec(Concrete{Empty: Unit{}})", "7", "int"},
		{"ConcreteRec(Concrete{One: value})", "42", "int"},
		{"ConcreteRec(Concrete{Many: value.X})", "42", "int"},
	} {
		t.Run(test.source, func(t *testing.T) {
			values, err := session.Eval(test.source)
			if err != nil {
				t.Fatal(err)
			}
			last := values[len(values)-1]
			if last.Value != test.value || last.Type != test.typ {
				t.Fatalf("got %+v, want %s : %s", last, test.value, test.typ)
			}
		})
	}
}
