package interpreter

import (
	"strings"
	"testing"

	"github.com/sttts/ccgo/typecheck"
)

func TestTermAndEvalCommands(t *testing.T) {
	const source = `func Add(x, y int) int { return x + y }
func F(x int) int { return Add(1, 2) }
term F
eval F
eval F(42)
term func(x int) int { return 1 + 2 }
type Box struct { F func(int) int }
term Box{F: F}
eval Box{F: F}
`
	result := typecheck.Check("commands.ccgo", []byte(source))
	if result.Status != typecheck.Checked || len(result.Diagnostics) != 0 {
		t.Fatalf("commands did not check: %+v", result.Diagnostics)
	}
	outputs := Outputs(result)
	wants := []string{"return Add(1, 2)", "return 3", "3", "return (1 + 2)", "return Add(1, 2)", "return 3"}
	if len(outputs) != len(wants) {
		t.Fatalf("got %d outputs, want %d", len(outputs), len(wants))
	}
	for i, want := range wants {
		if outputs[i].Error != "" || len(outputs[i].Values) != 1 || !strings.Contains(outputs[i].Values[0].Value, want) {
			t.Fatalf("output %d: %+v, want %s", i, outputs[i], want)
		}
	}
	for _, binding := range result.Bindings {
		if binding.Name == "term" || binding.Name == "eval" {
			t.Fatal("commands introduced logical bindings")
		}
	}
	session := New()
	if _, err := session.Eval("func F(x int) int { return 1 + 2 }"); err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct{ input, want string }{{"term F", "return (1 + 2)"}, {"eval F", "return 3"}} {
		values, err := session.Eval(test.input)
		if err != nil || len(values) != 1 || !strings.Contains(values[0].Value, test.want) {
			t.Fatalf("REPL %s: %+v, %v", test.input, values, err)
		}
	}
}

func TestOutputCommandsUseCurrentLocalVersions(t *testing.T) {
	const source = `func Local(x int) int {
    const saved = 2
    var count = 1
    term func(y int) int { return y + saved }
    count++
    eval count
    term x
    return count
}
func Make(x int) func(int) int { return func(y int) int { return x + y } }
term Make(40)
eval Local(7)
`
	result := typecheck.Check("locals.ccgo", []byte(source))
	if result.Status != typecheck.Checked || len(result.Diagnostics) != 0 {
		t.Fatalf("local commands did not check: %+v", result.Diagnostics)
	}
	outputs := Outputs(result)
	wants := []string{"return (y + 2)", "2", "x", "return (40 + y)", "2"}
	if len(outputs) != len(wants) {
		t.Fatalf("lost local commands: %+v", outputs)
	}
	for i, want := range wants {
		if outputs[i].Error != "" || len(outputs[i].Values) != 1 || !strings.Contains(outputs[i].Values[0].Value, want) {
			t.Fatalf("local output %d: %+v, want %s", i, outputs[i], want)
		}
	}
	position := strings.Index(source, "eval count")
	if value := Evaluate(result, position, position); value.Error != "" || value.Values[0].Value != "2" {
		t.Fatalf("manual evaluation did not target the local command: %+v", value)
	}
}

func TestOutputErrorsDoNotExecuteUncheckedTermsOrHideLaterResults(t *testing.T) {
	const source = `eval later
const later = 42
func Open(x int) int { return ? }
term Open
eval Open
eval later
`
	result := typecheck.Check("errors.ccgo", []byte(source))
	outputs := Outputs(result)
	if len(outputs) != 4 {
		t.Fatalf("lost output commands: %+v", outputs)
	}
	for i := 0; i < 3; i++ {
		if outputs[i].Error == "" || len(outputs[i].Values) != 0 {
			t.Fatalf("unchecked output ran: %+v", outputs[i])
		}
	}
	if outputs[3].Error != "" || outputs[3].Values[0].Value != "42" {
		t.Fatalf("later independent output was blocked: %+v", outputs[3])
	}
}

func TestTermDisplayPreservesLetsAndCasesWithoutExposingSolvedMetas(t *testing.T) {
	const source = `func Identity(A Type, value A) A { return value }
func F(x int) int { const y = x + 1; return Identity(y) }
term F
eval F
func Pick(b bool) int { return switch b { case true: 1 + 2; case false: 4 + 5 } }
term Pick
eval Pick
`
	result := typecheck.Check("structure.ccgo", []byte(source))
	if result.Status != typecheck.Checked {
		t.Fatalf("failed to check: %+v", result.Diagnostics)
	}
	outputs := Outputs(result)
	for _, output := range outputs {
		if output.Error != "" || len(output.Values) != 1 || strings.Contains(output.Values[0].Value, "?") {
			t.Fatalf("display lost elaborated structure: %+v", output)
		}
	}
	for i, fragments := range [][]string{{"const y", "Identity(int, y)"}, {"return (x + 1)"}, {"case true", "1 + 2", "4 + 5"}, {"case true: 3", "case false: 9"}} {
		for _, fragment := range fragments {
			if !strings.Contains(outputs[i].Values[0].Value, fragment) {
				t.Fatalf("output %d lacks %s: %s", i, fragment, outputs[i].Values[0].Value)
			}
		}
	}
}

func TestNestedOutputSelectionUsesTheSmallestCommand(t *testing.T) {
	const source = `func F(x int) int {
    term func(y int) int {
        eval x
        return y + 1
    }
    return x
}`
	result := typecheck.Check("nested.ccgo", []byte(source))
	if result.Status != typecheck.Checked || len(result.Outputs) != 2 {
		t.Fatalf("nested commands failed: %+v", result.Diagnostics)
	}
	offset := strings.Index(source, "eval x")
	value := Evaluate(result, offset, offset)
	if value.Error != "" || len(value.Values) != 1 || value.Values[0].Value != "x" {
		t.Fatalf("cursor selected the outer command: %+v", value)
	}
}
