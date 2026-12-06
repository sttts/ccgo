package interpreter

import (
	"os"
	"strings"
	"testing"

	"github.com/sttts/ccgo/typecheck"
)

func TestExtractErasesProofsWithoutRunningCode(t *testing.T) {
	const source = `
type Eq(T Type; a T, b T) = Prop sum { Refl struct {Value T} -> Eq(T, Value, Value) }
type Doubled(n int) struct { Witness int; Proof Eq(int, Witness, n+n) }
func Double(n int) Doubled(n) {
    return Doubled(n){Witness: n+n, Proof: Eq(int, n+n, n+n){Refl: {Value: n+n}}}
}
func Certified(n int, proof Eq(int, n, n)) Doubled(n) {
    return Double(n)
}
const truth Eq(int, 5, 5) = Eq(int, 5, 5){Refl: {Value: 5}}
extract DoubleCode = Double
extract Call = Certified(5, truth)
extract Proof = truth
`
	result := typecheck.Check("extract.ccgo", []byte(source))
	if result.Status != typecheck.Checked {
		t.Fatalf("source did not check: %+v", result.Diagnostics)
	}
	outputs := Outputs(result)
	if len(outputs) != 3 {
		t.Fatalf("got %d outputs, want 3", len(outputs))
	}
	for _, output := range outputs {
		if output.Command != "extract" || output.Error != "" || len(output.Values) != 1 {
			t.Fatalf("extract failed: %+v", output)
		}
	}
	code := outputs[0].Values[0].Value
	for _, want := range []string{"func DoubleCode(n int)", "struct {Witness int}", "Witness: (n + n)"} {
		if !strings.Contains(code, want) {
			t.Fatalf("extraction lacks %q:\n%s", want, code)
		}
	}
	for _, unwanted := range []string{"Eq(", "Refl", "Proof", "Prop"} {
		if strings.Contains(code, unwanted) {
			t.Fatalf("extraction retained %q:\n%s", unwanted, code)
		}
	}
	call := outputs[1].Values[0].Value
	if !strings.Contains(call, "func Certified(n") || !strings.Contains(call, "const Call = Certified(5)") || strings.Contains(call, "truth") {
		t.Fatalf("erased call lost its computation or kept its proof: %s", call)
	}
	if got := outputs[2].Values[0].Value; got != "// Proof: erased (no runtime code)" {
		t.Fatalf("pure proof had runtime code: %s", got)
	}
	for _, binding := range result.Bindings {
		if binding.Name == "DoubleCode" || binding.Name == "Call" || binding.Name == "Proof" {
			t.Fatalf("extract introduced a logical binding: %s", binding.Name)
		}
	}
}

func TestExtractKeepsComputationalSumTags(t *testing.T) {
	const source = `
type Truth = Prop struct {}
type Choice sum { Left Truth; Right Truth }
type OrTruth = Prop sum { Left Truth; Right Truth }
func Read(c Choice) bool {
    switch c {
    case {Left: _}: return true
    case {Right: _}: return false
    }
}
const left = Choice{Left: Truth{}}
const right = Choice{Right: Truth{}}
const logical = OrTruth{Right: Truth{}}
extract ReadTag = Read
extract LeftCode = left
extract RightCode = right
extract NoCode = logical
`
	result := typecheck.Check("sum.ccgo", []byte(source))
	if result.Status != typecheck.Checked {
		t.Fatalf("source did not check: %+v", result.Diagnostics)
	}
	outputs := Outputs(result)
	if len(outputs) != 4 {
		t.Fatalf("got %d outputs", len(outputs))
	}
	for _, output := range outputs {
		if output.Error != "" {
			t.Fatalf("extraction failed: %+v", output)
		}
	}
	for i, want := range []string{"case Choice{Left}: true", "const LeftCode = Choice{Left}", "const RightCode = Choice{Right}", "// NoCode: erased (no runtime code)"} {
		if got := outputs[i].Values[0].Value; !strings.Contains(got, want) || strings.Contains(got, "Truth") {
			t.Fatalf("output %d: %q, want %q", i, got, want)
		}
	}
	if !strings.Contains(outputs[0].Values[0].Value, "case Choice{Right}: false") {
		t.Fatalf("lost second constructor: %+v", outputs[0])
	}
}

func TestExtractPreservesStructuralRecursionAndErasesLocalProof(t *testing.T) {
	const source = `
type Unit struct {}
type Nat sum { Zero Unit; Succ Nat }
type Truth = Prop struct {}
func Count(n rec Nat, p Truth) int {
    const local = Truth{}
    return switch n {
    case {Zero: _}: 0
    case {Succ: tail}: 1 + Count(tail, local)
    }
}
extract CountCode = Count
`
	result := typecheck.Check("rec.ccgo", []byte(source))
	if result.Status != typecheck.Checked {
		t.Fatalf("source did not check: %+v", result.Diagnostics)
	}
	outputs := Outputs(result)
	if len(outputs) != 1 || outputs[0].Error != "" {
		t.Fatalf("extraction failed: %+v", outputs)
	}
	code := outputs[0].Values[0].Value
	for _, want := range []string{"type Nat sum", "func CountCode(n Nat) int", "case Nat{Succ: value}", "CountCode(value)"} {
		if !strings.Contains(code, want) {
			t.Fatalf("extraction lacks %q: %s", want, code)
		}
	}
	if strings.Contains(code, "Truth") || strings.Contains(code, "local") {
		t.Fatalf("retained proof: %s", code)
	}
}

func TestExtractIndexedSingletonUsesItsIndexNotTheProof(t *testing.T) {
	const source = `
type Eq(T Type; a T, b T) = Prop sum { Refl struct {Value T} -> Eq(T, Value, Value) }
func ReadIndex(a, b int, p Eq(int,a,b)) int {
    switch p {
    case {Refl: {Value: v}}: return v
    }
}
extract IndexCode = ReadIndex
`
	result := typecheck.Check("eq.ccgo", []byte(source))
	if result.Status != typecheck.Checked {
		t.Fatalf("source did not check: %+v", result.Diagnostics)
	}
	output := Outputs(result)[0]
	if output.Error != "" {
		t.Fatalf("extraction failed: %s", output.Error)
	}
	code := output.Values[0].Value
	if !strings.Contains(code, "func IndexCode(a int, b int) int") ||
		(!strings.Contains(code, "return a") && !strings.Contains(code, "return b")) || strings.Contains(code, "switch") || strings.Contains(code, "Eq(") {
		t.Fatalf("did not reconstruct the index: %s", code)
	}
}

func TestExtractAdventRoot(t *testing.T) {
	// Reuse the mathematically checked Day 7 algorithm, giving its evidence
	// types sort Prop rather than Type. No algorithmic rewrite is needed.
	data, err := os.ReadFile("../web/advent/dec-7.ccgo")
	if err != nil {
		t.Fatal(err)
	}
	source := strings.Replace(string(data), "type Eq7(T Type; a T, b T) sum {", "type Eq7(T Type; a T, b T) = Prop sum {", 1)
	source = strings.Replace(source, "type Interval(n, k, width Nat) struct {", "type Interval(n, k, width Nat) = Prop struct {", 1)
	source += "\nextract FloorRoot = ProveRoot\n"
	result := typecheck.Check("root.ccgo", []byte(source))
	if result.Status != typecheck.Incomplete {
		t.Fatalf("source did not check (with exercises): %+v", result.Diagnostics)
	}
	output := result.Outputs[len(result.Outputs)-1]
	values, err := result.Evaluate(output.Span)
	if err != nil || len(values) != 1 {
		t.Fatalf("extraction failed: %+v, %v", values, err)
	}
	code := values[0].Value
	for _, want := range []string{"type Nat sum", "type Decision7 sum", "func FloorRoot(n Nat, depth Nat) struct {Witness Nat}", "func Narrow(", "func SearchRoot(", "case Decision7{Yes}", "case Decision7{No}"} {
		if !strings.Contains(code, want) {
			t.Fatalf("missing %q in:\n%s", want, code)
		}
	}
	for _, unwanted := range []string{"Eq7(", "Refl", "MoveUpper", "AddAssoc", "adequate", "Bounds", "before Interval"} {
		if strings.Contains(code, unwanted) {
			t.Fatalf("retained %q in:\n%s", unwanted, code)
		}
	}
}

func TestExtractRejectsUncheckedTermsAndOpenRuntimeValues(t *testing.T) {
	const source = `
const unfinished int = ?
extract Bad = unfinished
func F(x int) int {
    extract Open = x
    return x
}
extract Later = 42
`
	result := typecheck.Check("errors.ccgo", []byte(source))
	outputs := Outputs(result)
	if len(outputs) != 3 || outputs[0].Error == "" || outputs[1].Error == "" || len(outputs[2].Values) != 1 ||
		outputs[2].Values[0].Value != "const Later = 42" {
		t.Fatalf("invalid extraction or blocked independent output: %+v", outputs)
	}
}

func TestExtractREPL(t *testing.T) {
	session := New()
	if _, err := session.Eval("func F(x int) int { return x + 1 }"); err != nil {
		t.Fatal(err)
	}
	values, err := session.Eval("extract G = F")
	if err != nil || len(values) != 1 || !strings.Contains(values[0].Value, "func G(x int) int") {
		t.Fatalf("REPL extraction: %+v, %v", values, err)
	}
}

func TestExtractPreservesDataButErasesTheExistential(t *testing.T) {
	const source = `
type Eq(T Type; a T, b T) = Prop sum { Refl struct {Value T} -> Eq(T, Value, Value) }
type Below(n int) struct { Witness int; Bound Eq(bool, Witness*Witness <= n, true) }
type ExistsBelow(n int) = Prop struct { Witness int; Bound Eq(bool, Witness*Witness <= n, true) }
const a = Below(12345){Witness:110,Bound:Eq(bool,true,true){Refl:{Value:true}}}
const b = Below(12345){Witness:111,Bound:Eq(bool,true,true){Refl:{Value:true}}}
const proof = ExistsBelow(12345){Witness:111,Bound:Eq(bool,true,true){Refl:{Value:true}}}
extract DataA = a
extract DataB = b
extract Proof = proof
`
	result := typecheck.Check("witness.ccgo", []byte(source))
	if result.Status != typecheck.Checked {
		t.Fatalf("source did not check: %+v", result.Diagnostics)
	}
	outputs := Outputs(result)
	for i, want := range []string{"Witness: 110", "Witness: 111", "// Proof: erased (no runtime code)"} {
		if outputs[i].Error != "" || !strings.Contains(outputs[i].Values[0].Value, want) ||
			strings.Contains(outputs[i].Values[0].Value, "Bound") {
			t.Fatalf("wrong witness extraction: %+v", outputs[i])
		}
	}
}
