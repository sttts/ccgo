package typecheck

import (
	"os"
	"strings"
	"testing"
)

func TestTutorial(t *testing.T) {
	exercises := []struct{ expected, solution string }{
		{"int", "42"},
		{"int", "n + 1"},
		{"func(int) int", "func(n int) int { return n + n }"},
		{"T", "value"},
		{"Type(0)", "Endomorphism(string)"},
		{"int", "42"},
		{"string", `"hello"`},
		{"Either(int, string)", "Either(int, string){Left: 42}"},
		{"T", "fallback"},
		{"T", "x"},
		{"A", "a"},
		{"B", "b"},
		{"A", "a"},
		{"int", "42"},
		{"string", `"hello"`},
		{"[n]T", "values"},
		{"[2]bool", "[2]bool{true, false}"},
		{"box.T", "box.Value"},
		{"int", "42"},
		{"Type(2)", "Type(1)"},
		{"P", "p"},
		{"R", "qr(pq(p))"},
		{"Q", "AndRight(P, Q, both)"},
		{"func(func(P) func(P Prop) P) func(P Prop) P", "func(deny Not(P)) False { return deny(p) }"},
		{"P(x)", "all(x)"},
		{"R", "some(R, use)"},
		{"func(P func(bool) Prop, proof P(true)) P(true)", "Refl(bool, true)"},
		{"func(P func(bool) Prop, proof P(false)) P(false)", "Refl(bool, false)"},
		{"P", "p"},
		{"T", "value.Witness"},
		{"int", "ih + 1"},
		{"Nat", "Nat{Succ: NatCopyPractice(k)}"},
		{"T", "x"},
		{"int", "count"},
	}
	source, err := os.ReadFile("../web/tutorial.ccgo")
	if err != nil {
		t.Fatal(err)
	}
	result := Check("tutorial.ccgo", source)
	if result.Status != Incomplete || len(result.Diagnostics) != 0 || len(result.Goals) != len(exercises) {
		t.Fatalf("tutorial must contain %d practice goals and no errors: %s, %+v, goals=%d", len(exercises), result.Status, result.Diagnostics, len(result.Goals))
	}
	for _, binding := range result.Bindings {
		want := Checked
		if strings.HasSuffix(binding.Name, "Practice") {
			want = Incomplete
		}
		if binding.Status != want {
			t.Errorf("tutorial definition %s: got %s, want %s", binding.Name, binding.Status, want)
		}
	}
	for name, want := range map[string]string{
		"cubeNumber": "int", "cubeText": "string", "UniverseOrdinary": "Type(0)",
		"UniversePolymorphic": "Type(1)", "UniverseProof": "Prop", "UniverseLargeProof": "Prop",
		"Dynamic": "Type(1)", "boolIsData": "Type(0)", "trueIsProposition": "Prop",
		"TrueData": "Prop", "FalseData": "Prop", "recoveredBoolean": "bool",
	} {
		if got := binding(t, result, name).Type; got != want {
			t.Errorf("tutorial universe or dependency example %s: got %s, want %s", name, got, want)
		}
	}
	for i, exercise := range exercises {
		if result.Goals[i].Expected != exercise.expected {
			t.Errorf("goal %d: got %s, want %s", i+1, result.Goals[i].Expected, exercise.expected)
		}
	}

	// The published solutions must close every goal in the complete program.
	var completed strings.Builder
	previous := 0
	for i, goal := range result.Goals {
		completed.Write(source[previous:goal.Span.Start.Offset])
		completed.WriteString(exercises[i].solution)
		previous = goal.Span.End.Offset
	}
	completed.Write(source[previous:])
	checked(t, completed.String())
}

func TestTutorialRejectedConversions(t *testing.T) {
	source, err := os.ReadFile("../web/tutorial.ccgo")
	if err != nil {
		t.Fatal(err)
	}
	for _, example := range []struct{ declaration, code string }{
		{`const wrongSum Either(int, string) = Either(int, string){Left: 42, Right: "hello"}`, "constructor-arity"},
		{"const wrongLength [3]int = copiedVector", "type-mismatch"},
		{"const wrongEvidence TrueData = true", "type-mismatch"},
		{"func ForbiddenWitness(T Type, P func(T) Prop, proof ExistsData(T, P)) T { return proof.Witness }", "prop-elimination"},
	} {
		t.Run(example.code+"/"+strings.Fields(example.declaration)[1], func(t *testing.T) {
			if !strings.Contains(string(source), "// "+example.declaration+"\n") {
				t.Fatal("rejected example must be published in the tutorial")
			}
			result := Check("tutorial.ccgo", []byte(string(source)+"\n"+example.declaration+"\n"))
			if result.Status != Invalid || !hasCode(result, example.code) {
				t.Fatalf("tutorial boundary accepted or wrong diagnostic: %s, %+v", result.Status, result.Diagnostics)
			}
		})
	}
}

func TestLeanGoTutorial(t *testing.T) {
	source, err := os.ReadFile("../web/lean-tutorial.ccgo")
	if err != nil {
		t.Fatal(err)
	}
	result := Check("lean-tutorial.ccgo", source)
	exercises := []struct{ name, expected, solution string }{
		{"IdentityPractice", "P", "p"},
		{"ApplyPractice", "P", "p"},
		{"ComposePractice", "Q", "pq(p)"},
		{"AndPractice", "P", "p"},
		{"dataPractice", "A", "value"},
	}
	if result.Status != Incomplete || len(result.Diagnostics) != 0 || len(result.Goals) != len(exercises) {
		t.Fatalf("Lean Go tutorial: status=%s, diagnostics=%+v, goals=%d", result.Status, result.Diagnostics, len(result.Goals))
	}
	unfinished := map[string]bool{}
	for _, exercise := range exercises {
		unfinished[exercise.name] = true
		if binding(t, result, exercise.name).Status != Incomplete {
			t.Errorf("exercise %s must start incomplete", exercise.name)
		}
	}
	for _, declaration := range result.Bindings {
		want := Checked
		if unfinished[declaration.Name] {
			want = Incomplete
		}
		if declaration.Status != want {
			t.Errorf("%s: got %s, want %s", declaration.Name, declaration.Status, want)
		}
	}

	// Check every published solution as part of the complete, standalone program.
	var completed strings.Builder
	previous := 0
	for i, goal := range result.Goals {
		exercise := exercises[i]
		if goal.Expected != exercise.expected {
			t.Errorf("%s: expected %s, got %s", exercise.name, exercise.expected, goal.Expected)
		}
		if string(source[goal.Span.Start.Offset:goal.Span.End.Offset]) != "?" {
			t.Fatal("exercise must expose a replaceable term hole")
		}
		if !strings.Contains(string(source), "// "+exercise.name+": "+exercise.solution+"\n") {
			t.Errorf("missing published solution for %s", exercise.name)
		}
		completed.Write(source[previous:goal.Span.Start.Offset])
		completed.WriteString(exercise.solution)
		previous = goal.Span.End.Offset
	}
	completed.Write(source[previous:])
	checked(t, completed.String())
}

func TestLeanGoExtensionTutorial(t *testing.T) {
	source, err := os.ReadFile("../web/tactic-extensions.ccgo")
	if err != nil {
		t.Fatal(err)
	}
	result := Check("tactic-extensions.ccgo", source)
	if result.Status != Checked || len(result.Diagnostics) != 0 || len(result.Goals) != 0 {
		t.Fatalf("extension tutorial: status=%s, diagnostics=%+v, goals=%d", result.Status, result.Diagnostics, len(result.Goals))
	}
	for _, declaration := range result.Bindings {
		if declaration.Status != Checked {
			t.Errorf("extension example %s did not check", declaration.Name)
		}
	}
}
