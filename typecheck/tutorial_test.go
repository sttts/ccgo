package typecheck

import (
	"os"
	"strings"
	"testing"
)

func TestTutorial(t *testing.T) {
	source, err := os.ReadFile("../web/tutorial.ccgo")
	if err != nil {
		t.Fatal(err)
	}
	result := Check("tutorial.ccgo", source)
	if result.Status != Incomplete || len(result.Diagnostics) != 0 || len(result.Goals) != 7 {
		t.Fatalf("tutorial must contain exactly seven exercises and no errors: %s, %+v, goals=%+v", result.Status, result.Diagnostics, result.Goals)
	}
	for _, name := range []string{"Identity", "Swap", "DependentIdentity", "ComposeProofs", "AndComm", "OrComm", "Refl", "Sym", "Trans", "Cong", "ExistsIntro", "TrueWitness", "NotInvolution", "DeMorgan", "CubeFamily", "IdentityLarge", "IdentityAtAnyUniverse", "NatAdd", "NatAddDirect", "NatAddZero", "NatInduction", "VectorHead", "VectorTail", "ExistsDataIntro"} {
		if binding(t, result, name).Status != Checked {
			t.Errorf("tutorial definition %s did not check", name)
		}
	}
	for name, want := range map[string]string{"cubeNumber": "int", "cubeText": "string", "UniverseOrdinary": "Type(0)", "UniversePolymorphic": "Type(1)", "UniverseProof": "Prop", "UniverseLargeProof": "Prop"} {
		if got := binding(t, result, name).Type; got != want {
			t.Errorf("tutorial universe or dependency example %s: got %s, want %s", name, got, want)
		}
	}
	for i, want := range []string{"A", "B", "A", "R"} {
		if result.Goals[i].Expected != want {
			t.Errorf("exercise %d: got %s, want %s", i+1, result.Goals[i].Expected, want)
		}
	}

	// The published solutions must close every goal in the complete program.
	solutions := []string{"a", "b", "a", "qr(pq(p))", "func(deny Not(P)) False { return deny(p) }", "Refl(bool, true)", "Refl(bool, false)"}
	var completed strings.Builder
	previous := 0
	for i, goal := range result.Goals {
		completed.Write(source[previous:goal.Span.Start.Offset])
		completed.WriteString(solutions[i])
		previous = goal.Span.End.Offset
	}
	completed.Write(source[previous:])
	checked(t, completed.String())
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
