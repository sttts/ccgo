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
		{"int", "42"},
		{"string", `"hello"`},
		{"A", "a"},
		{"B", "b"},
		{"A", "a"},
		{"R", "qr(pq(p))"},
		{"func(func(P) func(P Prop) P) func(P Prop) P", "func(deny Not(P)) False { return deny(p) }"},
		{"func(P func(bool) Prop, proof P(true)) P(true)", "Refl(bool, true)"},
		{"func(P func(bool) Prop, proof P(false)) P(false)", "Refl(bool, false)"},
	}
	source, err := os.ReadFile("../web/tutorial.ccgo")
	if err != nil {
		t.Fatal(err)
	}
	result := Check("tutorial.ccgo", source)
	if result.Status != Incomplete || len(result.Diagnostics) != 0 || len(result.Goals) != len(exercises) {
		t.Fatalf("tutorial must contain %d practice goals and no errors: %s, %+v, goals=%+v", len(exercises), result.Status, result.Diagnostics, result.Goals)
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
	for name, want := range map[string]string{"cubeNumber": "int", "cubeText": "string", "UniverseOrdinary": "Type(0)", "UniversePolymorphic": "Type(1)", "UniverseProof": "Prop", "UniverseLargeProof": "Prop"} {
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
