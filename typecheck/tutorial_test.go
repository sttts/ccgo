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
