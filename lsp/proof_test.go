package lsp

import (
	"strings"
	"testing"
)

func TestLeanGoProofStatesFollowCommandBoundaries(t *testing.T) {
	source := `theorem Id(P Prop) func(P) P by {
    intro(p)

    exact(p)

}
`
	s := open(t, source)
	d := s.documents[testURI]
	input := d.proofState(strings.Index(source, "intro") + 2)
	output := d.proofState(strings.Index(source, "intro(p)") + len("intro(p)") + 1)
	closed := d.proofState(strings.Index(source, "exact(p)") + len("exact(p)") + 1)
	if input == nil || input.Phase != "input" || len(input.Goals) != 1 || input.Goals[0].Expected != "func(P) P" {
		t.Fatalf("input: %+v", input)
	}
	if output == nil || output.Phase != "output" || len(output.Goals) != 1 || output.Goals[0].Expected != "P" {
		t.Fatalf("output: %+v", output)
	}
	if closed == nil || len(closed.Goals) != 0 || closed.Phase != "output" {
		t.Fatalf("closed: %+v", closed)
	}
	bindings := d.context(strings.Index(source, "intro(p)") + len("intro(p)") + 1)
	found := false
	for _, b := range bindings {
		found = found || b.Name == "p" && b.Local
	}
	if !found {
		t.Fatalf("introduced local missing: %+v", bindings)
	}
	if len(d.result.Goals) != 0 {
		t.Fatal("solved holes remain in goal navigation")
	}
	response := invoke(t, s, "ccgo/proofState", params(Position{Line: 2, Character: 0}), 3)
	if got := resultOf[*ProofState](t, response); got == nil || got.Phase != "output" {
		t.Fatalf("RPC: %+v", got)
	}
	response = invoke(t, s, "ccgo/proofState", map[string]any{"textDocument": map[string]any{"uri": testURI}, "position": Position{}}, 4)
	if response[0]["error"] == nil {
		t.Fatal("proofState accepted a request without revision")
	}
	bad := params(Position{})
	bad["version"] = 0
	if invoke(t, s, "ccgo/proofState", bad, 5)[0]["error"] == nil {
		t.Fatal("stale revision accepted")
	}
}

func TestLeanGoFailedStepShowsInputAndArgumentDiagnostic(t *testing.T) {
	source := `var n int = by { exact(true) }`
	d := checkDocument(testURI, source, 1)
	state := d.proofState(strings.Index(source, "true"))
	if state == nil || state.Phase != "failed" || len(state.Goals) != 1 || state.Goals[0].Expected != "int" {
		t.Fatalf("state: %+v", state)
	}
	if len(d.result.Diagnostics) != 1 || d.result.Diagnostics[0].Span.Start.Offset != strings.Index(source, "true") {
		t.Fatalf("diagnostics: %+v", d.result.Diagnostics)
	}
}
