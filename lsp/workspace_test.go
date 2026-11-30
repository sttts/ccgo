package lsp

import (
	"encoding/json"
	"strings"
	"testing"
)

func TestWorkspaceImportDiagnosticsAndEdits(t *testing.T) {
	const mainURI = "file:///workspace/main.ccgo"
	const proofURI = "file:///workspace/logic/proof.ccgo"
	main := "package demo\nimport \"example.com/demo/logic\"\nvar answer = logic.Identity(42)\n"
	proof := "package logic\nfunc Identity(T Type, x T) T { return x }\nvar unfinished int = ?\n"
	s := NewServer()
	invoke(t, s, "initialize", nil, 1)
	resultOf[map[string]any](t, invoke(t, s, "ccgo/setWorkspace", map[string]any{"files": map[string]string{"ccgo.mod": "module example.com/demo\n", "main.ccgo": main, "logic/proof.ccgo": proof}}, 2))
	openURI := func(uri, source string) {
		invoke(t, s, "textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": uri, "version": 1, "text": source}}, nil)
	}
	openURI(mainURI, main)
	openURI(proofURI, proof)
	doc := s.documents[mainURI]
	inspection := doc.inspect(0)
	if checkedAt(doc, strings.Index(main, "import")) || checkedAt(doc, strings.Index(main, "logic.Identity")) {
		t.Fatal("an unfinished import or its use was marked verified")
	}
	if inspection.PendingImports != 1 || inspection.Status != "incomplete" || len(inspection.Goals) != 0 || inspection.Errors != 0 {
		t.Fatalf("dependency goals must be distinct from local holes: %+v", inspection)
	}
	diagnostics := doc.diagnostics()
	if len(diagnostics) != 1 || diagnostics[0].Code != "incomplete-import" || diagnostics[0].Severity != 3 || diagnostics[0].Range.Start.Line != 1 {
		t.Fatalf("missing import diagnostic: %+v", diagnostics)
	}
	origin := diagnostics[0].RelatedInformation[0].Location
	if origin.URI != proofURI || origin.Range.Start != s.documents[proofURI].position(strings.Index(proof, "?")) {
		t.Fatalf("lost dependency origin: %+v", origin)
	}
	definition := doc.definition(strings.Index(main, "Identity"))
	if len(definition) != 1 || definition[0].URI != proofURI || definition[0].Range.Start.Line != 1 {
		t.Fatalf("incorrect cross-file definition: %+v", definition)
	}
	change := func(version int, text string) []map[string]json.RawMessage {
		return invoke(t, s, "textDocument/didChange", map[string]any{"textDocument": map[string]any{"uri": proofURI, "version": version}, "contentChanges": []any{map[string]any{"text": text}}}, nil)
	}
	updated := change(2, strings.ReplaceAll(proof, "?", "42"))
	if len(updated) != 2 || s.documents[mainURI].result.Status != "checked" || s.documents[mainURI].version != 1 || len(s.documents[mainURI].diagnostics()) != 0 {
		t.Fatal("dependency change did not republish the unchanged importer as checked")
	}
	if doc := s.documents[mainURI]; !checkedAt(doc, strings.Index(main, "import")) || !checkedAt(doc, strings.Index(main, "var answer")) {
		t.Fatal("completing the dependency did not verify its import and use")
	}
	if len(change(1, proof)) != 0 || s.documents[mainURI].result.Status != "checked" {
		t.Fatal("stale dependency revision overwrote a checked proof")
	}
	change(3, proof)
	if checkedAt(s.documents[mainURI], strings.Index(main, "var answer")) {
		t.Fatal("reopening a dependency goal retained obsolete verified regions")
	}
	if s.documents[mainURI].inspect(0).PendingImports != 1 {
		t.Fatal("reopening a dependency goal did not invalidate its importer")
	}
	change(4, strings.ReplaceAll(proof, "?", "false"))
	if d := s.documents[mainURI].diagnostics(); d[0].Code != "invalid-import" || d[0].Severity != 1 {
		t.Fatalf("broken dependency must be an error: %+v", d)
	}
}

func TestWorkspaceValidationPreservesSession(t *testing.T) {
	s := open(t, "var draft int = 42")
	config := map[string]any{"files": map[string]string{"ccgo.mod": "module demo", "main.ccgo": "package main\nvar x = 1"}, "validateOnly": true}
	resultOf[map[string]any](t, invoke(t, s, "ccgo/setWorkspace", config, 2))
	if s.workspace != nil || s.documents[testURI].text != "var draft int = 42" {
		t.Fatal("validating a project replaced the active draft")
	}
	config["files"] = map[string]string{"main.ccgo": "package main"}
	if response := invoke(t, s, "ccgo/setWorkspace", config, 3); response[0]["error"] == nil || s.workspace != nil {
		t.Fatal("accepted a project without ccgo.mod")
	}
}

func TestModuleFileValidationWithoutSources(t *testing.T) {
	s := open(t, "const draft = 42")
	config := map[string]any{"files": map[string]string{"ccgo.mod": "module example.com/empty\n"}, "validateOnly": true}
	result := resultOf[map[string]any](t, invoke(t, s, "ccgo/setWorkspace", config, 2))
	if result["module"] != "example.com/empty" || s.workspace != nil {
		t.Fatalf("module validation must work without sources or changing the active workspace: %+v", result)
	}
	config["validateOnly"] = false
	if response := invoke(t, s, "ccgo/setWorkspace", config, 3); response[0]["error"] == nil {
		t.Fatal("an active source workspace still requires source files")
	}
}
