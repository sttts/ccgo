package lsp

import (
	"strings"
	"testing"
)

func TestInspectionReturnsVersionedOutputCommands(t *testing.T) {
	const source = "func F(x int) int { return 1 + 2 }\nterm F\neval F\neval F(0)\n"
	s := open(t, source)
	doc := s.documents[testURI]
	inspection := resultOf[Inspection](t, invoke(t, s, "ccgo/inspect", params(Position{}), 2))
	if len(inspection.Outputs) != 3 {
		t.Fatalf("missing automatic outputs: %+v", inspection)
	}
	for i, output := range inspection.Outputs {
		if output.URI != testURI || output.Version != 1 || output.Error != "" || output.Range.Start.Line != i+1 || output.Values[0].FormattedValue == "" {
			t.Fatalf("output lost its source revision or display: %+v", output)
		}
	}
	if inspection.Outputs[0].Command != "term" || !strings.Contains(inspection.Outputs[0].Values[0].Value, "1 + 2") || inspection.Outputs[1].Command != "eval" || !strings.Contains(inspection.Outputs[1].Values[0].Value, "return 3") {
		t.Fatalf("term and eval became indistinguishable: %+v", inspection.Outputs)
	}
	invoke(t, s, "textDocument/didChange", map[string]any{"textDocument": map[string]any{"uri": testURI, "version": 2}, "contentChanges": []any{map[string]any{"text": strings.ReplaceAll(source, "1 + 2", "2 + 2")}}}, nil)
	current := s.documents[testURI].inspect(0)
	if current.Outputs[2].Version != 2 || current.Outputs[2].Values[0].Value != "4" {
		t.Fatalf("stale automatic output survived an edit: %+v", current.Outputs)
	}
	if doc.inspect(0).Outputs[2].Values[0].Value != "3" {
		t.Fatal("a later revision mutated an earlier result")
	}
}

func TestOutputCommandsRefreshWhenAnImportedDefinitionChanges(t *testing.T) {
	const uri = "file:///workspace/main.ccgo"
	const source = "package demo\nimport \"example.com/demo/lib\"\neval lib.F(0)\n"
	s := NewServer()
	invoke(t, s, "initialize", nil, 1)
	resultOf[map[string]any](t, invoke(t, s, "ccgo/setWorkspace", map[string]any{"files": map[string]string{
		"ccgo.mod": "module example.com/demo\n", "main.ccgo": source,
		"lib/lib.ccgo": "package lib\nfunc F(x int) int { return 1 + 2 }\n",
	}}, 2))
	invoke(t, s, "textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": uri, "version": 1, "text": source}}, nil)
	before := s.documents[uri].inspect(0)
	if len(before.Outputs) != 1 || before.Outputs[0].Values[0].Value != "3" {
		t.Fatalf("import output failed: %+v", before.Outputs)
	}
	invoke(t, s, "textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": "file:///workspace/lib/lib.ccgo", "version": 1, "text": "package lib\nfunc F(x int) int { return 2 + 2 }\n"}}, nil)
	after := s.documents[uri].inspect(0)
	if after.Version != before.Version || len(after.Outputs) != 1 || after.Outputs[0].Values[0].Value != "4" {
		t.Fatalf("stale output from imported definition: %+v", after.Outputs)
	}
}

func TestExtractionIsAnAutomaticOutputAndKeepsFormatting(t *testing.T) {
	const source = "type Truth = Prop struct {}\nfunc F(x int, p Truth) int { return x + 1 }\nextract G = F\n"
	s := open(t, source)
	inspection := s.documents[testURI].inspect(0)
	if len(inspection.Outputs) != 1 {
		t.Fatalf("missing extraction: %+v", inspection.Outputs)
	}
	output := inspection.Outputs[0]
	if output.Command != "extract" || output.Error != "" || len(output.Values) != 1 {
		t.Fatalf("invalid extraction: %+v", output)
	}
	value := output.Values[0]
	if !strings.Contains(value.Value, "func G(x int) int {\n") || strings.Contains(value.Value, "Truth") || value.FormattedValue != value.Value {
		t.Fatalf("wrong extracted code: %+v", value)
	}
}
