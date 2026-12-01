package lsp

import (
	"strings"
	"testing"
)

func contextGroup(t *testing.T, inspection Inspection, id string) ContextGroup {
	t.Helper()
	for _, group := range inspection.ContextGroups {
		if group.ID == id {
			return group
		}
	}
	t.Fatalf("missing context group %s: %+v", id, inspection.ContextGroups)
	return ContextGroup{}
}

func TestLocalContextIncludesImperativeVariables(t *testing.T) {
	const source = `func ContinueFromNine(
    LE func(int, int) Type,
    transitive func(a, b, c int) func(LE(a, b)) func(LE(b, c)) LE(a, c),
    twoLeNine LE(2, 9),
) func(LE(9, 12)) LE(2, 12) {
    var chain = transitive(2, 9, 12)
    return ?
}`
	doc := checkDocument(testURI, source, 1)
	if len(doc.result.Diagnostics) != 0 || len(doc.result.Goals) != 1 {
		t.Fatalf("unexpected checking result: %+v", doc.result)
	}
	for _, offset := range []int{strings.Index(source, "?"), strings.Index(source, "?") + 1} {
		inspection := doc.inspect(offset)
		local := contextGroup(t, inspection, "local")
		if len(local.Bindings) != 4 || local.Bindings[3].Name != "chain" {
			t.Fatalf("local variable missing at return hole offset %d: %+v", offset, local)
		}
		chain := local.Bindings[3]
		if chain.Type != "func(LE(2, 9)) func(LE(9, 12)) LE(2, 12)" || !chain.Local || chain.Status != "checked" || chain.Range.Start != doc.position(strings.Index(source, "chain")) {
			t.Fatalf("incorrect local binding: %+v", chain)
		}
		if inspection.Selection == nil || !inspection.Selection.Goal || len(inspection.Context) != len(local.Bindings) || len(inspection.Goals[0].Context) != len(local.Bindings) {
			t.Fatalf("goal and grouped contexts disagree: %+v", inspection)
		}
		found := false
		for _, item := range doc.completions(offset) {
			found = found || item.Label == "chain"
		}
		if !found {
			t.Fatal("local variable missing from completion")
		}
	}
}

func TestContextGroupsRespectScopeAndImportOrigins(t *testing.T) {
	const uri = "file:///workspace/main.ccgo"
	source := "package demo\nimport library \"example.com/demo/logic\"\nvar Before = 1\nfunc F(T Type, x T) T { return ? }\nvar After = 2\n"
	s := NewServer()
	invoke(t, s, "initialize", nil, 1)
	resultOf[map[string]any](t, invoke(t, s, "ccgo/setWorkspace", map[string]any{"files": map[string]string{
		"ccgo.mod":     "module example.com/demo\n",
		"a.ccgo":       "package demo\nvar Shared = 1\n",
		"main.ccgo":    source,
		"logic/l.ccgo": "package logic\nfunc Identity(T Type, x T) T { return x }\nvar private = 1\n",
	}}, 2))
	invoke(t, s, "textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": uri, "version": 1, "text": source}}, nil)
	doc := s.documents[uri]
	inspection := doc.inspect(strings.Index(source, "?"))
	local := contextGroup(t, inspection, "local")
	file := contextGroup(t, inspection, "file")
	pkg := contextGroup(t, inspection, "package")
	imp := contextGroup(t, inspection, "import:example.com/demo/logic:library")
	if len(local.Bindings) != 2 || local.Bindings[1].Name != "x" || local.Bindings[1].Type != "T" {
		t.Fatalf("lost local context: %+v", local)
	}
	if len(file.Bindings) != 1 || file.Bindings[0].Name != "Before" || len(pkg.Bindings) != 1 || pkg.Bindings[0].Name != "Shared" {
		t.Fatalf("incorrect file/package split: %+v, %+v", file, pkg)
	}
	if len(contextGroup(t, inspection, "axioms").Bindings) != 0 {
		t.Fatal("parameters or primitives were called axioms")
	}
	if !imp.Available || len(imp.Bindings) != 1 || imp.Bindings[0].Name != "library.Identity" || imp.Bindings[0].URI != "file:///workspace/logic/l.ccgo" || len(imp.Files) != 1 {
		t.Fatalf("incorrect import group: %+v", imp)
	}
	beforeImport := contextGroup(t, doc.inspect(0), imp.ID)
	if beforeImport.Available || len(beforeImport.Bindings) != 0 {
		t.Fatal("future import bindings leaked into the context")
	}
	between := doc.inspect(strings.Index(source, "var After") - 1)
	if len(contextGroup(t, between, "local").Bindings) != 0 || len(contextGroup(t, between, "package").Bindings) != 1 {
		t.Fatal("locals leaked outside the function, or package context disappeared")
	}
	definition := doc.definition(strings.Index(source, "example.com") + 2)
	if len(definition) != 1 || definition[0].URI != "file:///workspace/logic/l.ccgo" {
		t.Fatalf("import paths must open their source: %+v", definition)
	}
	if doc.hover(strings.Index(source, "example.com")) == nil {
		t.Fatal("import path lacks an explanatory hover")
	}
}
