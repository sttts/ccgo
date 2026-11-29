package lsp

import (
	"strings"
	"testing"
)

func TestConstantSymbolsCompletionAndDefinition(t *testing.T) {
	source := "const answer = 42\nvar legacy = 43\nfunc F() int { return answer }\n"
	s := open(t, source)
	doc := s.documents[testURI]
	symbols := resultOf[[]struct {
		Name string
		Kind int
	}](t, invoke(t, s, "textDocument/documentSymbol", params(Position{}), 2))
	if len(symbols) != 3 || symbols[0].Kind != 14 || symbols[1].Kind != 13 {
		t.Fatalf("lost constant symbol kind: %+v", symbols)
	}
	pos := doc.position(strings.LastIndex(source, "answer"))
	locations := resultOf[[]Location](t, invoke(t, s, "textDocument/definition", params(pos), 3))
	if len(locations) != 1 || locations[0].Range.Start != doc.position(strings.Index(source, "answer")) {
		t.Fatalf("constant definition: %+v", locations)
	}
	found := false
	for _, item := range doc.completions(len(source)) {
		if item.Label == "const" {
			found = true
			if !strings.HasPrefix(item.TextEdit.NewText, "const ") {
				t.Fatalf("wrong const snippet: %+v", item)
			}
		}
	}
	if !found {
		t.Fatal("missing const completion")
	}
}
