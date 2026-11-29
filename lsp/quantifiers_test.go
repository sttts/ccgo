package lsp

import (
	"strings"
	"testing"
)

func TestQuantifierNameNavigationAndCompletion(t *testing.T) {
	text := "type ∀ int\ntype ∃ bool\nvar all ∀ = 42\nvar some ∃ = true\n"
	s := open(t, text)
	doc := s.documents[testURI]
	for _, name := range []string{"∀", "∃"} {
		pos := doc.position(strings.LastIndex(text, name))
		locations := resultOf[[]Location](t, invoke(t, s, "textDocument/definition", params(pos), 2))
		if len(locations) != 1 || locations[0].Range.Start != doc.position(strings.Index(text, name)) {
			t.Fatalf("missing definition for %s: %+v", name, locations)
		}
		if locations[0].Range.End.Character-locations[0].Range.Start.Character != 1 {
			t.Fatalf("quantifier definition must span one UTF-16 character: %+v", locations)
		}
		found := false
		for _, completion := range doc.completions(strings.LastIndex(text, name) + len(name)) {
			if completion.Label == name {
				found = true
				replacement := completion.TextEdit.Range
				if replacement.End.Character-replacement.Start.Character != 1 || completion.TextEdit.NewText != name {
					t.Fatalf("completion must replace the complete quantifier: %+v", completion)
				}
			}
		}
		if !found {
			t.Fatalf("missing completion for %s", name)
		}
	}
}
