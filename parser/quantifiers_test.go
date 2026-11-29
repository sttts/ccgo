package parser

import (
	"strings"
	"testing"
)

func TestQuantifierNamesPreserveStatementBoundaries(t *testing.T) {
	for _, name := range []string{"∀", "∃"} {
		for _, gap := range []string{"\n", "\r\n", " /* ∀ x, ∃ y */\n"} {
			source := "type " + name + " int\nvar before = " + name + gap + "var after = 42\nvar final = " + name
			file := mustParse(t, source)
			if len(file.Items) != 4 {
				t.Fatalf("lost a statement boundary: %q", source)
			}
			for _, index := range []int{1, 3} {
				value := file.Items[index].(*VarDecl).Values[0].(*Ident)
				if value.Name != name || source[value.Start.Offset:value.End.Offset] != name {
					t.Fatalf("lost quantifier name or source range: %+v", value)
				}
			}
		}
	}

	// Symbols inside literals and comments remain source text, not tokens.
	file := mustParse(t, "var text = \"∀ ∃\" // ∀ x, ∃ y\n")
	if got := file.Items[0].(*VarDecl).Values[0].(*Literal).Text; got != `"∀ ∃"` {
		t.Fatalf("changed literal: %q", got)
	}
	if len(file.Comments) != 1 || !strings.Contains(file.Comments[0].Text, "∀ x, ∃ y") {
		t.Fatalf("changed comment: %+v", file.Comments)
	}

	// Quantifier names do not turn arbitrary mathematical symbols into names.
	if _, err := ParseExpr("test.ccgo", []byte("∧")); err == nil {
		t.Fatal("accepted an unsupported symbol")
	}
}
