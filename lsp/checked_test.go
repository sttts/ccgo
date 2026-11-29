package lsp

import (
	"slices"
	"strings"
	"testing"
)

func checkedAt(d *document, offset int) bool {
	position := d.position(offset)
	for _, region := range d.checkedRanges() {
		afterStart := position.Line > region.Start.Line || position.Line == region.Start.Line && position.Character >= region.Start.Character
		beforeEnd := position.Line < region.End.Line || position.Line == region.End.Line && position.Character < region.End.Character
		if afterStart && beforeEnd {
			return true
		}
	}
	return false
}

func TestCheckedRegionsIncludeIndependentDefinitionsAndClosedBranches(t *testing.T) {
	source := `package demo
var good int = 42
var open int = ?
var wrong int = "bad"
var blocked int = open
var later int = good + 1
func Partial(b bool) int {
    switch b {
    case true: return 7
    case false: return ?
    }
}
`
	s := open(t, source)
	doc := s.documents[testURI]
	inspection := resultOf[Inspection](t, invoke(t, s, "ccgo/inspect", params(Position{}), 2))
	if len(inspection.CheckedRanges) == 0 {
		t.Fatal("inspection did not expose verified regions")
	}
	if !slices.Equal(inspection.CheckedLines, []int{0, 1, 5, 8}) {
		t.Fatalf("incorrect complete lines around holes and errors: %v", inspection.CheckedLines)
	}
	for _, item := range []struct {
		text string
		want bool
	}{
		{"package demo", true}, {"var good", true}, {"42", true}, {"var open", false}, {"?", false},
		{"var wrong", false}, {`"bad"`, false}, {"var blocked", false},
		{"var later", true}, {"Partial", false}, {"return 7", true}, {"return ?", false},
	} {
		if got := checkedAt(doc, strings.Index(source, item.text)); got != item.want {
			t.Errorf("verified %q = %v, want %v; regions: %+v", item.text, got, item.want, inspection.CheckedRanges)
		}
	}
	if checkedAt(doc, strings.Index(source, "= open")+2) {
		t.Fatal("a use of an unfinished definition was marked verified")
	}
	for i, region := range inspection.CheckedRanges {
		start, _ := doc.offset(region.Start)
		end, _ := doc.offset(region.End)
		if start >= end {
			t.Fatalf("empty checked region: %+v", region)
		}
		if i > 0 {
			previous, _ := doc.offset(inspection.CheckedRanges[i-1].End)
			if previous >= start {
				t.Fatal("verified regions are not disjoint and sorted")
			}
		}
	}
}

func TestCheckedRegionsExcludeRecoveredSyntaxAndUseUTF16(t *testing.T) {
	doc := checkDocument(testURI, "// 😀\r\nvar λ = \"😀\" // a completed line\r\nvar rest int = ?\r\n", 1)
	want := Range{Start: Position{Line: 1}, End: Position{Line: 1, Character: 12}}
	if regions := doc.checkedRanges(); len(regions) == 0 || regions[0] != want {
		t.Fatalf("checked region lost UTF-16 coordinates: %+v, want first %+v", regions, want)
	}
	if !slices.Equal(doc.checkedLines, []int{1}) {
		t.Fatalf("a trailing comment prevented a complete line from being checked: %v", doc.checkedLines)
	}
	broken := checkDocument(testURI, "func Broken() int { return 1", 1)
	if len(broken.diagnostics()) == 0 || checkedAt(broken, 0) {
		t.Fatal("a recovered function with missing syntax was marked fully verified")
	}
	comment := checkDocument(testURI, "var good = 42 /* unfinished", 1)
	if !checkedAt(comment, 0) || len(comment.checkedLines) != 0 {
		t.Fatal("a syntax error in a comment must prevent whole-line verification without hiding the completed term")
	}
	separated := checkDocument(testURI, "var a = 1; var b = 2 // complete", 1)
	separated.checkedRanges()
	if !slices.Equal(separated.checkedLines, []int{0}) {
		t.Fatal("separators between completed declarations must not prevent whole-line verification")
	}
}
