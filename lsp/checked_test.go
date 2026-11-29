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
	if !slices.Equal(inspection.CheckedLines, []int{0, 1, 5, 8, 12}) {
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
	want := []Range{{Start: Position{}, End: Position{Line: 0, Character: 5}}, {Start: Position{Line: 1}, End: Position{Line: 1, Character: 32}}}
	if regions := doc.checkedRanges(); len(regions) < 2 || !slices.Equal(regions[:2], want) {
		t.Fatalf("checked regions lost UTF-16 coordinates: %+v, want first %+v", regions, want)
	}
	if !slices.Equal(doc.checkedLines, []int{0, 1, 3}) {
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

func TestCheckedParametersAndTriviaExcludeUnfinishedFunctionSyntax(t *testing.T) {
	const source = `package demo
type Implies(P, Q Prop) func(P) Q

// Exercise: the comment is complete, including this ?.
func ComposePractice(P, Q, R Prop, pq Implies(P, Q), qr Implies(Q, R), p P) R {

    // A comment inside the unfinished body is also complete.
    return ?
}

// The following definition checks independently.
var later int = 42
`
	doc := checkDocument(testURI, source, 1)
	if len(doc.result.Goals) != 1 || len(doc.result.Diagnostics) != 0 {
		t.Fatalf("unexpected test program result: %+v", doc.result)
	}
	parameters := "P, Q, R Prop, pq Implies(P, Q), qr Implies(Q, R), p P"
	for _, text := range []string{parameters, "// Exercise: the comment is complete, including this ?.", "// A comment inside the unfinished body is also complete."} {
		start := strings.Index(source, text)
		for offset := start; offset < start+len(text); offset++ {
			if !checkedAt(doc, offset) {
				t.Fatalf("completed text %q is missing green at byte %d", text, offset-start)
			}
		}
	}
	for _, text := range []string{"func ComposePractice(", "{", "    return ?", "}"} {
		start := strings.Index(source, text)
		for offset := start; offset < start+len(text); offset++ {
			if checkedAt(doc, offset) {
				t.Fatalf("unfinished syntax %q is green at byte %d", text, offset-start)
			}
		}
	}
	if !checkedAt(doc, strings.Index(source, ") R {")+2) {
		t.Fatal("the completed result type must remain green")
	}
	if !slices.Equal(doc.checkedLines, []int{0, 1, 2, 3, 5, 6, 9, 10, 11, 12}) {
		t.Fatalf("incorrect checked code, comments or blank lines: %v", doc.checkedLines)
	}
	inspection := doc.inspect(strings.Index(source, "    return"))
	if len(inspection.Context) != 7 || inspection.Context[len(inspection.Context)-1].Name != "p" {
		t.Fatalf("removing context-only shading lost the local context: %+v", inspection.Context)
	}
}

func TestClosedStatementAfterLocalGoalRemainsVerified(t *testing.T) {
	const source = "func Partial() int {\n    var unfinished int = ?\n    return 42\n}\n"
	doc := checkDocument(testURI, source, 1)
	if !checkedAt(doc, strings.Index(source, "return")) || checkedAt(doc, strings.Index(source, "{")) {
		t.Fatal("the completed return must be verified without completing its enclosing body")
	}
	if !slices.Contains(doc.checkedLines, 2) {
		t.Fatal("a closed statement after an unused local goal must get full-line shading")
	}
}

func TestWrappedClosedParametersHaveCompleteLines(t *testing.T) {
	const source = "func Partial(\n    A Type,\n    value A,\n) A {\n    return ?\n}\n"
	doc := checkDocument(testURI, source, 1)
	doc.checkedRanges()
	if !slices.Equal(doc.checkedLines, []int{1, 2, 6}) {
		t.Fatalf("completed parameter lines must include their separators: %v", doc.checkedLines)
	}
}
