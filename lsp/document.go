package lsp

import (
	"net/url"
	"path"
	"sort"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"

	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/typecheck"
)

type document struct {
	uri          string
	version      int
	text         string
	lines        []int
	result       *typecheck.Result
	checkMillis  float64
	filename     string
	module       *typecheck.Module
	rootURI      string
	coordinates  map[string]*document
	checked      []Range
	checkedLines []int
	evalTargets  []EvaluationTarget
	outputs      []Evaluation
}

func checkDocument(uri, text string, version int) *document {
	doc := textDocument(uri, text, version)
	start := time.Now()
	doc.result = typecheck.Check(uri, []byte(text))
	doc.checkMillis = float64(time.Since(start).Microseconds()) / 1000
	return doc
}

func textDocument(uri, text string, version int) *document {
	doc := &document{uri: uri, filename: uri, text: text, version: version, lines: []int{0}}
	for i, char := range text {
		if char == '\n' {
			doc.lines = append(doc.lines, i+1)
		}
	}
	return doc
}

func (d *document) location(span parser.Span) Location {
	if span.Start.Filename == d.filename || span.Start.Filename == d.uri || d.module == nil {
		return Location{URI: d.uri, Range: d.sourceRange(span)}
	}
	if d.coordinates == nil {
		d.coordinates = map[string]*document{}
	}
	target := d.coordinates[span.Start.Filename]
	if target == nil {
		source, ok := d.module.Source(span.Start.Filename)
		if !ok {
			return Location{URI: d.uri, Range: d.sourceRange(span)}
		}
		u, _ := url.Parse(d.rootURI)
		u.Path = path.Join(u.Path, span.Start.Filename)
		u.RawPath = ""
		target = textDocument(u.String(), string(source), 0)
		d.coordinates[span.Start.Filename] = target
	}
	return Location{URI: target.uri, Range: target.sourceRange(span)}
}

func (d *document) lineEnd(line int) int {
	end := len(d.text)
	if line+1 < len(d.lines) {
		end = d.lines[line+1] - 1
	}
	if end > d.lines[line] && d.text[end-1] == '\r' {
		end--
	}
	return end
}

func (d *document) offset(pos Position) (int, error) {
	if pos.Line < 0 || pos.Line >= len(d.lines) || pos.Character < 0 {
		return 0, invalid("position is outside the document")
	}
	offset, units, end := d.lines[pos.Line], 0, d.lineEnd(pos.Line)
	for offset < end && units < pos.Character {
		r, size := utf8.DecodeRuneInString(d.text[offset:end])
		width := 1
		if r > 0xffff {
			width = 2
		}
		if units+width > pos.Character {
			return 0, invalid("position splits a UTF-16 surrogate pair")
		}
		offset, units = offset+size, units+width
	}
	return offset, nil
}

func (d *document) position(offset int) Position {
	offset = max(0, min(offset, len(d.text)))
	line := sort.Search(len(d.lines), func(i int) bool { return d.lines[i] > offset }) - 1
	end := min(offset, d.lineEnd(line))
	units := 0
	for _, r := range d.text[d.lines[line]:end] {
		units++
		if r > 0xffff {
			units++
		}
	}
	return Position{Line: line, Character: units}
}

func (d *document) sourceRange(span parser.Span) Range {
	return Range{Start: d.position(span.Start.Offset), End: d.position(span.End.Offset)}
}

func (d *document) bindings(bindings []typecheck.Binding) []Binding {
	result := make([]Binding, 0, len(bindings))
	for _, binding := range bindings {
		result = append(result, d.binding(binding))
	}
	return result
}

func (d *document) binding(binding typecheck.Binding) Binding {
	location := d.location(binding.Span)
	return Binding{Name: binding.Name, Type: binding.Type, Status: string(binding.Status), TypeStatus: string(binding.TypeStatus), Local: binding.Local, Range: location.Range, URI: location.URI}
}

// The cursor immediately after a hole still inspects that goal.
func (d *document) goalAt(offset int) *typecheck.Goal {
	for i := len(d.result.Goals) - 1; i >= 0; i-- {
		goal := &d.result.Goals[i]
		if offset >= goal.Span.Start.Offset && offset <= goal.Span.End.Offset {
			return goal
		}
	}
	return nil
}

func (d *document) context(offset int) []typecheck.Binding {
	if goal := d.goalAt(offset); goal != nil {
		return goal.Context
	}
	if state := d.proofCheckpoint(offset); state != nil {
		info := d.result.At(offset)
		if info == nil || info.Span.Start.Offset < state.Span.Start.Offset || info.Span.End.Offset > state.Span.End.Offset {
			goals := state.Before
			if offset >= state.Span.End.Offset && !state.Failed {
				goals = state.After
			}
			if len(goals) > 0 {
				return goals[0].Context
			}
			return nil
		}
	}
	if d.result.At(offset) != nil {
		return d.result.ContextAt(offset)
	}
	var result []typecheck.Binding
	for _, binding := range d.result.Bindings {
		if binding.Local {
			continue
		}
		if binding.Imported {
			for _, imported := range d.result.Imports {
				if imported.Path == binding.ImportPath && imported.Span.End.Offset <= offset {
					result = append(result, binding)
					break
				}
			}
			continue
		}
		if binding.Span.Start.Filename != d.filename {
			result = append(result, binding)
			continue
		}
		for _, item := range d.result.File.Items {
			if item.Range().Start.Offset <= binding.Span.Start.Offset && item.Range().End.Offset >= binding.Span.End.Offset && item.Range().End.Offset <= offset {
				result = append(result, binding)
				break
			}
		}
	}
	return result
}

func identifierRune(r rune) bool {
	return r == '_' || r == '∀' || r == '∃' || unicode.IsLetter(r) || unicode.IsDigit(r)
}

func (d *document) word(offset int) (string, int, int) {
	start, end := offset, offset
	for start > 0 {
		r, size := utf8.DecodeLastRuneInString(d.text[:start])
		if !identifierRune(r) {
			break
		}
		start -= size
	}
	for end < len(d.text) {
		r, size := utf8.DecodeRuneInString(d.text[end:])
		if !identifierRune(r) {
			break
		}
		end += size
	}
	return d.text[start:end], start, end
}

func (d *document) inspect(offset int) Inspection {
	regions := d.checkedRanges()
	inspection := Inspection{URI: d.uri, Version: d.version, Status: string(d.result.Status), Context: d.bindings(d.context(offset)), Goals: []Goal{}, CheckMillis: d.checkMillis, CheckedRanges: regions, CheckedLines: d.checkedLines}
	if info := d.result.At(offset); info != nil {
		inspection.Selection = &Selection{Range: d.sourceRange(info.Span), Type: info.Type, Status: string(info.Status)}
	}
	for _, goal := range d.result.Goals {
		context := d.bindings(goal.Context)
		inspection.Goals = append(inspection.Goals, Goal{Range: d.sourceRange(goal.Span), Expected: goal.Expected, Context: context})
	}
	if goal := d.goalAt(offset); goal != nil {
		inspection.Selection = &Selection{Range: d.sourceRange(goal.Span), Type: goal.Expected, Status: "incomplete", Goal: true}
	}
	for _, diagnostic := range d.result.Diagnostics {
		if diagnostic.Severity == "error" {
			inspection.Errors++
		}
		if diagnostic.Code == "incomplete-import" || diagnostic.Code == "incomplete-package" {
			inspection.PendingImports++
		}
	}
	inspection.ContextGroups = d.contextGroups(offset)
	inspection.EvaluationTargets = d.evaluationTargets()
	inspection.Outputs = d.outputResults()
	inspection.Evaluable = d.canEvaluate(offset, offset)
	inspection.ProofState = d.proofState(offset)
	return inspection
}

func (d *document) diagnostics() []Diagnostic {
	result := make([]Diagnostic, 0, len(d.result.Diagnostics)+len(d.result.Goals))
	for _, diagnostic := range d.result.Diagnostics {
		severity := 1
		if diagnostic.Severity == "information" {
			severity = 3
		}
		item := Diagnostic{Range: d.sourceRange(diagnostic.Span), Severity: severity, Code: diagnostic.Code, Source: "ccgo", Message: diagnostic.Message, Action: diagnostic.Action}
		for _, related := range diagnostic.Related {
			item.RelatedInformation = append(item.RelatedInformation, RelatedInformation{Location: d.location(related.Span), Message: related.Message, Code: related.Code, Action: related.Action})
		}
		result = append(result, item)
	}
	for _, goal := range d.result.Goals {
		result = append(result, Diagnostic{Range: d.sourceRange(goal.Span), Severity: 4, Code: "hole", Source: "ccgo", Message: "Open goal. Expected: " + goal.Expected})
	}
	return result
}

func (d *document) ignored(offset int) bool {
	for _, comment := range d.result.File.Comments {
		if offset >= comment.Start.Offset && offset < comment.End.Offset {
			return true
		}
	}
	if info := d.result.At(offset); info != nil && info.Span.Start.Offset < len(d.text) {
		return strings.ContainsRune("\"'`", rune(d.text[info.Span.Start.Offset]))
	}
	return false
}
