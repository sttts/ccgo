package lsp

import (
	"encoding/json"
	"strings"
	"testing"
)

func TestEvaluateCurrentTermAndSelectedExpression(t *testing.T) {
	source := "func Identity(T Type, x T) T { return x }\r\nIdentity(40 + 2)\r\nvar text = \"😀\" + \" λ\"\r\n"
	s := open(t, source)
	doc := s.documents[testURI]
	offset := strings.Index(source, "Identity(40")
	value := resultOf[Evaluation](t, invoke(t, s, "ccgo/evaluate", params(doc.position(offset)), 2))
	if value.Error != "" || value.URI != testURI || value.Version != 1 || len(value.Values) != 1 || value.Values[0].Value != "42" || value.Values[0].Type != "int" || value.Range.Start != doc.position(offset) {
		t.Fatalf("incorrect evaluation: %+v", value)
	}
	start := strings.Index(source, " \"😀\"")
	end := strings.Index(source[start:], "\r\n") + start
	selection := params(Position{})
	selection["range"] = Range{Start: doc.position(start), End: doc.position(end)}
	value = resultOf[Evaluation](t, invoke(t, s, "ccgo/evaluate", selection, 3))
	if value.Error != "" || value.Values[0].Value != `"😀 λ"` || value.Range.Start != doc.position(start+1) || value.Range.End != doc.position(end) {
		t.Fatalf("selection lost UTF-16 coordinates or whitespace trimming: %+v", value)
	}
	inspection := doc.inspect(0)
	if len(inspection.EvaluationTargets) != 3 || inspection.EvaluationTargets[1].Status != "checked" || len(doc.diagnostics()) != 0 {
		t.Fatalf("evaluation changed checking state: %+v", inspection)
	}
}

func TestEvaluateErrorsAreInlineResultsAndDoNotStopTheService(t *testing.T) {
	source := "var open int = ?\nvar dependent = open\nvar good = 42\n"
	s := open(t, source)
	doc := s.documents[testURI]
	for _, offset := range []int{strings.Index(source, "var open"), strings.Index(source, "var dependent")} {
		value := resultOf[Evaluation](t, invoke(t, s, "ccgo/evaluate", params(doc.position(offset)), 2))
		if value.Error == "" || len(value.Values) != 0 {
			t.Fatalf("unchecked term evaluated: %+v", value)
		}
	}
	value := resultOf[Evaluation](t, invoke(t, s, "ccgo/evaluate", params(doc.position(strings.Index(source, "var good"))), 3))
	if value.Error != "" || value.Values[0].Value != "42" {
		t.Fatalf("evaluation error stopped later independent terms: %+v", value)
	}
	invoke(t, s, "textDocument/didChange", map[string]any{"textDocument": map[string]any{"uri": testURI, "version": 2}, "contentChanges": []any{map[string]any{"text": "var good = 43"}}}, nil)
	response := invoke(t, s, "ccgo/evaluate", params(Position{}), 4)
	var failure rpcError
	json.Unmarshal(response[0]["error"], &failure)
	if failure.Code != -32801 {
		t.Fatalf("stale evaluation was not rejected: %+v", response)
	}
}

func TestInspectionReportsExactEvaluationAvailability(t *testing.T) {
	source := "package demo\n// comment\nvar answer = 40 + 2\n\nfunc F(x int) int { return x + ? }\n"
	s := open(t, source)
	doc := s.documents[testURI]
	for _, test := range []struct {
		offset int
		want   bool
	}{
		{strings.Index(source, "package"), false},
		{strings.Index(source, "comment"), false},
		{strings.Index(source, "var answer"), true},
		{strings.Index(source, "\n\n") + 1, false},
		{strings.Index(source, "func F"), false},
	} {
		inspection := resultOf[Inspection](t, invoke(t, s, "ccgo/inspect", params(doc.position(test.offset)), 2))
		if inspection.Evaluable != test.want {
			t.Fatalf("offset %d: evaluable=%v, want %v", test.offset, inspection.Evaluable, test.want)
		}
	}
	for _, test := range []struct {
		text string
		want bool
	}{
		{"40 + 2", true}, {"nswer", false}, {" ", false}, {"x + ?", false},
	} {
		start := strings.Index(source, test.text)
		selection := params(doc.position(start))
		selection["range"] = Range{Start: doc.position(start), End: doc.position(start + len(test.text))}
		inspection := resultOf[Inspection](t, invoke(t, s, "ccgo/inspect", selection, 3))
		if inspection.Evaluable != test.want {
			t.Fatalf("%q: evaluable=%v, want %v", test.text, inspection.Evaluable, test.want)
		}
	}
}
