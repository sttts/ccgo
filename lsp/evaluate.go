package lsp

import (
	"strings"
	"unicode"

	"github.com/sttts/ccgo/interpreter"
	"github.com/sttts/ccgo/typecheck"
)

type Evaluation struct {
	URI     string            `json:"uri"`
	Version int               `json:"version"`
	Range   Range             `json:"range"`
	Values  []typecheck.Value `json:"values"`
	Error   string            `json:"error,omitempty"`
}

type EvaluationTarget struct {
	Range  Range  `json:"range"`
	Status string `json:"status"`
}

func (d *document) evaluate(start, end int) Evaluation {
	if start != end {
		selection := d.text[start:end]
		left := strings.TrimLeftFunc(selection, unicode.IsSpace)
		start += len(selection) - len(left)
		end = start + len(strings.TrimRightFunc(left, unicode.IsSpace))
	}
	value := interpreter.Evaluate(d.result, start, end)
	result := Evaluation{URI: d.uri, Version: d.version, Values: value.Values, Error: value.Error, Range: Range{Start: d.position(start), End: d.position(end)}}
	if value.Span.Start.IsValid() {
		result.Range = d.sourceRange(value.Span)
	}
	if result.Values == nil {
		result.Values = []typecheck.Value{}
	}
	return result
}

func (d *document) evaluationTargets() []EvaluationTarget {
	if d.evalTargets == nil {
		d.evalTargets = []EvaluationTarget{}
		for _, target := range interpreter.Targets(d.result) {
			d.evalTargets = append(d.evalTargets, EvaluationTarget{Range: d.sourceRange(target.Span), Status: string(target.Status)})
		}
	}
	return d.evalTargets
}
