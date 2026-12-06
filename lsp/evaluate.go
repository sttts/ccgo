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
	Command string            `json:"command,omitempty"`
}

type EvaluationTarget struct {
	Range     Range  `json:"range"`
	Status    string `json:"status"`
	Evaluable bool   `json:"evaluable"`
}

func (d *document) evaluationOffsets(start, end int) (int, int) {
	if start != end {
		selection := d.text[start:end]
		left := strings.TrimLeftFunc(selection, unicode.IsSpace)
		start += len(selection) - len(left)
		end = start + len(strings.TrimRightFunc(left, unicode.IsSpace))
	}
	return start, end
}

func (d *document) canEvaluate(start, end int) bool {
	selected := start != end
	start, end = d.evaluationOffsets(start, end)
	return (!selected || start != end) && interpreter.CanEvaluate(d.result, start, end)
}

func (d *document) evaluate(start, end int) Evaluation {
	selected := start != end
	start, end = d.evaluationOffsets(start, end)
	if selected && start == end {
		return Evaluation{URI: d.uri, Version: d.version, Range: Range{Start: d.position(start), End: d.position(end)}, Values: []typecheck.Value{}, Error: "Select a complete expression."}
	}
	value := interpreter.Evaluate(d.result, start, end)
	return d.formatEvaluation(value, Range{Start: d.position(start), End: d.position(end)})
}

func (d *document) formatEvaluation(value interpreter.Evaluation, fallback Range) Evaluation {
	for i := range value.Values {
		if value.Command == "extract" {
			value.Values[i].FormattedValue = value.Values[i].Value
		} else {
			value.Values[i].FormattedValue = interpreter.Format(value.Values[i].Value)
		}
		value.Values[i].FormattedType = interpreter.Format(value.Values[i].Type)
	}
	result := Evaluation{URI: d.uri, Version: d.version, Values: value.Values, Error: value.Error, Range: fallback, Command: value.Command}
	if value.Span.Start.IsValid() {
		result.Range = d.sourceRange(value.Span)
	}
	if result.Values == nil {
		result.Values = []typecheck.Value{}
	}
	return result
}

func (d *document) outputResults() []Evaluation {
	if d.outputs == nil {
		d.outputs = []Evaluation{}
		for _, value := range interpreter.Outputs(d.result) {
			d.outputs = append(d.outputs, d.formatEvaluation(value, d.sourceRange(value.Span)))
		}
	}
	return d.outputs
}

func (d *document) evaluationTargets() []EvaluationTarget {
	if d.evalTargets == nil {
		d.evalTargets = []EvaluationTarget{}
		for _, target := range interpreter.Targets(d.result) {
			d.evalTargets = append(d.evalTargets, EvaluationTarget{Range: d.sourceRange(target.Span), Status: string(target.Status), Evaluable: target.Evaluable})
		}
	}
	return d.evalTargets
}
