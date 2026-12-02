// Package interpreter evaluates checked ccgo terms using the independently checked
// functional core, both for editor requests and interactive sessions.
package interpreter

import (
	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/typecheck"
)

type Evaluation struct {
	Span    parser.Span
	Values  []typecheck.Value
	Error   string
	Command string
}

type Target struct {
	Span      parser.Span
	Status    typecheck.Status
	Evaluable bool
}

// Targets include top-level items and output commands in nested lexical scopes.
func Targets(result *typecheck.Result) []Target {
	statuses := map[parser.Span]typecheck.Status{}
	for _, info := range result.Infos {
		statuses[info.Span] = info.Status
	}
	var targets []Target
	seen := map[parser.Span]bool{}
	for _, item := range result.File.Items {
		switch item.(type) {
		case *parser.ImportDecl, *parser.Bad:
			continue
		}
		target := Target{Span: item.Range(), Status: typecheck.Blocked}
		if status, ok := statuses[target.Span]; ok {
			target.Status = status
		}
		target.Evaluable = target.Status == typecheck.Checked && result.CanEvaluate(target.Span)
		targets = append(targets, target)
		seen[target.Span] = true
	}
	for _, output := range result.Outputs {
		if seen[output.Span] {
			continue
		}
		targets = append(targets, Target{Span: output.Span, Status: output.Status, Evaluable: result.CanEvaluate(output.Span)})
	}
	return targets
}

// Outputs execute explicit source commands once in their checked lexical scopes.
func Outputs(result *typecheck.Result) []Evaluation {
	outputs := make([]Evaluation, 0, len(result.Outputs))
	for _, command := range result.Outputs {
		values, err := result.Evaluate(command.Span)
		output := Evaluation{Span: command.Span, Values: values, Command: command.Command}
		if err != nil {
			output.Error = err.Error()
		}
		outputs = append(outputs, output)
	}
	return outputs
}

// Evaluate uses a complete selection, or the enclosing top-level item when the
// selection is empty. Selecting a subexpression retains its lexical context.
func Evaluate(result *typecheck.Result, start, end int) Evaluation {
	selected := evaluationSpan(result, start, end)
	if !selected.Start.IsValid() {
		return Evaluation{Error: "Place the cursor in a term or declaration, or select a complete expression."}
	}
	values, err := result.Evaluate(selected)
	evaluation := Evaluation{Span: selected, Values: values}
	for _, command := range result.Outputs {
		if command.Span == selected {
			evaluation.Command = command.Command
			break
		}
	}
	if err != nil {
		evaluation.Error = err.Error()
	}
	return evaluation
}

// CanEvaluate reports availability for the exact same cursor or selection target.
func CanEvaluate(result *typecheck.Result, start, end int) bool {
	selected := evaluationSpan(result, start, end)
	return selected.Start.IsValid() && result.CanEvaluate(selected)
}

func evaluationSpan(result *typecheck.Result, start, end int) parser.Span {
	var selected parser.Span
	if start == end {
		for _, comment := range result.File.Comments {
			if comment.Start.Offset <= start && start < comment.End.Offset {
				return selected
			}
		}
		for _, output := range result.Outputs {
			if output.Span.Start.Offset <= start && start <= output.Span.End.Offset &&
				(!selected.Start.IsValid() || output.Span.End.Offset-output.Span.Start.Offset < selected.End.Offset-selected.Start.Offset) {
				selected = output.Span
			}
		}
		if selected.Start.IsValid() {
			return selected
		}
		for _, item := range result.File.Items {
			if item.Range().Start.Offset <= start && start <= item.Range().End.Offset {
				selected = item.Range()
				break
			}
		}
	} else {
		for _, info := range result.Infos {
			if info.Span.Start.Offset == start && info.Span.End.Offset == end {
				selected = info.Span
				break
			}
		}
	}
	return selected
}
