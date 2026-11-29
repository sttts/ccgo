// Package interpreter evaluates checked ccgo terms using the typechecker's
// reduction kernel, both for editor requests and interactive sessions.
package interpreter

import (
	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/typecheck"
)

type Evaluation struct {
	Span   parser.Span
	Values []typecheck.Value
	Error  string
}

type Target struct {
	Span   parser.Span
	Status typecheck.Status
}

// Targets are the top-level terms and declarations executable from the editor.
func Targets(result *typecheck.Result) []Target {
	statuses := map[parser.Span]typecheck.Status{}
	for _, info := range result.Infos {
		statuses[info.Span] = info.Status
	}
	var targets []Target
	for _, item := range result.File.Items {
		switch item.(type) {
		case *parser.ImportDecl, *parser.Bad:
			continue
		}
		target := Target{Span: item.Range(), Status: typecheck.Blocked}
		if status, ok := statuses[target.Span]; ok {
			target.Status = status
		}
		targets = append(targets, target)
	}
	return targets
}

// Evaluate uses a complete selection, or the enclosing top-level item when the
// selection is empty. Selecting a subexpression retains its lexical context.
func Evaluate(result *typecheck.Result, start, end int) Evaluation {
	var selected parser.Span
	if start == end {
		for _, target := range Targets(result) {
			if target.Span.Start.Offset <= start && start <= target.Span.End.Offset {
				selected = target.Span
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
	if !selected.Start.IsValid() {
		return Evaluation{Error: "Place the cursor in a term or declaration, or select a complete expression."}
	}
	values, err := result.Evaluate(selected)
	evaluation := Evaluation{Span: selected, Values: values}
	if err != nil {
		evaluation.Error = err.Error()
	}
	return evaluation
}
