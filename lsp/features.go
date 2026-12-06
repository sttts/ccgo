package lsp

import (
	"fmt"
	"slices"
	"strings"

	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/typecheck"
)

func (d *document) hover(offset int) any {
	if imported := d.importAt(offset); imported != nil {
		message := "Package " + imported.Path + " is fully checked."
		for _, diagnostic := range d.result.Diagnostics {
			if diagnostic.Span == imported.Span {
				message = diagnostic.Message
				break
			}
		}
		if len(imported.Files) > 0 {
			message += "\n\nGo to Definition (F12) opens the imported source file."
		}
		return map[string]any{"range": d.sourceRange(imported.PathSpan), "contents": map[string]any{"kind": "plaintext", "value": message}}
	}
	inspection := d.inspect(offset)
	if inspection.Selection == nil || d.ignored(offset) {
		return nil
	}
	value := "```ccgo\n" + inspection.Selection.Type + "\n```"
	if inspection.Selection.Goal {
		value = "**Open goal**\n\n" + value
	}
	if len(inspection.Context) > 0 {
		value += "\n\nContext\n```ccgo\n"
		for _, binding := range inspection.Context {
			value += binding.Name + " " + binding.Type + "\n"
		}
		value += "```"
	}
	return map[string]any{"range": inspection.Selection.Range, "contents": map[string]any{"kind": "markdown", "value": value}}
}

func (d *document) definition(offset int) []Location {
	result := []Location{}
	if imported := d.importAt(offset); imported != nil && len(imported.Files) > 0 {
		return append(result, d.location(imported.Files[0]))
	}
	word, start, end := d.word(offset)
	if word == "" || d.ignored(offset) {
		return result
	}
	identifier := false
	for _, info := range d.result.Infos {
		if info.Span.Start.Offset == start && info.Span.End.Offset == end {
			if info.Definition != nil {
				return append(result, d.location(*info.Definition))
			}
			identifier = true
			break
		}
	}
	if !identifier {
		return result
	}
	for _, binding := range d.context(start) {
		if binding.Name == word {
			return append(result, d.location(binding.Span))
		}
	}
	return result
}

func (d *document) importAt(offset int) *typecheck.Import {
	for i := range d.result.Imports {
		imported := &d.result.Imports[i]
		if imported.PathSpan.Start.Offset <= offset && offset < imported.PathSpan.End.Offset {
			return imported
		}
	}
	return nil
}

func (d *document) completions(offset int) []Completion {
	result := []Completion{}
	if d.ignored(offset) {
		return result
	}
	_, start, end := d.word(offset)
	question := false
	if start > 0 && d.text[start-1] == '?' {
		start--
		question = true
	} else if start == end && start < len(d.text) && d.text[start] == '?' {
		end++
		question = true
	}
	replace := Range{Start: d.position(start), End: d.position(end)}
	inspection := d.inspect(offset)
	expected := ""
	if inspection.Selection != nil && inspection.Selection.Goal {
		expected = inspection.Selection.Type
	}
	seen := make(map[string]bool)
	add := func(label, detail, text string, kind, format int) {
		if seen[label] {
			return
		}
		seen[label] = true
		priority := "1"
		if detail == expected {
			priority = "0"
		}
		item := Completion{Label: label, Kind: kind, Detail: detail, SortText: priority + label, InsertTextFormat: format}
		item.TextEdit.Range, item.TextEdit.NewText = replace, text
		if question {
			item.FilterText = "?" + label
		}
		result = append(result, item)
	}
	for _, binding := range inspection.Context {
		kind := 6
		if strings.HasPrefix(binding.Type, "func(") {
			kind = 3
		} else if strings.HasPrefix(binding.Type, "Type(") || binding.Type == "Prop" {
			kind = 7
		}
		add(binding.Name, binding.Type, binding.Name, kind, 1)
	}
	for _, builtin := range []struct{ name, typ string }{
		{"int", "Type(0)"}, {"string", "Type(0)"}, {"bool", "Type(0)"}, {"Prop", "Type(0)"},
		{"Type", "Type(1)"}, {"true", "bool"}, {"false", "bool"},
	} {
		add(builtin.name, builtin.typ, builtin.name, 14, 1)
	}
	if !question {
		checkpoint := d.proofCheckpoint(offset)
		info := d.result.At(offset)
		commandPosition := checkpoint != nil && (info == nil || info.Type == "tactic" || info.Span.Start.Offset < checkpoint.Span.Start.Offset || info.Span.End.Offset > checkpoint.Span.End.Offset)
		if commandPosition {
			for _, builtin := range []struct{ name, detail, insert string }{
				{"intro", "Lean Go · introduce one complete parameter list", "intro(${1:p})"},
				{"exact", "Lean Go · finish this goal", "exact(${1:?})"},
				{"refine", "Lean Go · construct with subgoals", "refine(${1:?})"},
				{"apply", "Lean Go · apply a full argument list", "apply(${1:f})"},
				{"have", "Lean Go · a local proof", "have(${1:q}, ${2:Q}, by {\n\t${3:?}\n})"},
				{"show", "Lean Go · a definitionally equal goal", "show(${1:T})"},
				{"assumption", "Lean Go · use a hypothesis", "assumption()"},
				{"first", "Lean Go · transactional alternatives", "first(by { ${1:assumption()} }, by { ${2:?} })"},
				{"try", "Lean Go · attempt with rollback", "try(by { ${1:assumption()} })"},
				{"allGoals", "Lean Go · visit current goals", "allGoals(by { ${1:assumption()} })"},
				{"focus", "Lean Go · select a unique goal label", "focus(\"${1:label}\", by { ${2:?} })"},
				{"fail", "Lean Go · fail this alternative", "fail(\"${1:reason}\")"},
			} {
				add(builtin.name, builtin.detail, builtin.insert, 3, 2)
			}
			for _, imported := range d.result.Imports {
				for _, b := range imported.Bindings {
					if b.Type == "tactic" {
						add(b.Name, "Lean Go · imported tactic", b.Name+"()", 3, 1)
					}
				}
			}
		}
		add("theorem", "Lean Go · a proof of a proposition", "theorem ${1:Identity}(P Prop) func(P) P by {\n\tintro(p)\n\texact(p)\n}", 15, 2)
		add("tactic", "Lean Go · define a tactic", "tactic ${1:Close}() {\n\tassumption()\n}", 15, 2)
		add("func", "Function declaration", "func ${1:Identity}(T Type, value T) T {\n\treturn ${2:?}\n}", 15, 2)
		add("const", "Immutable binding", "const ${1:value} ${2:int} = ${3:?}", 15, 2)
		add("var", "Variable binding; local variables can be assigned", "var ${1:value} ${2:int} = ${3:?}", 15, 2)
		add("type", "Transparent type", "type ${1:Endomorphism}(T Type) func(T) T", 15, 2)
		add("return", "Return a value", "return ${1:?}", 14, 2)
		add("term", "Show a value with unreduced function bodies", "term ${1:expression}", 14, 2)
		add("eval", "Show the normalized value and type", "eval ${1:expression}", 14, 2)
		add("extract", "Show proof-erased code without running it", "extract ${1:Name} = ${2:expression}", 14, 2)
	}
	slices.SortStableFunc(result, func(a, b Completion) int { return strings.Compare(a.SortText, b.SortText) })
	return result
}

func (d *document) symbols() []any {
	result := []any{}
	for _, item := range d.result.File.Items {
		var names []*parser.Ident
		kind := 13
		switch item := item.(type) {
		case *parser.VarDecl:
			names = item.Names
			if item.Constant {
				kind = 14
			}
		case *parser.TypeDecl:
			names, kind = []*parser.Ident{item.Name}, 26
		case *parser.FuncDecl:
			name, _ := item.Name.(*parser.Ident)
			names = []*parser.Ident{name}
			kind = 12
		case *parser.TacticDecl:
			names, kind = []*parser.Ident{item.Name}, 12
		}
		for _, name := range names {
			if name == nil || name.Name == "_" {
				continue
			}
			detail := ""
			for _, binding := range d.result.Bindings {
				if binding.Name == name.Name {
					detail = fmt.Sprintf("%s · %s", binding.Type, binding.Status)
					break
				}
			}
			result = append(result, map[string]any{"name": name.Name, "detail": detail, "kind": kind, "range": d.sourceRange(item.Range()), "selectionRange": d.sourceRange(name.Range())})
		}
	}
	return result
}
