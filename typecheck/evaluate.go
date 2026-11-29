package typecheck

import (
	"fmt"

	"github.com/sttts/ccgo/core"
	"github.com/sttts/ccgo/parser"
	"slices"
)

// Value is the normal form of a checked expression or declaration binding.
type Value struct {
	Name  string `json:"name,omitempty"`
	Value string `json:"value"`
	Type  string `json:"type"`
}

// Evaluate reduces a complete source expression or declaration in its checked
// lexical context. Errors elsewhere in the document do not prevent evaluation.
func (r *Result) Evaluate(span parser.Span) ([]Value, error) {
	var selected *Info
	for i := range r.Infos {
		info := &r.Infos[i]
		if info.Span == span && (selected == nil || info.value != nil) {
			selected = info
		}
	}
	if selected == nil {
		return nil, fmt.Errorf("select a complete expression or declaration")
	}
	for _, diagnostic := range r.Diagnostics {
		if diagnostic.Severity == "error" && diagnostic.Span.Start.Filename == span.Start.Filename && diagnostic.Span.Start.Offset <= span.End.Offset && diagnostic.Span.End.Offset >= span.Start.Offset {
			return nil, fmt.Errorf("cannot evaluate: %s", diagnostic.Message)
		}
	}
	if selected.Status != Checked {
		return nil, fmt.Errorf("cannot evaluate an %s term; complete its goals and fix its dependencies first", selected.Status)
	}
	var names []*parser.Ident
	for _, item := range r.File.Items {
		if item.Range() != span {
			continue
		}
		switch item := item.(type) {
		case *parser.VarDecl:
			names = item.Names
		case *parser.TypeDecl:
			names = []*parser.Ident{item.Name}
		case *parser.FuncDecl:
			if name, ok := item.Name.(*parser.Ident); ok {
				names = []*parser.Ident{name}
			}
		}
	}
	format := func(name string, value, typ term) (Value, error) {
		if value == nil || uncertain(value) || uncertain(typ) {
			return Value{}, fmt.Errorf("cannot evaluate a term with unresolved values or types")
		}
		k := &kernel{Remaining: conversionBudget}
		closed, context := sourceCore(value, selected.scope)
		closedType, _ := sourceCore(typ, selected.scope)
		evaluated, err := core.Evaluate(closed, closedType, context, 10000000)
		if err != nil {
			return Value{}, err
		}
		for entry := selected.scope; entry != nil; entry = entry.parent {
			if entry.symbol.definition != nil {
				if k.Definitions == nil {
					k.Definitions = map[uint64]term{}
				}
				k.Definitions[entry.symbol.ID] = entry.symbol.definition
			}
		}
		result := Value{Name: name, Value: evaluated, Type: k.Format(typ, 0)}
		if k.Exhausted {
			return Value{}, fmt.Errorf("evaluation exceeded the reduction budget")
		}
		return result, nil
	}
	if len(names) == 0 {
		value, err := format("", selected.value, selected.typ)
		if err != nil {
			return nil, err
		}
		return []Value{value}, nil
	}
	var values []Value
	for _, name := range names {
		if name.Name == "_" {
			continue
		}
		binding := (environment{head: selected.scope}).lookup(name.Name)
		if binding == nil || binding.status != Checked || binding.typeState != Checked {
			return nil, fmt.Errorf("%s has no checked value", name.Name)
		}
		value, err := format(name.Name, binding.value, binding.Type)
		if err != nil {
			return nil, err
		}
		values = append(values, value)
	}
	return values, nil
}

// The source context supplies immutable local versions, including shadowed ones.
func sourceCore(value term, head *scope) (term, []core.Parameter) {
	var entries []*symbol
	for entry := head; entry != nil; entry = entry.parent {
		entries = append(entries, entry.symbol)
	}
	slices.Reverse(entries)
	seen := map[uint64]bool{}
	var bindings []*core.Let
	var context []core.Parameter
	for _, symbol := range entries {
		if symbol.frame == 0 || symbol.active || seen[symbol.ID] || symbol.status != Checked {
			continue
		}
		seen[symbol.ID] = true
		if symbol.definition != nil {
			bindings = append(bindings, &core.Let{Binding: symbol.variable, Value: symbol.definition})
		} else if variable, ok := symbol.value.(variable); ok && variable.ID == symbol.ID {
			context = append(context, symbol.variable)
		}
	}
	return wrapLets(bindings, value), context
}
