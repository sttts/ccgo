package typecheck

import (
	"slices"

	"github.com/sttts/ccgo/parser"
)

type symbol struct {
	variable
	value      term
	status     Status
	typeState  Status
	span       parser.Span
	frame      uint64
	prelude    bool
	active     bool
	imported   bool
	importPath string
	pkg        *checkedPackage
	smaller    map[uint64]bool
}

// Scopes and symbols are immutable once published to an expression's context.
type scope struct {
	parent *scope
	symbol *symbol
}

type environment struct {
	head  *scope
	frame uint64
}

func (e environment) add(symbol *symbol) environment {
	return environment{head: &scope{parent: e.head, symbol: symbol}, frame: e.frame}
}

func (e environment) lookup(name string) *symbol {
	for entry := e.head; entry != nil; entry = entry.parent {
		if entry.symbol.name == name {
			return entry.symbol
		}
	}
	return nil
}

func (e environment) current(name string) bool {
	for entry := e.head; entry != nil; entry = entry.parent {
		if entry.symbol.frame == e.frame && entry.symbol.name == name {
			return true
		}
	}
	return false
}

func context(head *scope) []Binding {
	var result []Binding
	seen := make(map[string]bool)
	for entry := head; entry != nil; entry = entry.parent {
		symbol := entry.symbol
		if seen[symbol.name] || symbol.name == "" || symbol.name == "_" {
			continue
		}
		seen[symbol.name] = true
		if symbol.prelude || symbol.active {
			continue
		}
		result = append(result, symbolBinding(symbol))
	}
	slices.Reverse(result)
	return result
}

func symbolBinding(symbol *symbol) Binding {
	return Binding{Name: symbol.name, Type: display(symbol.typ), Status: symbol.status, TypeStatus: symbol.typeState, Span: symbol.span, Local: symbol.frame != 0, Imported: symbol.imported, ImportPath: symbol.importPath}
}

func (c *checker) refine(env environment, id uint64, value term) environment {
	var entries []*symbol
	for entry := env.head; entry != nil; entry = entry.parent {
		entries = append(entries, entry.symbol)
	}
	result := environment{frame: env.frame}
	replacements := map[uint64]term{id: value}
	for i := len(entries) - 1; i >= 0; i-- {
		updated := *entries[i]
		updated.typ = c.k.substitute(updated.typ, replacements)
		if updated.id == id {
			updated.value = value
		} else if updated.value != nil {
			updated.value = c.k.substitute(updated.value, replacements)
		}
		result = result.add(&updated)
	}
	return result
}

func (e environment) allowed() map[uint64]bool {
	result := make(map[uint64]bool)
	for entry := e.head; entry != nil; entry = entry.parent {
		result[entry.symbol.id] = true
	}
	return result
}
