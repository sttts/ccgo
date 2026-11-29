package typecheck

import (
	"slices"

	"github.com/sttts/ccgo/parser"
)

type symbol struct {
	variable
	key        string
	value      term
	definition term
	status     Status
	typeState  Status
	span       parser.Span
	frame      uint64
	prelude    bool
	active     bool
	imported   bool
	importPath string
	pkg        *checkedPackage
	tactic     *tacticDefinition
	intrinsic  bool
	obligation term
	slot       uint64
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
		if entry.symbol.lookupName() == name {
			return entry.symbol
		}
	}
	return nil
}

func (e environment) current(name string) bool {
	for entry := e.head; entry != nil; entry = entry.parent {
		if entry.symbol.frame == e.frame && entry.symbol.lookupName() == name {
			return true
		}
	}
	return false
}

func (s *symbol) lookupName() string {
	if s.key != "" {
		return s.key
	}
	return s.Name
}
func (e environment) currentDisplay(name string) bool {
	for entry := e.head; entry != nil; entry = entry.parent {
		if entry.symbol.frame == e.frame && entry.symbol.Name == name {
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
		if seen[symbol.Name] || symbol.Name == "" || symbol.Name == "_" {
			continue
		}
		seen[symbol.Name] = true
		if symbol.prelude || symbol.active {
			continue
		}
		result = append(result, symbolBinding(symbol))
	}
	slices.Reverse(result)
	return result
}

func symbolBinding(symbol *symbol) Binding {
	state := symbol.status
	if symbol.obligation != nil && uncertain(symbol.obligation) {
		state = combine(state, Incomplete)
	}
	return Binding{Name: symbol.Name, Type: display(symbol.Type), Status: state, TypeStatus: symbol.typeState, Span: symbol.span, Local: symbol.frame != 0, Imported: symbol.imported, ImportPath: symbol.importPath}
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
		updated.Type = c.k.Substitute(updated.Type, replacements)
		if updated.ID == id {
			updated.value = value
		} else if definition := c.k.Definitions[updated.ID]; definition != nil {
			updated.value = c.k.Substitute(definition, replacements)
			replacements[updated.ID] = updated.value
		} else if updated.value != nil {
			updated.value = c.k.Substitute(updated.value, replacements)
		}
		result = result.add(&updated)
	}
	return result
}

func (e environment) allowed() map[uint64]bool {
	result := make(map[uint64]bool)
	for entry := e.head; entry != nil; entry = entry.parent {
		result[entry.symbol.ID] = true
	}
	return result
}
