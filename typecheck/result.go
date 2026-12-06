package typecheck

import (
	"github.com/sttts/ccgo/parser"
)

type Status string

const (
	Checked    Status = "checked"
	Incomplete Status = "incomplete"
	Blocked    Status = "blocked"
	Invalid    Status = "invalid"
)

type Diagnostic struct {
	Span     parser.Span
	Code     string
	Message  string
	Severity string
	Related  []RelatedDiagnostic
	Action   string
}

type RelatedDiagnostic struct {
	Span    parser.Span
	Message string
	Code    string
	Action  string
}

type Binding struct {
	Name       string
	Type       string
	Status     Status
	TypeStatus Status
	Span       parser.Span
	Local      bool
	Imported   bool
	ImportPath string
}

type Import struct {
	Span     parser.Span
	PathSpan parser.Span
	Path     string
	Name     string
	Status   Status
	Bindings []Binding
	Files    []parser.Span
}

type Goal struct {
	ID       uint64
	Label    string
	Span     parser.Span
	Expected string
	Context  []Binding
}

type ProofState struct {
	Span          parser.Span
	Until         int
	Before, After []Goal
	Failed        bool
}

type Info struct {
	Span       parser.Span
	Type       string
	Status     Status
	Definition *parser.Span

	// ScopeOnly supplies cursor context without certifying the source text.
	ScopeOnly bool
	scope     *scope
	typ       term
	value     term
}

type Output struct {
	Span    parser.Span
	Command string
	Name    string
	Status  Status
}

type Result struct {
	File        *parser.File
	Status      Status
	Diagnostics []Diagnostic
	Goals       []Goal
	Infos       []Info
	Bindings    []Binding
	Imports     []Import
	ProofStates []ProofState
	Outputs     []Output
}

// At returns the smallest source information region containing a byte offset.
func (r *Result) At(offset int) *Info {
	var best *Info
	for i := range r.Infos {
		info := &r.Infos[i]
		if offset < info.Span.Start.Offset || offset >= info.Span.End.Offset {
			continue
		}
		if best == nil || info.Span.End.Offset-info.Span.Start.Offset < best.Span.End.Offset-best.Span.Start.Offset {
			best = info
		}
	}
	return best
}

// ContextAt builds the visible context lazily instead of copying it per node.
func (r *Result) ContextAt(offset int) []Binding {
	if info := r.At(offset); info != nil {
		return context(info.scope)
	}
	return nil
}

func combine(states ...Status) Status {
	result := Checked
	for _, state := range states {
		if state == Invalid {
			return Invalid
		}
		if state == Blocked || state == Incomplete && result == Checked {
			result = state
		}
	}
	return result
}
