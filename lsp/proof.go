package lsp

import "github.com/sttts/ccgo/typecheck"

// The smallest matching checkpoint wins inside nested term/tactic blocks.
func (d *document) proofState(offset int) *ProofState {
	best := d.proofCheckpoint(offset)
	if best == nil {
		return nil
	}
	phase, goals := "input", best.Before
	if offset >= best.Span.End.Offset && !best.Failed {
		phase, goals = "output", best.After
	}
	if best.Failed {
		phase = "failed"
	}
	state := &ProofState{URI: d.uri, Version: d.version, Phase: phase, Range: d.sourceRange(best.Span), Goals: []Goal{}}
	for _, g := range goals {
		state.Goals = append(state.Goals, Goal{ID: g.ID, Label: g.Label, Range: d.sourceRange(g.Span), Expected: g.Expected, Context: d.bindings(g.Context)})
	}
	return state
}

func (d *document) proofCheckpoint(offset int) *typecheck.ProofState {
	var best *typecheck.ProofState
	for i := range d.result.ProofStates {
		state := &d.result.ProofStates[i]
		if offset < state.Span.Start.Offset || offset >= state.Until {
			continue
		}
		if best == nil || state.Until-state.Span.Start.Offset < best.Until-best.Span.Start.Offset {
			best = state
		}
	}
	return best
}
