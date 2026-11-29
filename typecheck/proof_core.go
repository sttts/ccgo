package typecheck

import (
	"slices"

	"github.com/sttts/ccgo/core"
)

type goalReference = core.GoalReference

var termChildren = core.Children

func goalRef(g *proofGoal) *goalReference { return &goalReference{Goal: g.GoalDeclaration} }
func (s *proofSession) lookupGoal(declaration *core.GoalDeclaration) *proofGoal {
	for _, g := range s.goals {
		if g.GoalDeclaration == declaration {
			return g
		}
	}
	return nil
}

func goalContext(env environment) []parameter {
	var context []parameter
	seen := map[uint64]bool{}
	for e := env.head; e != nil; e = e.parent {
		s := e.symbol
		if s.prelude || s.active || s.pkg != nil || s.tactic != nil || seen[s.ID] {
			continue
		}
		if v, ok := s.value.(variable); ok && v.ID == s.ID {
			context = append(context, s.variable)
			seen[s.ID] = true
		}
	}
	slices.Reverse(context)
	return context
}

// Close the recorded context in source order. Interleaved lets and parameters
// are preserved, so the independent kernel sees the same dependent telescope.
func (c *checker) verifyProof(value, typ term, env environment) error {
	seen := map[uint64]bool{}
	for e := env.head; e != nil; e = e.parent {
		s := e.symbol
		if s.frame == 0 || s.prelude || s.active || s.status != Checked || seen[s.ID] {
			continue
		}
		seen[s.ID] = true
		if s.definition != nil {
			value = &core.Let{Binding: s.variable, Value: s.definition, Body: value}
			typ = &core.Let{Binding: s.variable, Value: s.definition, Body: typ}
		} else if v, ok := s.value.(variable); ok && v.ID == s.ID {
			signature := c.k.FunctionType([]parameter{s.variable}, typ)
			value = &functionValue{Type: signature, Body: value}
			typ = signature
		}
	}
	return core.Verify(value, typ)
}
