package typecheck

import (
	"testing"
)

func TestSubstitutionAvoidsCaptureAfterReusingDefinitions(t *testing.T) {
	k := &kernel{Remaining: 10000}
	outer := variable{ID: freshIdentity(), Name: "x", Type: universe(1)}
	reused := variable{ID: freshIdentity(), Name: "T", Type: universe(1)}
	signature := &functionType{Params: []parameter{reused}, Result: universe(1), Kind: universe(2)}
	lambda := &functionValue{Type: signature, Body: outer}
	result := k.Substitute(lambda, map[uint64]term{outer.ID: reused}).(*functionValue)
	body := result.Body.(variable)
	if body.ID != reused.ID || result.Type.Params[0].ID == reused.ID {
		t.Fatal("a free variable became captured by a reused binder")
	}
	identity := &functionValue{Type: signature, Body: reused}
	if k.Equal(result, identity) {
		t.Fatal("capture changed a constant function into the identity")
	}
}

func TestMetasRespectScopeUniversesAndOccursCheck(t *testing.T) {
	for _, failure := range []string{"scope", "universe", "occurs"} {
		t.Run(failure, func(t *testing.T) {
			k := &kernel{Remaining: 10000}
			m := &meta{ID: freshIdentity(), Type: universe(1), Allowed: map[uint64]bool{}}
			var candidate term
			switch failure {
			case "scope":
				candidate = variable{ID: freshIdentity(), Name: "local", Type: universe(1)}
			case "universe":
				candidate = universe(1)
			case "occurs":
				candidate = &functionType{Result: m, Kind: universe(1)}
			}
			if k.Equal(m, candidate) || m.Solution != nil {
				t.Fatalf("invalid %s inference was accepted", failure)
			}
		})
	}
}

func TestMetasAllowClosedDependentTypes(t *testing.T) {
	k := &kernel{Remaining: 10000}
	typeParam := variable{ID: freshIdentity(), Name: "T", Type: universe(1)}
	valueParam := variable{ID: freshIdentity(), Name: "value", Type: typeParam}
	typ := &functionType{Params: []parameter{typeParam, valueParam}, Result: typeParam, Kind: universe(2)}
	m := &meta{ID: freshIdentity(), Type: universe(2), Allowed: map[uint64]bool{}}
	if !k.Equal(m, typ) || m.Solution == nil {
		t.Fatal("inference rejected a closed polymorphic function type")
	}
}
