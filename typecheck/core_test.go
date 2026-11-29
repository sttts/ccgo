package typecheck

import "testing"

func TestSubstitutionAvoidsCaptureAfterReusingDefinitions(t *testing.T) {
	k := &kernel{remaining: 10000}
	outer := variable{id: freshIdentity(), name: "x", typ: universe(1)}
	reused := variable{id: freshIdentity(), name: "T", typ: universe(1)}
	signature := &functionType{params: []parameter{reused}, result: universe(1), kind: universe(2)}
	lambda := &functionValue{typ: signature, body: outer}
	result := k.substitute(lambda, map[uint64]term{outer.id: reused}).(*functionValue)
	body := result.body.(variable)
	if body.id != reused.id || result.typ.params[0].id == reused.id {
		t.Fatal("a free variable became captured by a reused binder")
	}
	identity := &functionValue{typ: signature, body: reused}
	if k.equal(result, identity) {
		t.Fatal("capture changed a constant function into the identity")
	}
}

func TestMetasRespectScopeUniversesAndOccursCheck(t *testing.T) {
	for _, failure := range []string{"scope", "universe", "occurs"} {
		t.Run(failure, func(t *testing.T) {
			k := &kernel{remaining: 10000}
			m := &meta{id: freshIdentity(), typ: universe(1), allowed: map[uint64]bool{}}
			var candidate term
			switch failure {
			case "scope":
				candidate = variable{id: freshIdentity(), name: "local", typ: universe(1)}
			case "universe":
				candidate = universe(1)
			case "occurs":
				candidate = &functionType{result: m, kind: universe(1)}
			}
			if k.equal(m, candidate) || m.solution != nil {
				t.Fatalf("invalid %s inference was accepted", failure)
			}
		})
	}
}

func TestMetasAllowClosedDependentTypes(t *testing.T) {
	k := &kernel{remaining: 10000}
	typeParam := variable{id: freshIdentity(), name: "T", typ: universe(1)}
	valueParam := variable{id: freshIdentity(), name: "value", typ: typeParam}
	typ := &functionType{params: []parameter{typeParam, valueParam}, result: typeParam, kind: universe(2)}
	m := &meta{id: freshIdentity(), typ: universe(2), allowed: map[uint64]bool{}}
	if !k.equal(m, typ) || m.solution == nil {
		t.Fatal("inference rejected a closed polymorphic function type")
	}
}
