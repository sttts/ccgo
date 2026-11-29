package typecheck

import "testing"

func TestConstants(t *testing.T) {
	checked(t, `const A Type = int
const identity func(T Type, x T) T = by { intro(T, x); exact(x) }
type Pair struct { X A; Y string }
const pair Pair = Pair{X: identity(42), Y: "hello"}
func Swap(A, B Type, a A, b B) (B, A) { return b, a }
const text, number = Swap(pair.X, pair.Y)
func Next(x int) int {
    const saved = x
    var next = saved
    next++
    if true { next++ }
    return next
}
const result [Next(40) - 42]int = [0]int{}
const refined func(int) int = by {
    refine(func(x int) int { const saved = x; return ? })
    exact(saved)
}
var legacy = refined(42)
`)
}

func TestConstantsCannotBeAssigned(t *testing.T) {
	for _, assignment := range []string{"saved = 2", "saved += 1", "saved++", "saved, next := 2, 3"} {
		t.Run(assignment, func(t *testing.T) {
			result := Check("test.ccgo", []byte("func F() int { const saved = 1; "+assignment+"; return saved }\nconst later = 42"))
			if result.Status != Invalid || !hasCode(result, "assignment-target") || binding(t, result, "later").Status != Checked {
				t.Fatalf("constant assignment was not rejected independently: %+v", result.Diagnostics)
			}
		})
	}
	result := Check("test.ccgo", []byte(`const bad func(int) int = by {
    refine(func(x int) int { const saved = x; saved++; return saved })
}`))
	if result.Status != Invalid {
		t.Fatal("quoted tactic syntax lost the constant declaration")
	}
}

func TestConstantGoals(t *testing.T) {
	result := Check("test.ccgo", []byte("const unfinished int = ?\nconst dependent = unfinished\nconst later = 42"))
	if result.Status != Incomplete || len(result.Diagnostics) != 1 || !hasCode(result, "incomplete-dependency") || len(result.Goals) != 1 || result.Goals[0].Expected != "int" {
		t.Fatalf("constant goals: %+v, %+v", result.Diagnostics, result.Goals)
	}
	if binding(t, result, "unfinished").Status != Incomplete || binding(t, result, "dependent").Status == Checked || binding(t, result, "later").Status != Checked {
		t.Fatal("unfinished constants must not become checked values")
	}
}
