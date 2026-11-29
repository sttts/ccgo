package typecheck

import "testing"

func TestStructuralLoopsCarryState(t *testing.T) {
	checked(t, naturalNumbers+`func Count(rest Nat) int {
 var total=0
 for {
  switch rest {case Nat{Zero:_}:return total;case Nat{Succ:k}:rest=k;total++}
 }
}
var count [Count(two)-2]int=[0]int{}
func Continue(rest Nat) int {
 var total=0
 for {
  switch rest {case Nat{Zero:_}:return total;case Nat{Succ:k}:rest=k;total++;continue}
 }
}
var continued [Continue(two)-2]int=[0]int{}
func Stop() int {var x=0;for {x=42;break};return x}
var stopped [Stop()-42]int=[0]int{}
func Never() int {var x=42;for false {x=0};return x}
var never [Never()-42]int=[0]int{}
`)
}
func TestLoopsRejectMissingDescentAndStateTypeChanges(t *testing.T) {
	for _, source := range []string{
		`func Bad() int {for {}}`,
		`func Bad() int {for i:=0;i<10;i++ {};return 0}`,
		naturalNumbers + `func Bad(n Nat) int {for {switch n {case Nat{Zero:_}:return 0;case Nat{Succ:k}:n=n}}}`,
		naturalNumbers + `func Bad(n Nat) int {for {switch n {case Nat{Zero:_}:return 0;case Nat{Succ:k}:n=Nat{Succ:n}}}}`,
		naturalNumbers + `func Bad(n Nat) int {for {switch n {case Nat{Zero:_}:return 0;case Nat{Succ:k}:n="bad"}}}`,
	} {
		result := Check("loop.ccgo", []byte(source+"\nvar later=42"))
		if result.Status != Invalid || binding(t, result, "later").Status != Checked {
			t.Fatalf("loop accepted or later checking stopped: %+v", result.Diagnostics)
		}
	}
}

func TestLoopConditionAndPostKeepOuterScopes(t *testing.T) {
	checked(t, naturalNumbers+`func Conditional(b bool,rest Nat) int {
 var total=0
 for b {switch rest {case Nat{Zero:_}:return total;case Nat{Succ:k}:rest=k};total++}
 return total
}
var yes [Conditional(true,two)-2]int=[0]int{}
var no [Conditional(false,two)]int=[0]int{}
func Post(rest Nat) int {
 var total=0
 for ;true;total++ {switch rest {case Nat{Zero:_}:return total;case Nat{Succ:k}:rest=k}}
}
var post [Post(two)-2]int=[0]int{}
`)
}

func TestOpenLoopAndRecursiveArgumentsRemainGoals(t *testing.T) {
	for _, source := range []string{
		naturalNumbers + `func Open(n Nat) int {for {switch n {case Nat{Zero:_}:return 0;case Nat{Succ:k}:n=?}}}`,
		naturalNumbers + `func Open(n rec Nat) Nat {return Open(?)}`,
		`func Open() int {for false {var x int=?};return 0}`,
	} {
		result := Check("open.ccgo", []byte(source))
		if result.Status != Incomplete || len(result.Goals) != 1 || len(result.Diagnostics) != 0 {
			t.Fatalf("open termination obligation treated as a completed or invalid proof: %s, %+v", result.Status, result.Diagnostics)
		}
	}
}
