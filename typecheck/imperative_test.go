package typecheck

import (
	"strings"
	"testing"

	"github.com/sttts/ccgo/core"
)

func TestAssignmentsPreserveVersionsAndParallelValues(t *testing.T) {
	checked(t, `func F(a int) int {
 var x int = a
 x = x + 1
 x *= 2
 x++
 var y = 3
 x, y = y, x
 z := x + y
 return z
}
var answer [F(4)-14]int = [0]int{}
func Versions() int {
 var T Type = int
 var x T = 42
 T = string
 var text T = "hello"
 return x
}
var oldType [Versions()-42]int = [0]int{}
`)
	for _, source := range []string{
		`func Bad() int {var T Type=int;var x T=42; T=string; x="wrong";return 0}`,
		`var global=0;func Bad() int {global=1;return global}`,
		`func Bad() int {x:=1;x:=2;return x}`,
	} {
		if result := Check("bad.ccgo", []byte(source)); result.Status != Invalid {
			t.Fatalf("invalid assignment accepted: %s", source)
		}
	}
}
func TestImperativeBranchesShareOneTail(t *testing.T) {
	source := `func F(b bool) int {
 var x=1
 var y=10
 if b {x=2;y=20}
 x+=y
 return x
}
var yes [F(true)-22]int=[0]int{}
var no [F(false)-11]int=[0]int{}
func Early(b bool) int {if b {return 42};return 0}
func Both(b bool) int {if b {return 1} else {return 2}}
func Scoped(b bool) int {var x=3;{var x=5;x=6};if b {var x=7;x=8};return x}
var scoped [Scoped(true)-3]int=[0]int{}
`
	result := checked(t, source)
	// The branch has one shared continuation, rather than copying the tail per slot.
	env := result.Infos[len(result.Infos)-1].scope
	function := (environment{head: env}).lookup("F").value.(*core.Reference).Value.(*functionValue)
	cases := 0
	var visit func(term)
	visit = func(t term) {
		switch t := t.(type) {
		case *core.Let:
			visit(t.Value)
			visit(t.Body)
		case *core.Case:
			cases++
			for _, a := range t.Arms {
				visit(a.Body)
			}
		case *functionValue:
			visit(t.Body)
		}
	}
	visit(function.Body)
	if cases != 1 {
		t.Fatalf("branch copied %d times", cases)
	}
}
func TestImperativeCaseAndLaterGoals(t *testing.T) {
	checked(t, naturalNumbers+`func Count(n Nat) int {
 var x=0
 switch n {case Nat{Zero:_}: x=1;case Nat{Succ:k}:x=2}
 return x
}
var count [Count(one)-2]int=[0]int{}
`)
	source := `func F(b bool) int {var x=0;if b {x=?};return x}
var bad=if true {1} else {false}
var later=42`
	result := Check("open.ccgo", []byte(source))
	if len(result.Goals) != 1 || result.Goals[0].Expected != "int" || binding(t, result, "later").Status != Checked || !strings.Contains(result.Goals[0].Expected, "int") {
		t.Fatalf("lost assignment goal or independent check: %+v", result.Diagnostics)
	}
}

func TestLocalTypeAliasesRefineAcrossBranches(t *testing.T) {
	checked(t, `func F(b bool) Type {
 var T=if b {int} else {string}
 if b {var value T=42;return T} else {var value T="hello";return T}
}
var yes F(true)=42
var no F(false)="hello"
`)
}
