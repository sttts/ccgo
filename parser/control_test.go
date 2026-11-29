package parser

import (
	"go/token"
	"testing"
)

func TestFunctionalCasesAreExpressions(t *testing.T) {
	for _, source := range []string{
		`var value = if condition { a } else { b }`,
		`var value = Use(if condition { a } else { b })`,
		`func Select(b bool, A Type, B Type) Type { return if b { A } else { B } }`,
		`var value = if a { if b { x } else { y } } else { z }`,
		`func Pred(n Nat) Nat { return switch n { case Nat{Zero: _}: zero; case Nat{Succ: k}: k } }`,
		`var value = F(switch b { case true: a; default: b })`,
	} {
		mustParse(t, source)
	}
	expression := mustExpr(t, `if b { A } else { B }`).(*IfExpr)
	if expression.Then.(*Ident).Name != "A" || expression.Else.(*Ident).Name != "B" {
		t.Fatal("functional if lost a value branch")
	}
	selection := mustExpr(t, `switch n { case Nat{Zero: _}: zero; default: n }`).(*SwitchExpr)
	if len(selection.Cases) != 2 || selection.Cases[1].Value.(*Ident).Name != "n" {
		t.Fatal("functional switch lost a value branch")
	}
	for _, source := range []string{`if b { x }`, `if b { return x } else { y }`, `switch b { case true: return x }`} {
		if _, err := ParseExpr("bad.ccgo", []byte(source)); err == nil {
			t.Fatalf("invalid functional branch accepted: %s", source)
		}
	}
}

func TestImperativeSurfacePreservesAssignmentsAndLoopHeaders(t *testing.T) {
	file := mustParse(t, `func F(n rec Nat, total Nat) Nat {
 var x int = 0
 x = x + 1
 if ready { x += 2 } else if other { x++ }
 for i := 0; i < 3; i++ { x = x + i }
 for ready { continue }
 for { break }
 return total
}`)
	function := file.Items[0].(*FuncDecl)
	parameter := function.Signature.Params[0]
	if !parameter.Recursive || parameter.Type.(*Ident).Name != "Nat" || parameter.RecSpan.Start.Offset == 0 {
		t.Fatal("rec must annotate the parameter rather than construct a type")
	}
	if function.Signature.Params[1].Recursive {
		t.Fatal("the following parameter inherited a rec annotation")
	}
	assignment := function.Body.Statements[1].(*AssignStmt)
	if assignment.Op != token.ASSIGN || assignment.Left[0].(*Ident).Name != "x" {
		t.Fatal("assignment was not preserved in the surface AST")
	}
	loop := function.Body.Statements[3].(*ForStmt)
	if loop.Init.(*AssignStmt).Op != token.DEFINE || loop.Post.(*AssignStmt).Op != token.INC || loop.Condition == nil {
		t.Fatal("lost part of a for header")
	}
	if function.Body.Statements[5].(*ForStmt).Condition != nil {
		t.Fatal("conditionless for gained a condition")
	}
}
