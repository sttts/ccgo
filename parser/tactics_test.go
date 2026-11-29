package parser

import "testing"

func TestLeanGoSyntax(t *testing.T) {
	source := `package proof
import "ccgo/goccgo"
tactic Close(e Term, name Binder, steps Tactics) { intro(name); first(steps, by { exact(e) }) }
extern tactic Native() = goccgo.Bind("example/logicgo", "Identity")
theorem Identity(P Prop) func(P) P by { intro(p); exact(p) }
lemma MP(P, Q Prop, pq func(P) Q, p P) Q { return pq(p) }
corollary Todo(P Prop) P by { ? }
var answer int = by { exact(42) }
`
	file, err := ParseFile("proof.ccgo", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	if len(file.Items) != 7 {
		t.Fatalf("items: %d", len(file.Items))
	}
	proof := file.Items[3].(*FuncDecl)
	if proof.Proof != "theorem" || len(proof.Tactic.Commands) != 2 {
		t.Fatalf("proof: %+v", proof)
	}
	arg := proof.Tactic.Commands[1].Args[0]
	if arg.Text != "p" || source[arg.Start.Offset:arg.End.Offset] != "p" {
		t.Fatalf("argument: %+v", arg)
	}
}

func TestTacticArgumentsPreserveNestedSyntax(t *testing.T) {
	file, err := ParseFile("proof.ccgo", []byte(`var f func(P Prop) func(P) P = by {
refine(func(P Prop) func(P) P { return func(p P) P { return ? } })
have(q, P, by { exact(/* caller */ p) })
}`))
	if err != nil {
		t.Fatal(err)
	}
	block := file.Items[0].(*VarDecl).Values[0].(*ByExpr).Body
	if len(block.Commands) != 2 || len(block.Commands[1].Args) != 3 {
		t.Fatalf("block: %+v", block)
	}
	if _, ok := block.Commands[1].Args[2].Expr.(*ByExpr); !ok {
		t.Fatal("nested by argument lost")
	}
}

func TestLeanGoRecoveryRetainsFollowingCommands(t *testing.T) {
	source := []byte("var n int = by {\nexact(\nexact(42)\n}\nvar later int = 1\n")
	file, errors := ParseFileWithErrors("proof.ccgo", source)
	if len(errors) == 0 || len(file.Items) != 2 {
		t.Fatalf("file: %+v; errors: %+v", file, errors)
	}
	block := file.Items[0].(*VarDecl).Values[0].(*ByExpr).Body
	if len(block.Commands) != 2 {
		t.Fatalf("commands: %+v", block.Commands)
	}
	if !block.Commands[0].Invalid {
		t.Fatal("malformed command was not retained")
	}
	if block.Commands[1].Name.(*Ident).Name != "exact" {
		t.Fatal("following command lost")
	}
}
