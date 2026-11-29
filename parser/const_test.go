package parser

import "testing"

func TestConstDeclarations(t *testing.T) {
	file := mustParse(t, "const answer int = 42\nconst text, number = Swap(42, \"hello\")\nvar legacy = 42\nfunc F() int { const saved = 1; var next = saved; return next }")
	for i, want := range []bool{true, true, false} {
		decl := file.Items[i].(*VarDecl)
		if decl.Constant != want {
			t.Fatalf("declaration %d: constant=%v, want %v", i, decl.Constant, want)
		}
	}
	body := file.Items[3].(*FuncDecl).Body
	for i, want := range []bool{true, false} {
		if got := body.Statements[i].(*DeclStmt).Decl.(*VarDecl).Constant; got != want {
			t.Fatalf("local declaration %d: constant=%v, want %v", i, got, want)
		}
	}
	if _, err := ParseFile("test.ccgo", []byte("const missing int")); err == nil {
		t.Fatal("accepted a constant without an initializer")
	}

	// A malformed constant cannot hide a later valid declaration from the IDE.
	recovered, errors := ParseFileWithErrors("test.ccgo", []byte("const broken = @\nconst after = 42\n"))
	if len(errors) != 1 || len(recovered.Items) != 2 || !recovered.Items[1].(*VarDecl).Constant {
		t.Fatalf("constant recovery failed: %+v, %+v", recovered.Items, errors)
	}
}
