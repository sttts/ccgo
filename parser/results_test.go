package parser

import (
	"strings"
	"testing"
)

func TestMultipleResults(t *testing.T) {
	source := `func Swap(A, B Type, a A, b B) (B, A) {
    return b, a
}
var text, number = Swap(int, string, 42, "hello")
`
	file := mustParse(t, source)
	swap := file.Items[0].(*FuncDecl)
	if len(swap.Signature.Params) != 4 || swap.Signature.Params[0].Name.Name != "A" || swap.Signature.Params[1].Name.Name != "B" {
		t.Fatal("grouped type parameters lost their names or arity")
	}
	results := swap.Signature.Result.(*ResultList)
	if len(results.Types) != 2 || results.Types[0].(*Ident).Name != "B" || results.Types[1].(*Ident).Name != "A" {
		t.Fatalf("lost ordered result types: %#v", results)
	}
	returned := swap.Body.Statements[0].(*ReturnStmt)
	if len(returned.Values) != 2 || returned.Values[0].(*Ident).Name != "b" || returned.Values[1].(*Ident).Name != "a" {
		t.Fatalf("lost ordered return values: %#v", returned)
	}
	decl := file.Items[1].(*VarDecl)
	if len(decl.Names) != 2 || decl.Names[0].Name != "text" || decl.Names[1].Name != "number" || len(decl.Values) != 1 {
		t.Fatalf("lost destructuring declaration: %#v", decl)
	}
	for node, text := range map[Node]string{results: "(B, A)", returned: "return b, a", decl: `var text, number = Swap(int, string, 42, "hello")`} {
		span := node.Range()
		if source[span.Start.Offset:span.End.Offset] != text {
			t.Fatalf("incorrect source range for %q: %+v", text, span)
		}
	}
}

func TestResultListsInFunctionTypes(t *testing.T) {
	for _, source := range []string{
		"type Swap func(A, B Type, a A, b B) (B, A)",
		"var swap = func(A, B Type, a A, b B) (B, A) { return b, a }",
		"func F() (func(int) (int, bool), string) { return G, \"hello\" }",
		"func F() (int, string,) { return 1, \"hello\" }",
		"func F() (int,) { return 1 }",
		"func F() (int) { return 1 }",
		"func F() (Endomorphism)(int) { return G }",
		"var a, b int = 1, 2",
	} {
		t.Run(source, func(t *testing.T) { mustParse(t, source) })
	}
	for _, source := range []string{"(1, 2)", "func F() (int,, string) { return 1, 2 }", "func F() int { return 1, }", "var a, = 1, 2"} {
		if _, err := ParseFile("bad.ccgo", []byte(source)); err == nil {
			t.Fatalf("accepted malformed syntax: %s", source)
		}
	}
	file, diagnostics := ParseFileWithErrors("recover.ccgo", []byte("func F() (int,, string) { return 1, 2 }\nvar after = 42\n"))
	if len(diagnostics) == 0 || len(file.Items) != 2 || file.Items[1].(*VarDecl).Names[0].Name != "after" {
		t.Fatalf("result syntax error lost a later declaration: %+v", diagnostics)
	}
	if !strings.Contains(diagnostics[0].Message, "expected an expression") {
		t.Fatalf("unexpected result syntax error: %v", diagnostics[0])
	}
}
