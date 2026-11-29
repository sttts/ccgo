package parser

import (
	"errors"
	"fmt"
	"go/token"
	"os"
	"reflect"
	"regexp"
	"strings"
	"testing"
)

func mustParse(t *testing.T, src string) *File {
	t.Helper()
	file, err := ParseFile("test.ccgo", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	return file
}

func mustExpr(t *testing.T, src string) Expr {
	t.Helper()
	expr, err := ParseExpr("test.ccgo", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	return expr
}

func TestLanguageExamples(t *testing.T) {
	document, err := os.ReadFile("../LANGUAGE.md")
	if err != nil {
		t.Fatal(err)
	}
	blocks := regexp.MustCompile("(?s)```go\n(.*?)\n```").FindAllSubmatch(document, -1)
	if len(blocks) < 80 {
		t.Fatalf("expected the language examples, found only %d blocks", len(blocks))
	}
	for i, block := range blocks {
		t.Run(fmt.Sprintf("block_%02d", i+1), func(t *testing.T) {
			_, err := ParseFile(fmt.Sprintf("LANGUAGE.md:block%d", i+1), block[1])
			if err != nil {
				t.Fatalf("%v\n%s", err, block[1])
			}
		})
	}
}

func TestIndexedProposition(t *testing.T) {
	file := mustParse(t, `type Equal(T Type; x T, y T) = Prop sum {
    Refl struct { Value T } -> Equal(T, Value, Value)
}`)
	decl := file.Items[0].(*TypeDecl)
	if decl.Name.Name != "Equal" || len(decl.Params) != 1 || len(decl.Indices) != 2 {
		t.Fatalf("lost parameters or indices: %#v", decl)
	}
	if !decl.Alias || decl.Universe.(*Ident).Name != "Prop" {
		t.Fatalf("lost universe annotation: %#v", decl)
	}
	alternative := decl.Type.(*SumType).Alternatives[0]
	if alternative.Names[0].Name != "Refl" || len(alternative.Type.(*StructType).Fields) != 1 {
		t.Fatalf("unexpected constructor: %#v", alternative)
	}
	call := alternative.Result.(*Call)
	if call.Function.(*Ident).Name != "Equal" || len(call.Args) != 3 {
		t.Fatalf("lost constructor result: %#v", call)
	}
}

func TestParameterLists(t *testing.T) {
	tests := []struct {
		source string
		names  []string
	}{
		{"func(int, string) bool", []string{"", ""}},
		{"func(T Type, value T) T", []string{"T", "value"}},
		{"func(x, y int, z string) bool", []string{"x", "y", "z"}},
		{"func(_ int, y int) int", []string{"_", "y"}},
		{"func() Unit", nil},
	}
	for _, test := range tests {
		t.Run(test.source, func(t *testing.T) {
			signature := mustExpr(t, test.source).(*FuncType)
			var names []string
			for _, param := range signature.Params {
				name := ""
				if param.Name != nil {
					name = param.Name.Name
				}
				names = append(names, name)
			}
			if !reflect.DeepEqual(names, test.names) {
				t.Fatalf("got names %v, want %v", names, test.names)
			}
		})
	}
	call := mustExpr(t, "identity(int, 42)").(*Call)
	if len(call.Args) != 2 {
		t.Fatalf("lost call arity: %#v", call)
	}
	if _, nested := call.Function.(*Call); nested {
		t.Fatal("a two-argument call was curried")
	}
	explicit := mustExpr(t, "makeAdder(1)(2)").(*Call)
	if _, nested := explicit.Function.(*Call); !nested {
		t.Fatal("lost an explicit function-returning-function call")
	}
}

func TestFunctionReturningFunction(t *testing.T) {
	expr := mustExpr(t, `func(x int) func(int) int {
    return func(y int) int { return x + y }
}`).(*FuncLiteral)
	if _, ok := expr.Signature.Result.(*FuncType); !ok {
		t.Fatal("the result type was parsed as a function body")
	}
	returned := expr.Body.Statements[0].(*ReturnStmt).Values[0].(*FuncLiteral)
	if returned.Signature.Params[0].Name.Name != "y" {
		t.Fatal("lost the explicitly returned function")
	}
}

func TestPrecedence(t *testing.T) {
	expr := mustExpr(t, "a - b - c * -f(x).Y[0]").(*BinaryExpr)
	if expr.Op != token.SUB || expr.Left.(*BinaryExpr).Op != token.SUB {
		t.Fatal("subtraction must associate to the left")
	}
	product := expr.Right.(*BinaryExpr)
	if product.Op != token.MUL {
		t.Fatal("multiplication must bind more tightly than subtraction")
	}
	unary := product.Right.(*UnaryExpr)
	index := unary.Value.(*Index)
	selector := index.Value.(*Selector)
	if unary.Op != token.SUB || selector.Field.Name != "Y" || len(selector.Value.(*Call).Args) != 1 {
		t.Fatal("lost unary or postfix expression structure")
	}
	parenthesized := mustExpr(t, "(a + b) * c").(*BinaryExpr)
	if parenthesized.Left.(*ParenExpr).Value.(*BinaryExpr).Op != token.ADD {
		t.Fatal("parentheses did not preserve the sum")
	}
}

func TestHolesAndWildcards(t *testing.T) {
	source := "// λ\nfunc F(T Type, value T) T {\n switch value {\n case V{Field: _}: return ?\n }\n}\nvar h = ?\n"
	file := mustParse(t, source)
	function := file.Items[0].(*FuncDecl)
	match := function.Body.Statements[0].(*SwitchStmt)
	pattern := match.Cases[0].Patterns[0].(*ConstructorPattern)
	if _, ok := pattern.Elements[0].Value.(*Wildcard); !ok {
		t.Fatal("pattern _ must be a wildcard")
	}
	first := match.Cases[0].Statements[0].(*ReturnStmt).Values[0].(*Hole)
	second := file.Items[1].(*VarDecl).Values[0].(*Hole)
	if first == second || first.Range().Start.Offset == second.Range().Start.Offset {
		t.Fatal("hole occurrences must remain distinct")
	}
	for _, hole := range []*Hole{first, second} {
		span := hole.Range()
		if source[span.Start.Offset:span.End.Offset] != "?" || span.Start.Filename != "test.ccgo" {
			t.Fatalf("invalid hole source range: %#v", span)
		}
	}
	if first.Range().Start.Line != 4 || first.Range().Start.Column != 27 {
		t.Fatalf("unexpected hole location: %s", first.Range().Start)
	}
	signature := mustExpr(t, "func(value ?) ?").(*FuncType)
	if _, ok := signature.Params[0].Type.(*Hole); !ok {
		t.Fatal("lost a hole in a parameter type")
	}
	if _, ok := signature.Result.(*Hole); !ok {
		t.Fatal("lost a hole in a result type")
	}
}

func TestQuestionMarkHoles(t *testing.T) {
	for _, source := range []string{
		"?\n?", "?\r\n?", "? /* break\n */ ?", "? // break\n?",
		"var x = ?\nvar y = ?", "var x = ? /* break\n */ var y = ?",
	} {
		t.Run(source, func(t *testing.T) {
			if file := mustParse(t, source); len(file.Items) != 2 {
				t.Fatalf("a hole must end its statement: %#v", file.Items)
			}
		})
	}
	if _, ok := mustExpr(t, "?").(*Hole); !ok {
		t.Fatal("? must be a hole")
	}
	if ident, ok := mustExpr(t, "_").(*Ident); !ok || ident.Name != "_" {
		t.Fatal("_ must not be an open term")
	}
	for _, source := range []string{`"?"`, "`?`", "'?'"} {
		literal := mustExpr(t, source).(*Literal)
		if literal.Text != source {
			t.Fatalf("a question mark changed a literal: %q", literal.Text)
		}
	}
	for _, source := range []string{"a?b", "??", `"\?"`, "func F(x T) T { switch x { case ?: return x } }"} {
		if _, err := ParseFile("test.ccgo", []byte(source)); err == nil {
			t.Fatalf("accepted an invalid question mark use: %s", source)
		}
	}
}

func TestSemicolons(t *testing.T) {
	for _, source := range []string{
		"type Empty sum\n{\n}\n",
		"type Unit struct\n{\n}\n",
		"var x = 1 /* break\n */ var y = 2",
		"var x = 1; var y = 2",
		"func F() int { switch x { case 0, 1: return 2; default: return 3 } }",
	} {
		t.Run(source, func(t *testing.T) { mustParse(t, source) })
	}
}

func TestSourceUnitRange(t *testing.T) {
	for _, source := range []string{"", "// comment\n", "// comment\npackage p\nvar x = ?\n"} {
		file := mustParse(t, source)
		if file.Range().Start.Offset != 0 || file.Range().End.Offset != len(source) {
			t.Fatalf("file range does not include the whole source: %#v", file.Range())
		}
	}
}

func TestCompositeLiterals(t *testing.T) {
	array := mustExpr(t, "Vector(int, n+1){...v, x}").(*CompositeLiteral)
	if len(array.Type.(*Call).Args) != 2 || len(array.Elements) != 2 {
		t.Fatal("lost dependent type arguments or literal elements")
	}
	if array.Elements[0].Value.(*Spread).Value.(*Ident).Name != "v" {
		t.Fatal("lost spread expression")
	}
	matrix := mustExpr(t, "Matrix(int, 2, 2){{1, 2}, {3, 4}}").(*CompositeLiteral)
	row := matrix.Elements[0].Value.(*CompositeLiteral)
	if row.Type != nil || len(row.Elements) != 2 {
		t.Fatal("nested literals must allow an elided type")
	}
	structType := mustExpr(t, "struct { X, Y int; Value Vector(int, 2) }").(*StructType)
	if len(structType.Fields) != 2 || len(structType.Fields[0].Names) != 2 {
		t.Fatal("lost grouped fields")
	}
}

func TestPackagesAndImports(t *testing.T) {
	file := mustParse(t, `package demo
import "example.com/lib/nat"
import (
    vec "example.com/lib/vector"
    . "example.com/lib/logic"
    _ "example.com/lib/instances"
)
var value nat.Nat = ?
`)
	if file.Package.Name != "demo" || len(file.Items) != 3 {
		t.Fatalf("lost package or declarations: %#v", file)
	}
	single := file.Items[0].(*ImportDecl).Specs[0]
	if single.Name != nil || single.Path.Text != `"example.com/lib/nat"` {
		t.Fatalf("incorrect default import: %#v", single)
	}
	group := file.Items[1].(*ImportDecl)
	if len(group.Specs) != 3 {
		t.Fatalf("incorrect import group: %#v", group)
	}
	for i, name := range []string{"vec", ".", "_"} {
		if group.Specs[i].Name.Name != name {
			t.Fatalf("lost import alias %q", name)
		}
	}
}

func TestPackageClauseRange(t *testing.T) {
	const source = "// before the package\npackage /* package in a comment */ demo\n"
	file := mustParse(t, source)
	span := file.PackageSpan
	if got := source[span.Start.Offset:span.End.Offset]; got != "package /* package in a comment */ demo" {
		t.Fatalf("lost the complete package clause: %q", got)
	}
}

func TestSourceLocations(t *testing.T) {
	source := "//line fake.ccgo:90\r\n/* α\r\nβ */\r\nvar text = `a\r\nb`\r\nvar value = ?\r\n"
	file := mustParse(t, source)
	if len(file.Comments) != 2 {
		t.Fatalf("got %d comments, want 2", len(file.Comments))
	}
	literal := file.Items[0].(*VarDecl).Values[0].(*Literal)
	if literal.Text != "`a\r\nb`" {
		t.Fatalf("lost original literal bytes: %q", literal.Text)
	}
	for _, node := range []Node{file.Comments[0], file.Comments[1], literal} {
		span := node.Range()
		if span.Start.Filename != "test.ccgo" || span.End.Filename != "test.ccgo" {
			t.Fatalf("line directives changed physical locations: %#v", span)
		}
		text := source[span.Start.Offset:span.End.Offset]
		switch node := node.(type) {
		case Comment:
			if text != node.Text {
				t.Fatalf("incorrect comment range: %q != %q", text, node.Text)
			}
		case *Literal:
			if text != node.Text {
				t.Fatalf("incorrect literal range: %q != %q", text, node.Text)
			}
		}
	}
	hole := file.Items[1].(*VarDecl).Values[0].(*Hole)
	if hole.Range().Start.Line != 6 || hole.Range().Start.Column != 13 {
		t.Fatalf("incorrect CRLF location: %s", hole.Range().Start)
	}
}

func TestSyntaxErrors(t *testing.T) {
	tests := []struct {
		source string
		line   int
		part   string
	}{
		{"var x =", 1, "end of input"},
		{"var x = (1", 1, `expected ")"`},
		{"var x = \"unfinished", 1, "string literal not terminated"},
		{"var x = @", 1, "illegal character"},
		{"var x int", 1, `expected "="`},
		{"var x = 1\nx = 2", 2, "semicolon or newline"},
		{"type X sum { C Unit - > X }", 1, "expected an expression"},
		{"type X struct { X int Y int }", 1, "semicolon or newline"},
		{"type F func(x int, y) int", 1, "type for named parameters"},
		{"type F func(x int; y int) int", 1, `expected ")"`},
		{"type X(T Type\n) T", 1, `expected ")"`},
		{"func F() int { for ; true {} }", 1, `expected ";"`},
		{"func F() int { switch x { case f(x): return 1 } }", 1, "pattern"},
		{"package", 1, `expected "IDENT"`},
		{"package one\npackage two", 2, "expected an expression"},
		{"var x = 1\nimport \"x\"", 2, "imports must precede"},
		{"func F() int { import \"x\"; return 1 }", 1, "expected an expression"},
		{"import (\n x 42\n)", 2, `expected "STRING"`},
		{"func F() int {", 1, "end of input"},
	}
	for _, test := range tests {
		t.Run(test.source, func(t *testing.T) {
			_, err := ParseFile("invalid.ccgo", []byte(test.source))
			var diagnostic *Error
			if !errors.As(err, &diagnostic) {
				t.Fatalf("expected a source diagnostic, got %v", err)
			}
			if diagnostic.Position.Line != test.line || !strings.Contains(diagnostic.Message, test.part) {
				t.Fatalf("got %v; want line %d with %q", err, test.line, test.part)
			}
			if diagnostic.Position.Offset > len(test.source) || diagnostic.Position.Offset < 0 {
				t.Fatalf("error offset outside the source: %v", err)
			}
		})
	}
	if _, err := ParseExpr("test.ccgo", []byte("x; y")); err == nil {
		t.Fatal("ParseExpr accepted a second expression")
	}
}

func TestNestingLimit(t *testing.T) {
	_, err := ParseExpr("deep.ccgo", []byte(strings.Repeat("(", 300)+"?"+strings.Repeat(")", 300)))
	if err == nil || !strings.Contains(err.Error(), "nesting") {
		t.Fatalf("expected a bounded nesting diagnostic, got %v", err)
	}
}

func FuzzParse(f *testing.F) {
	for _, seed := range []string{
		"func F(b bool) int {var x=0;if b {x=?};return x}",
		"func F(b bool) Type {return if b {int} else {string}}",
		"type N sum {Z struct{};S N};func F(n rec N) N {return switch n {case N{Z:_}:n;case N{S:k}:F(k)}}",
		"type N sum {Z struct{};S N};func F(n N) int {var x=0;for {switch n {case N{Z:_}:return x;case N{S:k}:n=k;x++}}}",

		"", "?", "_", "var x = ?", "func F(T Type, x T) T { return x }",
		"package p\nimport \"x/y\"\nvar v = ?",
		"func Swap(A, B Type, a A, b B) (B, A) { return b, a }; var b, a = Swap(1, true)",
		"func F() (int, string) { return ?, ? }",
		"type Vec(T Type; n Nat) sum { Nil Unit -> Vec(T, zero) }",
		"//line fake.ccgo:90\r\nvar x = `a\r\nb`", "/*", "func F() int {",
	} {
		f.Add([]byte(seed))
	}
	f.Fuzz(func(t *testing.T, src []byte) {
		_, _ = ParseFile("fuzz.ccgo", src)
		_, _ = ParseExpr("fuzz.ccgo", src)
		file, diagnostics := ParseFileWithErrors("fuzz.ccgo", src)
		if file.Range().End.Offset != len(src) {
			t.Fatal("recovery lost the remaining source")
		}
		for i, diagnostic := range diagnostics {
			span := diagnostic.Range()
			if span.Start.Offset < 0 || span.Start.Offset > span.End.Offset || span.End.Offset > len(src) {
				t.Fatalf("invalid diagnostic range: %#v", span)
			}
			if i > 0 && diagnostics[i-1].Position.Offset >= diagnostic.Position.Offset {
				t.Fatal("diagnostics are duplicated or out of order")
			}
		}
	})
}
