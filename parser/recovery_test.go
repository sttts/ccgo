package parser

import (
	"errors"
	"reflect"
	"strings"
	"testing"
)

func TestRecoveryPreservesValidInput(t *testing.T) {
	source := []byte(`package demo
import "example.com/project/nat"
type Identity func(T Type, x T) T
func F(T Type, x T) T { return ? }
var value int = F(int, 42)
value
`)
	strict, err := ParseFile("demo.ccgo", source)
	if err != nil {
		t.Fatal(err)
	}
	recovered, diagnostics := ParseFileWithErrors("demo.ccgo", source)
	if len(diagnostics) != 0 || !reflect.DeepEqual(strict, recovered) {
		t.Fatalf("recovery changed valid input: diagnostics = %v", diagnostics)
	}
}

func TestRecoveryContinuesAfterErrors(t *testing.T) {
	source := `package demo
var before int = 1
var broken = @
var after string = "ok"
func Broken() int {
    var local = ;
    var hidden = 2
    return hidden
}
var final bool = true
`
	file, diagnostics := ParseFileWithErrors("demo.ccgo", []byte(source))
	if file.Package.Name != "demo" || len(diagnostics) != 2 || len(file.Items) != 5 {
		t.Fatalf("incorrect recovered structure: items = %d, diagnostics = %v", len(file.Items), diagnostics)
	}
	for i, name := range map[int]string{0: "before", 2: "after", 4: "final"} {
		decl, ok := file.Items[i].(*VarDecl)
		if !ok || decl.Names[0].Name != name {
			t.Fatalf("lost declaration %q at item %d: %#v", name, i, file.Items[i])
		}
	}
	for _, i := range []int{1, 3} {
		if _, ok := file.Items[i].(*Bad); !ok {
			t.Fatalf("malformed declaration %d must remain invalid", i)
		}
	}
	for i, location := range []string{"@", ";"} {
		span := diagnostics[i].Range()
		if source[span.Start.Offset:span.End.Offset] != location {
			t.Fatalf("incorrect underline range: %#v", span)
		}
	}
	if !strings.Contains(diagnostics[0].Message, "illegal character") {
		t.Fatal("a redundant syntax diagnostic replaced the lexical error")
	}
}

func TestRecoveryAtDeclarationBoundaries(t *testing.T) {
	for _, broken := range []string{
		"var broken =",
		"var broken = ;",
		"var broken = @",
		"type Broken func(x int, y) int",
		"import (\n x 42\n)",
		"func Broken() int { return ; var hidden = 1 }",
		"func Broken() int { switch x { case f(x): return 0 } }",
	} {
		t.Run(broken, func(t *testing.T) {
			source := broken + "\nvar good = 42\n"
			file, diagnostics := ParseFileWithErrors("demo.ccgo", []byte(source))
			if len(diagnostics) != 1 || len(file.Items) != 2 {
				t.Fatalf("lost the following declaration: items = %d, diagnostics = %v", len(file.Items), diagnostics)
			}
			if _, ok := file.Items[0].(*Bad); !ok {
				t.Fatal("the malformed region must be a Bad node")
			}
			good, ok := file.Items[1].(*VarDecl)
			if !ok || good.Names[0].Name != "good" {
				t.Fatalf("the good declaration was not recovered: %#v", file.Items[1])
			}
		})
	}
}

func TestRecoveryInvalidLiteralsStayInvalid(t *testing.T) {
	source := "var broken = \"\\q\"\nvar good = 42\n"
	file, diagnostics := ParseFileWithErrors("demo.ccgo", []byte(source))
	if len(diagnostics) != 1 || len(file.Items) != 2 {
		t.Fatalf("incorrect recovery: items = %d, diagnostics = %v", len(file.Items), diagnostics)
	}
	if _, ok := file.Items[0].(*Bad); !ok {
		t.Fatal("a literal with a lexical error became a valid declaration")
	}
	if file.Items[1].(*VarDecl).Names[0].Name != "good" {
		t.Fatal("lost the declaration after an invalid literal")
	}
}

func TestRecoveryUnclosedRegion(t *testing.T) {
	for _, broken := range []string{
		"func Broken() int { return (\nvar nested = 2\n",
		"func Broken() int { return (}; var nested = 2; }\n",
	} {
		source := "var before = 1\n" + broken
		file, diagnostics := ParseFileWithErrors("demo.ccgo", []byte(source))
		if len(diagnostics) == 0 || len(file.Items) != 2 {
			t.Fatalf("incorrect unclosed region recovery: items = %d, diagnostics = %v", len(file.Items), diagnostics)
		}
		bad := file.Items[1].(*Bad)
		if bad.Range().End.Offset != len(source) {
			t.Fatal("an unclosed region must retain its remaining source")
		}
	}
}

func TestRecoveryAfterNestingLimit(t *testing.T) {
	good := "var good = " + strings.Repeat("(", 255) + "42" + strings.Repeat(")", 255) + "\n"
	mustParse(t, good)
	source := "var broken = " + strings.Repeat("(", 300) + "?" + strings.Repeat(")", 300) + "\n" + good
	file, diagnostics := ParseFileWithErrors("demo.ccgo", []byte(source))
	if len(diagnostics) != 1 || len(file.Items) != 2 || file.Items[1].(*VarDecl).Names[0].Name != "good" {
		t.Fatalf("nesting recovery lost a following declaration: items = %d, diagnostics = %v", len(file.Items), diagnostics)
	}
}

func TestRecoveryMalformedHeader(t *testing.T) {
	file, diagnostics := ParseFileWithErrors("demo.ccgo", []byte("package\nvar good = 1\n"))
	if len(diagnostics) != 1 || len(file.Items) != 2 || file.Package != nil {
		t.Fatalf("incorrect package recovery: %#v, %v", file, diagnostics)
	}
	if file.Items[1].(*VarDecl).Names[0].Name != "good" {
		t.Fatal("lost the declaration after a missing package name")
	}
}

func TestRecoveryDiagnosticsInSourceOrder(t *testing.T) {
	source := "var a = ;\nvar b = @\nvar c = #\nvar good = 42\n"
	file, diagnostics := ParseFileWithErrors("demo.ccgo", []byte(source))
	if len(diagnostics) != 3 || len(file.Items) != 4 {
		t.Fatalf("incorrect diagnostic count: %v", diagnostics)
	}
	for i, diagnostic := range diagnostics {
		if diagnostic.Position.Line != i+1 {
			t.Fatalf("diagnostics are out of order: %v", diagnostics)
		}
	}
}

func TestDiagnosticRanges(t *testing.T) {
	for _, source := range []string{"var x = @", "var x = ☃", "var x =", "var x = \"\\q\""} {
		t.Run(source, func(t *testing.T) {
			_, err := ParseFile("demo.ccgo", []byte(source))
			var diagnostic *Error
			if !errors.As(err, &diagnostic) {
				t.Fatalf("expected a source diagnostic, got %v", err)
			}
			span := diagnostic.Range()
			if span.Start.Offset > span.End.Offset || span.End.Offset > len(source) {
				t.Fatalf("diagnostic range outside the source: %#v", span)
			}
			if strings.HasSuffix(source, "☃") && source[span.Start.Offset:span.End.Offset] != "☃" {
				t.Fatal("a multibyte rune must be underlined completely")
			}
			if strings.HasSuffix(source, "=") && span.Start.Offset != span.End.Offset {
				t.Fatal("EOF must use a zero-width diagnostic")
			}
		})
	}
}
