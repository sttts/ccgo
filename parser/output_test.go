package parser

import "testing"

func TestOutputCommandsAndOrdinaryNames(t *testing.T) {
	source := `package demo
func term(x int) int { return x }
func eval(x int) int { return x }
term term
eval eval(42)
term (func(x int) int { return x + 1 })
func F(term int, eval func(int) int) int {
    term = eval(term)
    term term
    eval -term
    return term
}
eval(42)
`
	file := mustParse(t, source)
	for i, command := range []string{"term", "eval", "term"} {
		output, ok := file.Items[i+2].(*OutputStmt)
		if !ok || output.Command != command || source[output.Start.Offset:output.Value.Range().Start.Offset] != command+" " {
			t.Fatalf("output command lost its syntax or source span: %#v", file.Items[i+2])
		}
	}
	body := file.Items[5].(*FuncDecl).Body.Statements
	if _, ok := body[0].(*AssignStmt); !ok {
		t.Fatal("term stopped being an ordinary assignable parameter")
	}
	if body[1].(*OutputStmt).Command != "term" || body[2].(*OutputStmt).Command != "eval" {
		t.Fatal("local output commands were not parsed")
	}
	if _, ok := file.Items[6].(*Call); !ok {
		t.Fatal("ordinary eval(...) calls were captured as commands")
	}
}

func TestOutputCommandRecovery(t *testing.T) {
	file, errors := ParseFileWithErrors("outputs.ccgo", []byte("eval 1 + ;\nconst later = 42\nterm later\n"))
	if len(errors) != 1 || len(file.Items) != 3 {
		t.Fatalf("lost declarations after malformed output: %+v, %+v", file.Items, errors)
	}
	if output, ok := file.Items[2].(*OutputStmt); !ok || output.Command != "term" {
		t.Fatalf("lost later command: %#v", file.Items[2])
	}
	if _, err := ParseExpr("output.ccgo", []byte("eval 42")); err == nil {
		t.Fatal("an output command became a logical expression")
	}
}

func TestExtractSyntaxAndOrdinaryNames(t *testing.T) {
	source := `func extract(x int) int { return x }
extract Output = extract(42)
func F(extract int) int {
    extract = extract + 1
    extract Local = extract
    return extract
}
extract(42)
`
	file := mustParse(t, source)
	output, ok := file.Items[1].(*OutputStmt)
	if !ok || output.Command != "extract" || output.Name != "Output" {
		t.Fatalf("wrong extract AST: %#v", file.Items[1])
	}
	body := file.Items[2].(*FuncDecl).Body.Statements
	if _, ok := body[0].(*AssignStmt); !ok {
		t.Fatal("extract stopped being an ordinary assignable identifier")
	}
	if output, ok := body[1].(*OutputStmt); !ok || output.Name != "Local" {
		t.Fatal("local extract not parsed")
	}
	if _, ok := file.Items[3].(*Call); !ok {
		t.Fatal("ordinary extract(...) call parsed as command")
	}
	if _, errors := ParseFileWithErrors("bad.ccgo", []byte("extract Missing\nconst later = 42\n")); len(errors) != 1 {
		t.Fatalf("malformed extract recovered incorrectly: %+v", errors)
	}
}
