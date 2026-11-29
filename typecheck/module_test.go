package typecheck

import (
	"strings"
	"testing"
)

const mainModule = "package demo\nimport \"example.com/demo/logic\"\nvar answer int = logic.Identity(42)\nvar independent = 1\n"
const logicModule = "package proofs\nfunc Identity(T Type, x T) T { return x }\nvar unfinished int = ?\n"

func moduleFor(t *testing.T, files map[string]string) *Module {
	t.Helper()
	data := map[string][]byte{"ccgo.mod": []byte("module example.com/demo\n")}
	for name, source := range files {
		data[name] = []byte(source)
	}
	module, err := NewModule(data)
	if err != nil {
		t.Fatal(err)
	}
	return module
}

func TestIncompleteImports(t *testing.T) {
	source := strings.ReplaceAll(mainModule, "logic.Identity", "proofs.Identity")
	m := moduleFor(t, map[string]string{"main.ccgo": source, "logic/proof.ccgo": logicModule})
	result := m.Check("main.ccgo", []byte(source))
	if result.Status != Incomplete || !hasCode(result, "incomplete-import") || len(result.Goals) != 0 {
		t.Fatalf("an import must report its dependency's goals without inventing a local hole: %+v", result)
	}
	if binding(t, result, "answer").Status != Incomplete || binding(t, result, "independent").Status != Checked {
		t.Fatalf("dependency status did not propagate correctly: %+v", result.Bindings)
	}
	diagnostic := result.Diagnostics[0]
	if diagnostic.Related[0].Span.Start.Filename != "logic/proof.ccgo" || source[diagnostic.Span.Start.Offset:diagnostic.Span.End.Offset] != `"example.com/demo/logic"` {
		t.Fatalf("lost import or origin location: %+v", diagnostic)
	}
	if err := m.Update("logic/proof.ccgo", []byte(strings.ReplaceAll(logicModule, "?", "42"))); err != nil {
		t.Fatal(err)
	}
	result = m.Check("main.ccgo", []byte(source))
	if result.Status != Checked || len(result.Diagnostics) != 0 || binding(t, result, "answer").Status != Checked {
		t.Fatalf("fixing a dependency did not discharge the import: %+v", result)
	}
	info := result.At(strings.Index(source, "Identity"))
	if info.Definition == nil || info.Definition.Start.Filename != "logic/proof.ccgo" {
		t.Fatalf("lost imported definition: %+v", info)
	}
}

func TestTransitiveAndUnusedImports(t *testing.T) {
	for _, alias := range []string{"_", "middle"} {
		source := "package demo\nimport " + alias + " \"example.com/demo/middle\"\nvar independent = 42\n"
		m := moduleFor(t, map[string]string{"main.ccgo": source, "middle/m.ccgo": "package middle\nimport _ \"example.com/demo/logic\"\nvar Ready = 1", "logic/p.ccgo": logicModule})
		result := m.Check("main.ccgo", []byte(source))
		if result.Status != Incomplete || !hasCode(result, "incomplete-import") || result.Diagnostics[0].Related[0].Span.Start.Filename != "logic/p.ccgo" {
			t.Fatalf("transitive or unused import hid an unfinished proof: %+v", result)
		}
	}
}

func TestModuleErrorsAndAliases(t *testing.T) {
	for _, source := range []string{
		"package demo\nimport logic \"example.com/demo/logic\"\nvar x = logic.Identity(42)",
		"package demo\nimport . \"example.com/demo/logic\"\nvar x = Identity(42)",
	} {
		m := moduleFor(t, map[string]string{"main.ccgo": source, "logic/p.ccgo": strings.ReplaceAll(logicModule, "?", "42")})
		if result := m.Check("main.ccgo", []byte(source)); result.Status != Checked {
			t.Fatalf("valid aliases failed: %+v", result.Diagnostics)
		}
	}
	for _, files := range []map[string]string{
		{"logic/p.ccgo": "package logic\nvar Broken int = false"},
		{"logic/p.ccgo": "package logic\nimport _ \"example.com/demo\""},
		{"logic/p.ccgo": "package logic\nimport _ \"missing.example/lib\""},
		{"logic/p.ccgo": "func Identity(T Type, x T) T { return x }"},
		{"logic/a.ccgo": "package logic\nvar One = 1", "logic/b.ccgo": "package wrong\nvar Two = 2"},
		{},
	} {
		files["main.ccgo"] = mainModule
		m := moduleFor(t, files)
		result := m.Check("main.ccgo", []byte(mainModule))
		if result.Status != Invalid || !hasCode(result, "invalid-import") && !hasCode(result, "unresolved-import") {
			t.Fatalf("invalid package was trusted: %+v", result)
		}
	}
	private := "package demo\nimport \"example.com/demo/logic\"\nvar x = logic.secret"
	m := moduleFor(t, map[string]string{"main.ccgo": private, "logic/p.ccgo": "package logic\nvar secret = 42"})
	if result := m.Check("main.ccgo", []byte(private)); result.Status != Invalid || !hasCode(result, "unexported-name") {
		t.Fatal("private member was exported")
	}
}

func TestPackageFilesAndPathValidation(t *testing.T) {
	m := moduleFor(t, map[string]string{"a.ccgo": "package demo\nvar Earlier = 1", "b.ccgo": "package demo\nvar Later = Earlier + 1", "c.ccgo": "package demo\nvar Open int = ?"})
	result := m.Check("b.ccgo", []byte("package demo\nvar Later = Earlier + 1"))
	if result.Status != Incomplete || !hasCode(result, "incomplete-package") {
		t.Fatalf("another package file's hole was hidden: %+v", result)
	}
	for _, name := range []string{"../escape.ccgo", "/escape.ccgo", "a/../escape.ccgo", "a\\escape.ccgo"} {
		if err := m.Update(name, []byte("var x = 1")); err == nil {
			t.Fatalf("accepted unsafe project path %q", name)
		}
	}
	if _, err := NewModule(map[string][]byte{"ccgo.mod": []byte("module x\nrequire y v1")}); err == nil {
		t.Fatal("accepted dependency directives")
	}
}
