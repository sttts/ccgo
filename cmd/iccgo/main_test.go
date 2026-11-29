package main

import (
	"os"
	"path/filepath"
	"testing"
)

func TestLoadLocalModuleAndEvaluateImportedFunctions(t *testing.T) {
	root := t.TempDir()
	if err := os.Mkdir(filepath.Join(root, "logic"), 0700); err != nil {
		t.Fatal(err)
	}
	for name, source := range map[string]string{
		"ccgo.mod":            "module example.com/demo\n",
		"main.ccgo":           "package demo\nimport \"example.com/demo/logic\"\nvar answer = logic.Identity(42)\n",
		"logic/identity.ccgo": "package logic\nfunc Identity(T Type, x T) T { return x }\n",
	} {
		if err := os.WriteFile(filepath.Join(root, name), []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
	}
	session, err := load(filepath.Join(root, "main.ccgo"))
	if err != nil {
		t.Fatal(err)
	}
	values, err := session.Eval("logic.Identity(answer + 1)")
	if err != nil || len(values) != 1 || values[0].Value != "43" {
		t.Fatalf("CLI preload did not use the module: %+v, %v", values, err)
	}
}
