package parser

import (
	"errors"
	"strings"
	"testing"
)

func TestModule(t *testing.T) {
	for _, src := range []string{
		"module example.com/project", "module example.com/project\n",
		"module example.com/project\r\n", "module \"example.com/project\"\n",
	} {
		t.Run(src, func(t *testing.T) {
			module, err := ParseModule("ccgo.mod", []byte(src))
			if err != nil {
				t.Fatal(err)
			}
			if module.Path != "example.com/project" || module.Range().Start.Filename != "ccgo.mod" {
				t.Fatalf("incorrect module directive: %#v", module)
			}
		})
	}
}

func TestModuleRange(t *testing.T) {
	source := "  module mod\n"
	module, err := ParseModule("ccgo.mod", []byte(source))
	if err != nil {
		t.Fatal(err)
	}
	if module.Path != "mod" || module.Range().End.Offset != len(source)-1 {
		t.Fatalf("incorrect module path range: %#v", module)
	}
}

func TestModuleErrors(t *testing.T) {
	for _, src := range []string{
		"", "module", "package p", "module x y", "module \"\"", "module /absolute",
		"module ./relative", "module x//y", "module x/../y", "module x\\y",
		"module x\nrequire y v1.0.0", "module x\nmodule y", "module x\ngo 1.25",
		"module \"x\\ny\"", "module \"x\\qy\"", "module x\x00y",
	} {
		t.Run(src, func(t *testing.T) {
			_, err := ParseModule("ccgo.mod", []byte(src))
			var diagnostic *Error
			if !errors.As(err, &diagnostic) || !strings.HasPrefix(err.Error(), "ccgo.mod:") {
				t.Fatalf("expected a module diagnostic, got %v", err)
			}
			if strings.Contains(src, "require") && diagnostic.Position.Line != 2 {
				t.Fatalf("expected the unsupported directive on line 2, got %v", err)
			}
		})
	}
}

func FuzzModule(f *testing.F) {
	for _, seed := range []string{"", "module x\n", "module x\nrequire y v1.0.0", "module \"x/y\"\n"} {
		f.Add([]byte(seed))
	}
	f.Fuzz(func(t *testing.T, src []byte) {
		_, _ = ParseModule("ccgo.mod", src)
	})
}
