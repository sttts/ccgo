package interpreter

import (
	"strings"
	"testing"

	"github.com/sttts/ccgo/parser"
)

func TestFormatNormalForms(t *testing.T) {
	for _, test := range []struct{ input, expected string }{
		{"42", "42"},
		{`"text { with, punctuation; } and \\\" quotes"`, `"text { with, punctuation; } and \\\" quotes"`},
		{"func(x int) int { return (x + 1) }", "func(x int) int {\n    return (x + 1)\n}"},
		{"struct {Left int; Right string}{42, \"hello\"}", "struct {\n    Left int\n    Right string\n}{\n    42,\n    \"hello\",\n}"},
		{"Nat{Succ: Nat{Zero: struct {}{}}}", "Nat{\n    Succ: Nat{\n        Zero: struct {}{},\n    },\n}"},
		{"…", "…"},
	} {
		if got := Format(test.input); got != test.expected {
			t.Fatalf("format %s:\ngot:\n%s\nwant:\n%s", test.input, got, test.expected)
		}
		if _, err := parser.ParseExpr("formatted.ccgo", []byte(test.input)); err == nil {
			if _, err := parser.ParseExpr("formatted.ccgo", []byte(test.expected)); err != nil {
				t.Fatalf("formatting changed valid term syntax: %v", err)
			}
		}
	}
}

func TestFormatLongArgumentsAndDependentTypes(t *testing.T) {
	source := "Vec(" + strings.Repeat("LongParameter", 6) + ", Nat{Zero: struct {}{}})"
	formatted := Format(source)
	if !strings.HasPrefix(formatted, "Vec(\n    ") || !strings.Contains(formatted, "\n        Zero:") || !strings.HasSuffix(formatted, ",\n)") {
		t.Fatalf("long application was not indented:\n%s", formatted)
	}
	if _, err := parser.ParseExpr("formatted.ccgo", []byte(formatted)); err != nil {
		t.Fatalf("invalid formatted application: %v", err)
	}
}
