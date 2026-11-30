package interpreter

import (
	"os"
	"strings"
	"testing"

	"github.com/sttts/ccgo/typecheck"
)

func TestTutorialExamplesEvaluate(t *testing.T) {
	source, err := os.ReadFile("../web/tutorial.ccgo")
	if err != nil {
		t.Fatal(err)
	}
	result := typecheck.Check("tutorial.ccgo", source)
	if len(result.Diagnostics) != 0 {
		t.Fatalf("tutorial has errors: %+v", result.Diagnostics)
	}
	for _, example := range []struct{ name, value, typ string }{
		{"describedChoice", `"hello"`, "string"},
		{"presentResult", "42", "int"},
		{"absentResult", "0", "int"},
		{"defaultNumber", "42", "int"},
		{"defaultText", `"hello"`, "string"},
		{"unboxedNumber", "42", "int"},
		{"unboxedText", `"hello"`, "string"},
		{"computedType", "42", "int"},
		{"recoveredBoolean", "true", "bool"},
		{"naturalAsInt", "2", "int"},
		{"vectorHead", "42", "int"},
	} {
		t.Run(example.name, func(t *testing.T) {
			position := strings.Index(string(source), "const "+example.name+" ")
			value := Evaluate(result, position, position)
			if value.Error != "" || len(value.Values) != 1 {
				t.Fatalf("example did not evaluate: %+v", value)
			}
			if got := value.Values[0]; got.Value != example.value || got.Type != example.typ {
				t.Errorf("got %s : %s, want %s : %s", got.Value, got.Type, example.value, example.typ)
			}
		})
	}
}
