package typecheck

import (
	"os"
	"regexp"
	"strings"
	"testing"

	"github.com/sttts/ccgo/parser"
)

func TestReadmeInductionAndRecursion(t *testing.T) {
	document, err := os.ReadFile("../README.md")
	if err != nil {
		t.Fatal(err)
	}

	// These examples explicitly continue the earlier proof and Nat definitions.
	var examples []string
	for _, block := range regexp.MustCompile("(?s)```go\n(.*?)\n```").FindAllSubmatch(document, -1) {
		source := string(block[1])
		if strings.HasPrefix(source, "package proofs\n") ||
			strings.HasPrefix(source, "type Nat sum") ||
			strings.HasPrefix(source, "func CountRecursive(") ||
			strings.HasPrefix(source, "func IdentityFunc(") ||
			strings.HasPrefix(source, "func Compose(") {
			examples = append(examples, source)
		}
	}
	if len(examples) != 5 {
		t.Fatalf("expected the proof, induction, imperative and Lean Go examples, got %d", len(examples))
	}
	result := checked(t, strings.Join(examples, "\n"))

	// Both surface forms must compute the advertised value through the shared core.
	evaluated := 0
	for _, item := range result.File.Items {
		decl, ok := item.(*parser.VarDecl)
		if !ok || len(decl.Names) != 1 || decl.Names[0].Name != "recursiveCount" && decl.Names[0].Name != "imperativeCount" {
			continue
		}
		values, err := result.Evaluate(decl.Range())
		if err != nil || len(values) != 1 || values[0].Value != "2" {
			t.Fatalf("%s: got %+v, %v; want 2", decl.Names[0].Name, values, err)
		}
		evaluated++
	}
	if evaluated != 2 {
		t.Fatal("missing count examples")
	}
}
