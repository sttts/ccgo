package typecheck

import (
	"io/fs"
	"os"
	"strings"
	"testing"
)

func TestRiemannStatementAndAllDependencies(t *testing.T) {
	files := map[string][]byte{}
	directory := os.DirFS("../web/riemann")
	if err := fs.WalkDir(directory, ".", func(name string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() {
			return err
		}
		source, err := fs.ReadFile(directory, name)
		files[name] = source
		return err
	}); err != nil {
		t.Fatal(err)
	}
	module, err := NewModule(files)
	if err != nil {
		t.Fatal(err)
	}
	for name, source := range files {
		if !strings.HasSuffix(name, ".ccgo") {
			continue
		}
		result := module.Check(name, source)
		if len(result.Diagnostics) != 0 {
			t.Errorf("%s: %+v", name, result.Diagnostics)
		}
		if name == "riemann.ccgo" {
			if result.Status != Incomplete || len(result.Goals) != 1 {
				t.Errorf("Riemann must have exactly its final proof goal: %s, goals=%d", result.Status, len(result.Goals))
			}
			if binding(t, result, "RiemannHypothesis").Status != Checked {
				t.Error("the Riemann statement must be checked")
			}
			if len(result.Goals) == 1 && strings.Contains(result.Goals[0].Expected, "…") {
				t.Errorf("the proof goal must remain readable: %s", result.Goals[0].Expected)
			}
		} else if result.Status != Checked || len(result.Goals) != 0 {
			t.Errorf("supporting file %s must be complete: %s, goals=%d", name, result.Status, len(result.Goals))
		}
	}

	// The hypotheses specify the mathematics; they are not already a proof of RH.
	invalid := strings.Replace(string(files["riemann.ccgo"]), "return ?", "return zetaLaws", 1)
	if result := module.Check("riemann.ccgo", []byte(invalid)); result.Status != Invalid || !hasCode(result, "type-mismatch") {
		t.Fatalf("a mathematical premise was accepted as the Riemann proof: %+v", result.Diagnostics)
	}
}
