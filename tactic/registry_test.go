package tactic

import (
	"testing"

	"github.com/sttts/ccgo/parser"
)

func TestRegistryIsFrozenAndFingerprintIsStable(t *testing.T) {
	impl := Implementation{ImportPath: "test/logic", Export: "Close", Version: APIVersion, ID: "close/v1", Parameters: []Category{Term}, Targets: []string{"wasm", "native"}, Handler: func(*Context, Arguments) error { return nil }}
	r, err := NewRegistry(impl)
	if err != nil {
		t.Fatal(err)
	}
	impl.Parameters[0] = BinderCategory
	impl.Targets[0] = "unsupported"
	got, ok := r.Lookup("test/logic", "Close")
	if !ok || got.Parameters[0] != Term {
		t.Fatal("registry retained caller-owned slices")
	}
	got.Parameters[0] = BinderCategory
	if other, _ := r.Lookup("test/logic", "Close"); other.Parameters[0] != Term {
		t.Fatal("lookup mutated registry")
	}
	got.Parameters = []Category{Term}
	got.Targets = []string{"native", "wasm"}
	r2, err := NewRegistry(got)
	if err != nil || r.Fingerprint() != r2.Fingerprint() {
		t.Fatal("inventory order changed fingerprint")
	}
	if _, err := NewRegistry(got, got); err == nil {
		t.Fatal("duplicate registration accepted")
	}
	got.Parameters = []Category{"Prop"}
	if _, err := NewRegistry(got); err == nil {
		t.Fatal("a logical type was accepted as a meta category")
	}
}

func TestLeanGoHostSyntaxIsImmutableAndKeepsScope(t *testing.T) {
	ident := &parser.Ident{Name: "p"}
	expr := ScopedSyntax(ident, 7)
	ident.Name = "changed"
	copy := expr.Syntax().(*parser.Ident)
	if copy.Name != "p" {
		t.Fatal("syntax was not copied")
	}
	copy.Name = "changed"
	call, marks := Apply(Ident("f"), expr).Snapshot()
	arg := call.(*parser.Call).Args[0].(*parser.Ident)
	if arg.Name != "p" || marks[arg] != 7 {
		t.Fatal("expression builder lost the caller's scope")
	}
	args := NewArguments([]Value{{Category: List(String), Items: []Value{{Category: String, Text: "original"}}}})
	value := args.At(0)
	value.Items[0].Text = "changed"
	if args.At(0).Items[0].Text != "original" {
		t.Fatal("argument snapshot was mutable")
	}
}
