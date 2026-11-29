package interpreter

import "testing"

func TestConstantSubmissions(t *testing.T) {
	session := New()
	for _, source := range []string{
		"const A Type = int",
		"const next = func(x A) A { const saved = x; return saved + 1 }",
	} {
		if _, err := session.Eval(source); err != nil {
			t.Fatal(err)
		}
	}
	for _, source := range []string{"const answer = next(41)", "var legacy = answer"} {
		values, err := session.Eval(source)
		if err != nil || len(values) != 1 || values[0].Value != "42" {
			t.Fatalf("%s: %+v, %v", source, values, err)
		}
	}
	if _, err := session.Eval("const unfinished int = ?"); err == nil {
		t.Fatal("accepted an unfinished constant into the session")
	}
	values, err := session.Eval("next(legacy)")
	if err != nil || len(values) != 1 || values[0].Value != "43" {
		t.Fatalf("constant session lost accepted declarations: %+v, %v", values, err)
	}
}
