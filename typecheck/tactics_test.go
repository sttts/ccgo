package typecheck

import (
	stdcontext "context"
	"errors"
	"strings"
	"testing"

	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/tactic"
)

func TestLeanGoCheckedProofs(t *testing.T) {
	for name, source := range map[string]string{
		"functional if":           `var f func(bool) int = by { refine(func(b bool) int { return if b { ? } else { 0 } }); exact(42) }`,
		"functional switch":       naturalNumbers + `var f func(Nat) Nat=by { refine(func(n Nat) Nat { return switch n { case Nat{Zero: _}: zero; case Nat{Succ: k}: ? } }); exact(k) }`,
		"short assignment":        `var y bool=true; var f func(int) int=by { refine(func(x int) int { y:=x; y++; return ? }); exact(y) }`,
		"loop assignment":         `var f func(int) int=by { refine(func(x int) int { for i:=0; false; i++ { x++ }; return ? }); exact(x) }`,
		"structural loop":         naturalNumbers + `var f func(Nat) int=by { refine(func(n Nat) int { for { switch n { case Nat{Zero:_}: return ?; case Nat{Succ:k}: n=k } } }); exact(0) }`,
		"branch assignment":       `var f func(bool) int=by { refine(func(b bool) int { var x=0; if b { x=1 }; return ? }); exact(x) }`,
		"deferred assignment":     `var f func(int) int=by { refine(func(x int) int { x=?; return x }); exact(42) }`,
		"deferred declaration":    `var f func() int=by { refine(func() int { var x int=?; return x }); exact(42) }`,
		"local type context":      `func Local() func(int) int { var A Type=int; return func(x A) A { return by { exact(x) } } }`,
		"nested quotation shadow": `tactic Make(p Term) { refine(func(p int) int { return by { exact(p) } }) }; var f func(int) int = by { Make(42) }`,
		"local command name":      `theorem Id(P Prop, exact P) P by { assumption() }; theorem Other(P Prop, exact P) P by { exact(exact) }`,
		"refine record":           `type Pair struct { X int; Y int }; var X int = 0; var p Pair = by { refine(Pair{X: ?, Y: ?}); allGoals(by { exact(21) }) }`,
		"refine local":            `var q int = 0; var f func() int = by { refine(func() int { var q int = 42; return ? }); exact(q) }`,
		"refine pattern":          naturalNumbers + `var f func(Nat) Nat = by { refine(func(n Nat) Nat { switch n { case Nat{Zero: _}: return zero; case Nat{Succ: k}: return ? } }); exact(k) }`,
		"dependent open apply":    `func Pick(A Type, x A) int { return 42 }; var n int = by { apply(Pick); focus("x", by { exact(42) }) }`,
		"default host":            `import "ccgo/goccgo"; extern tactic GoId() = goccgo.Bind("github.com/sttts/ccgo/goccgo", "Identity"); theorem Id(P Prop) func(P) P by { GoId() }`,
		"ordinary":                `lemma MP(P, Q Prop, pq func(P) Q, p P) Q { return pq(p) }`,
		"identity":                `theorem Identity(P Prop) func(P) P by { intro(p); exact(p) }`,
		"fixed arity":             `var id func(T Type, value T) T = by { intro(T, value); exact(value) }; var n int = id(42)`,
		"nested lists":            `var keep func(P Prop) func(P) P = by { intro(P); intro(p); exact(p) }`,
		"refine lambda":           `theorem Identity(P Prop) func(P) P by { refine(func(p P) P { return ? }); exact(p) }`,
		"refine hole":             `var n int = by { ?; exact(42) }`,
		"data":                    `var n int = by { exact(42) }`,
		"apply":                   `theorem MP(P, Q Prop, pq func(P) Q, p P) Q by { apply(pq); exact(p) }`,
		"inferred apply":          `func Id(A Type, a A) A { return a }; var n int = by { apply(Id); exact(42) }`,
		"have":                    `theorem Compose(P, Q, R Prop, pq func(P) Q, qr func(Q) R) func(P) R by { intro(p); have(q, Q, by { exact(pq(p)) }); exact(qr(q)) }`,
		"show":                    `theorem Identity(P Prop, p P) P by { show(P); exact(p) }`,
		"assumption":              `theorem Identity(P Prop, p P) P by { assumption() }`,
		"backtracking":            `theorem Identity(P Prop) func(P) P by { first(by { intro(p); fail("backtrack") }, by { intro(q); exact(q) }) }`,
		"try rollback":            `var n int = by { try(by { exact(true) }); exact(42) }`,
		"private tactic":          `tactic Identity() { intro(p); exact(p) }; theorem Id(P Prop) func(P) P by { Identity() }`,
		"binder param":            `tactic Introduce(name Binder) { intro(name) }; theorem Id(P Prop) func(P) P by { Introduce(p); exact(p) }`,
		"term param":              `tactic Solve(e Term) { exact(e) }; theorem Id(P Prop, p P) P by { Solve(p) }`,
		"delayed params":          `tactic Otherwise(a Tactics, b Tactics) { first(a, b) }; var n int = by { Otherwise(by { exact(true) }, by { exact(42) }) }`,
		"all goals":               `func Add(a, b int) int { return a+b }; var n int = by { apply(Add); allGoals(by { exact(21) }) }`,
		"focus labels":            `func Add(a, b int) int { return a+b }; var n int = by { apply(Add); focus("b", by { exact(22) }); exact(20) }`,
		"nested by":               `var n int = by { exact(by { exact(42) }) }`,
		"global helper":           `func Value() int { return 42 }; tactic Close() { exact(Value()) }; func Test(Value int) int by { Close() }`,
	} {
		t.Run(name, func(t *testing.T) {
			r := Check("proof.ccgo", []byte(source))
			if r.Status != Checked || len(r.Goals) != 0 || len(r.Diagnostics) != 0 {
				t.Fatalf("status %s; goals %+v; diagnostics %+v", r.Status, r.Goals, r.Diagnostics)
			}
		})
	}
}

func TestLeanGoCheckedTermsUseTheSharedEvaluator(t *testing.T) {
	source := []byte(`var answer int = by { refine(?); exact(42) }`)
	r := Check("proof.ccgo", source)
	if r.Status != Checked {
		t.Fatalf("%s: %+v", r.Status, r.Diagnostics)
	}
	values, err := r.Evaluate(r.File.Items[0].Range())
	if err != nil || len(values) != 1 || values[0].Value != "42" {
		t.Fatalf("evaluation: %+v, %v", values, err)
	}
	for _, info := range r.Infos {
		if info.Span.End.Offset-info.Span.Start.Offset == 1 && string(source[info.Span.Start.Offset:info.Span.End.Offset]) == "?" {
			values, err := r.Evaluate(info.Span)
			if err != nil || len(values) != 1 || values[0].Value != "42" {
				t.Fatalf("solved goal evaluation: %+v, %v", values, err)
			}
			return
		}
	}
	t.Fatal("missing solved goal information")
}

func TestLeanGoPreservesGenericConstructorPayloads(t *testing.T) {
	source := `package proof
type Box(A Type) sum { Mk A }
func Open(A Type, box Box(A)) A by {
    refine(switch box { case Box(A){Mk: value}: ? })
    exact(value)
}
func Law(A Type, x A, P func(A) Prop, p P(x)) P(Open(A, Box(A){Mk: x})) { return p }
type Inner struct { Pad int; Flag bool }
type Middle struct { First Inner; Flag bool }
type Outer struct { X Middle }
type True = Prop struct {}
type False = Prop sum {}
func Claim(x Outer) Prop {
    switch x.X.Flag { case true: return False; case false: return True }
}
var x Outer = Outer{X: {First: {Pad: 0, Flag: true}, Flag: false}}
var valid True = by { exact(Law(Outer, x, Claim, True{})) }
`
	checked(t, source)
	result := Check("proof.ccgo", []byte(source+`
var impossible False = by { exact(Law(Outer, x, Claim, True{})) }
`))
	if result.Status != Invalid || len(result.Diagnostics) != 1 || binding(t, result, "valid").Status != Checked {
		t.Fatalf("generic payload changed during tactic materialization: %+v", result.Diagnostics)
	}
}

func TestLeanGoRejectsUnsoundOrMalformedProofs(t *testing.T) {
	for name, source := range map[string]string{
		"nondecreasing filled loop": naturalNumbers + `var f func(Nat) int=by { refine(func(n Nat) int { for { switch n { case Nat{Zero:_}: return 0; case Nat{Succ:k}: n=? } } }); exact(n) }`,
		"nonstructural loop":        `var f func(int) int=by { refine(func(x int) int { for i:=0; i<3; i++ { x++ }; return ? }); exact(x) }`,
		"refine duplicate param":    `var f func(int,int) int = by { refine(func(x int,x int) int {return x}) }`,
		"refine duplicate var":      `var f func(int) int = by { refine(func(x int) int {var x int=42; return x}) }`,
		"Prop elimination":          `type Exists(T Type, P func(T) Prop) = Prop struct { Witness T; Proof P(Witness) }; func Extract(T Type, P func(T) Prop, proof Exists(T,P)) T by { exact(proof.Witness) }`,
		"self proof":                `theorem Bad(P Prop) P by { exact(Bad(P)) }`,
		"intrinsic term":            `import "ccgo/goccgo"; var n = goccgo.Bind`,
		"data theorem":              `theorem Bad() int by { exact(42) }`,
		"multiple results":          `theorem Bad(P Prop, p P) (P, P) { return p, p }`,
		"missing body":              `theorem Bad(P Prop) P`,
		"unknown expected":          `by { exact(42) }`,
		"wrong exact":               `var n int = by { exact(true) }`,
		"exact hole":                `var n int = by { exact(?) }`,
		"partial intro":             `var id func(T Type, x T) T = by { intro(T) }`,
		"duplicate intro":           `var id func(T Type, x T) T = by { intro(x, x) }`,
		"show mismatch":             `var n int = by { show(bool); exact(42) }`,
		"have not Prop":             `var n int = by { have(x, int, 42); exact(42) }`,
		"have self":                 `theorem Bad(P Prop) P by { have(p, P, p); exact(p) }`,
		"private capture":           `tactic Bad(e Term) { intro(p); exact(e) }; theorem BadProof(P Prop) func(P) P by { Bad(p) }`,
		"private name leak":         `tactic Introduce() { intro(p) }; theorem Bad(P Prop) func(P) P by { Introduce(); exact(p) }`,
		"binder before intro":       `tactic Bad(name Binder) { exact(name) }; theorem Nope(P Prop) P by { Bad(p) }`,
		"tactic as evidence":        `tactic Close() { assumption() }; var n int = Close`,
		"tactic arity":              `tactic Close(e Term) { exact(e) }; var n int = by { Close() }`,
		"metatype confusion":        `tactic Close(e Binder) { first(e) }`,
		"unknown command":           `tactic Bad() { admit() }`,
		"stale focus":               `var n int = by { exact(42); focus("goal", by { exact(42) }) }`,
		"first empty":               `var n int = by { first() }`,
		"ordinary no inference":     `func Pick(A Type, x A) int { return 42 }; var n int = by { exact(Pick(?)) }`,
	} {
		t.Run(name, func(t *testing.T) {
			r := Check("proof.ccgo", []byte(source))
			if r.Status != Invalid || len(r.Diagnostics) == 0 {
				t.Fatalf("status %s; goals %+v; diagnostics %+v", r.Status, r.Goals, r.Diagnostics)
			}
		})
	}
}

func TestLeanGoTacticPackagesAndDefinitionScopes(t *testing.T) {
	for _, imported := range []string{`import "example/proof/logic"`, `import l "example/proof/logic"`, `import . "example/proof/logic"`} {
		name := "logic.Close"
		if strings.Contains(imported, "import l ") {
			name = "l.Close"
		}
		if strings.Contains(imported, "import . ") {
			name = "Close"
		}
		m, err := NewModule(map[string][]byte{
			"ccgo.mod":         []byte("module example/proof\n"),
			"logic/logic.ccgo": []byte(`package logic; func helper() int { return 42 }; tactic Close() { exact(helper()) }`),
			"main.ccgo":        []byte(`package proof; ` + imported + `; func Answer(helper int) int by { ` + name + `() }`),
		})
		if err != nil {
			t.Fatal(err)
		}
		source, _ := m.Source("main.ccgo")
		r := m.Check("main.ccgo", source)
		if r.Status != Checked || len(r.Diagnostics) > 0 {
			t.Fatalf("%s: %s %+v", imported, r.Status, r.Diagnostics)
		}
		for _, info := range r.Infos {
			if info.Span.Start.Filename != "main.ccgo" {
				t.Fatal("definition-owned source information leaked into caller")
			}
		}
	}
}

func TestLeanGoContextualAssignments(t *testing.T) {
	c := &checker{result: &Result{}, k: &kernel{Remaining: 100000}}
	s := newProofSession(c)
	env := c.prelude()
	x := variable{ID: c.fresh(), Name: "x", Type: primitive("int")}
	env = env.add(&symbol{variable: x, value: x, status: Checked, typeState: Checked})
	g := s.newGoal(parser.Span{}, primitive("int"), env, nil, "")
	ref := goalRef(g)
	fn := &functionValue{Type: c.functionType([]parameter{x}, primitive("int")), Body: ref}
	instantiated := c.k.Reduce(&application{Function: fn, Args: []term{literal{Type: "int", Text: "42"}}})
	if err := s.assign(g, x); err != nil {
		t.Fatal(err)
	}
	if display(c.k.Reduce(instantiated)) != "42" {
		t.Fatal("a postponed assignment lost its use-site substitution")
	}
	for _, kind := range []string{"scope", "universe", "occurs"} {
		g := s.newGoal(parser.Span{}, universe(1), env, nil, "")
		var candidate term = variable{ID: c.fresh(), Name: "escaped", Type: universe(1)}
		if kind == "universe" {
			candidate = universe(1)
		}
		if kind == "occurs" {
			candidate = goalRef(g)
		}
		if s.assign(g, candidate) == nil || g.Value != nil {
			t.Errorf("invalid %s assignment accepted", kind)
		}
	}
}

func TestLeanGoNestedQuotationKeepsItsLexicalBinder(t *testing.T) {
	source := []byte(`tactic Make(p Term) { refine(func(p int) int { return by { exact(p) } }) }; var f func(int) int = by { Make(42) }`)
	r, env := checkSource("proof.ccgo", source, environment{}, nil, CheckOptions{})
	if r.Status != Checked {
		t.Fatalf("%s: %+v", r.Status, r.Diagnostics)
	}
	k := &kernel{Remaining: 100000}
	value := k.Reduce(&application{Function: env.lookup("f").value, Args: []term{literal{Type: "int", Text: "7"}}})
	if display(value) != "7" {
		t.Fatalf("metalevel parameter captured a lambda binder: %s", display(value))
	}
}

func TestLeanGoHostReceivesOriginalQuotedSource(t *testing.T) {
	r, err := tactic.NewRegistry(tactic.Implementation{ImportPath: "test/logic", Export: "Close", Version: tactic.APIVersion, ID: "source/v1", Targets: []string{"native", "wasm"}, Parameters: []tactic.Category{tactic.Term}, Handler: func(ctx *tactic.Context, args tactic.Arguments) error {
		arg := args.At(0)
		if !strings.Contains(arg.Source, "/* caller */") {
			return errors.New("caller comment lost")
		}
		return ctx.Exact(arg.Expr)
	}})
	if err != nil {
		t.Fatal(err)
	}
	result := CheckWithOptions("proof.ccgo", []byte(`import "ccgo/goccgo"; extern tactic Close(e Term)=goccgo.Bind("test/logic","Close"); var n int=by { Close(/* caller */42) }`), CheckOptions{Registry: r})
	if result.Status != Checked {
		t.Fatalf("%s: %+v", result.Status, result.Diagnostics)
	}
}

func TestLeanGoObligationsRemainVisible(t *testing.T) {
	for name, source := range map[string]string{
		"empty":               `var n int = by { }`,
		"explicit hole":       `var n int = by { ? }`,
		"discarded proof":     `theorem Keep(P, Q Prop, p P) P by { have(q, Q, by { ? }); exact(p) }`,
		"apply type argument": `func Pick(A Type, x A) int { return 42 }; var n int = by { apply(Pick) }`,
	} {
		t.Run(name, func(t *testing.T) {
			r := Check("proof.ccgo", []byte(source))
			if r.Status != Incomplete || len(r.Goals) == 0 || len(r.Diagnostics) != 0 {
				t.Fatalf("status %s; goals %+v; diagnostics %+v", r.Status, r.Goals, r.Diagnostics)
			}
		})
	}
}

func TestLeanGoHostTransactionsAndLifetimes(t *testing.T) {
	var saved *tactic.Context
	registry, err := tactic.NewRegistry(
		tactic.Implementation{ImportPath: "test/logic", Export: "Identity", Version: tactic.APIVersion, ID: "identity/v1", Targets: []string{"native", "wasm"}, Handler: func(ctx *tactic.Context, _ tactic.Arguments) error {
			saved = ctx
			p := ctx.FreshBinder("p")
			if err := ctx.Intro(p); err != nil {
				return err
			}
			return ctx.Exact(tactic.Ref(p))
		}},
		tactic.Implementation{ImportPath: "test/logic", Export: "Failure", Version: tactic.APIVersion, ID: "fail/v1", Targets: []string{"native", "wasm"}, Handler: func(ctx *tactic.Context, _ tactic.Arguments) error {
			if err := ctx.Intro(ctx.FreshBinder("p")); err != nil {
				return err
			}
			return errors.New("deliberate failure")
		}},
		tactic.Implementation{ImportPath: "test/logic", Export: "Panic", Version: tactic.APIVersion, ID: "panic/v1", Targets: []string{"native", "wasm"}, Handler: func(ctx *tactic.Context, _ tactic.Arguments) error { panic("broken host") }},
	)
	if err != nil {
		t.Fatal(err)
	}
	prefix := `import "ccgo/goccgo"
extern tactic Native() = goccgo.Bind("test/logic", "Identity")
extern tactic Broken() = goccgo.Bind("test/logic", "Failure")
extern tactic Panics() = goccgo.Bind("test/logic", "Panic")
`
	r := CheckWithOptions("proof.ccgo", []byte(prefix+`theorem Id(P Prop) func(P) P by { first(by { Broken() }, by { Native() }) }`), CheckOptions{Registry: registry})
	if r.Status != Checked {
		t.Fatalf("%s: %+v", r.Status, r.Diagnostics)
	}
	if saved == nil || saved.Exact(tactic.Integer(42)) == nil {
		t.Fatal("expired context accepted")
	}
	r = CheckWithOptions("proof.ccgo", []byte(prefix+`var n int = by { first(by { Panics() }, by { exact(42) }) }`), CheckOptions{Registry: registry})
	if r.Status != Invalid || !strings.Contains(r.Diagnostics[0].Message, "panic") {
		t.Fatalf("panic hidden by first: %+v", r)
	}
	r = Check("proof.ccgo", []byte(prefix+`theorem Id(P Prop) func(P) P by { Native() }`))
	if r.Status != Invalid || !strings.Contains(r.Diagnostics[0].Message, "not linked") {
		t.Fatalf("missing host: %+v", r.Diagnostics)
	}
}

func TestLeanGoLimitsAreNotRolledBack(t *testing.T) {
	source := []byte(`var n int = by { first(by { fail("a") }, by { fail("b") }, by { exact(42) }) }`)
	r := CheckWithOptions("proof.ccgo", source, CheckOptions{Limits: Limits{Steps: 4}})
	if r.Status != Invalid || len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "tactic-interrupted" {
		t.Fatalf("fuel was refunded: %+v", r)
	}
	ctx, cancel := stdcontext.WithCancel(stdcontext.Background())
	cancel()
	r = CheckWithOptions("proof.ccgo", []byte(`var n int = by { exact(42) }`), CheckOptions{Context: ctx})
	if r.Status != Invalid || !strings.Contains(r.Diagnostics[0].Message, "canceled") {
		t.Fatalf("cancellation ignored: %+v", r)
	}
	r = CheckWithOptions("proof.ccgo", []byte(`var n int=by { first(by { ?; fail("a") }, by { ?; exact(42) }) }`), CheckOptions{Limits: Limits{Goals: 2}})
	if r.Status != Invalid || r.Diagnostics[0].Code != "tactic-interrupted" {
		t.Fatal("backtracking refunded goal allocations")
	}
}
