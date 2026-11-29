package typecheck

import (
	"testing"
)

const naturalNumbers = `type Unit struct{}
type Nat sum { Zero Unit; Succ Nat }
var zero Nat = Nat{Zero: Unit{}}
var one Nat = Nat{Succ: zero}
var two Nat = Nat{Succ: one}
`

func TestRecordsDependentFieldsAndArrays(t *testing.T) {
	checked(t, `type Pair(A, B Type) struct { First A; Second B }
var pair Pair(int, string) = Pair(int, string){Second: "hello", First: 42}
var number int = pair.First
var text string = pair.Second
type Dynamic struct { T Type; Value T }
var d Dynamic = Dynamic{T: int, Value: 42}
var unpacked int = d.Value
type SizedVector(T Type) struct { N int; Values [N]T }
var vector SizedVector(int) = SizedVector(int){N: 3, Values: {1, 2, 3}}
var last int = vector.Values[2]
type EqualInt(n int) [n]int
var arithmetic EqualInt(last) = [3]int{1, 2, 3}
`)
}

func TestSumsAndGeneratedRecursors(t *testing.T) {
	checked(t, naturalNumbers+`type Either(A, B Type) sum { Left A; Right B }
var choice Either(int, string) = Either(int, string){Right: "hello"}
func Add(n Nat, m Nat) Nat {
 return Nat.Rec(func(Nat) Type { return Nat }, m,
  func(k Nat, ih Nat) Nat { return Nat{Succ: ih} }, n)
}
type Equal(T Type, x T, y T) func(P func(T) Prop, proof P(x)) P(y)
func Refl(T Type, x T) Equal(T, x, x) { return func(P func(T) Prop, proof P(x)) P(x) { return proof } }
var proof Equal(Nat, Add(one, one), two) = Refl(Nat, two)
`)
}

func TestGenericConstructorCasesPreservePayloadInDependentTypes(t *testing.T) {
	source := `package proof
type Box(A Type) sum { Mk A }
func Open(A Type, box Box(A)) A {
    switch box { case Box(A){Mk: value}: return value }
}
func OpenRec(A Type, box Box(A)) A {
    return Box.Rec(A, func(Box(A)) Type { return A }, func(x A) A { return x }, box)
}
func Law(A Type, x A, P func(A) Prop, p P(x)) P(Open(A, Box(A){Mk: x})) { return p }
func LawRec(A Type, x A, P func(A) Prop, p P(x)) P(OpenRec(A, Box(A){Mk: x})) { return p }
type Inner struct { Pad int; Flag bool }
type Middle struct { First Inner; Flag bool }
type Outer struct { X Middle }
type True = Prop struct {}
type False = Prop sum {}
func Claim(x Outer) Prop {
    switch x.X.Flag { case true: return False; case false: return True }
}
var x Outer = Outer{X: {First: {Pad: 0, Flag: true}, Flag: false}}
var viaMatch True = Law(Outer, x, Claim, True{})
var viaRec True = LawRec(Outer, x, Claim, True{})
`
	checked(t, source)
	result := Check("proof.ccgo", []byte(source+`
var impossible False = Law(Outer, x, Claim, True{})
var impossibleRec False = LawRec(Outer, x, Claim, True{})
`))
	if result.Status != Invalid || len(result.Diagnostics) != 2 || len(result.Goals) != 0 {
		t.Fatalf("expected only the two purported proofs to fail: %+v", result.Diagnostics)
	}
	for _, diagnostic := range result.Diagnostics {
		if diagnostic.Code != "type-mismatch" {
			t.Fatalf("expected a rejected proof type: %+v", result.Diagnostics)
		}
	}
	for _, name := range []string{"Open", "OpenRec", "Law", "LawRec", "viaMatch", "viaRec"} {
		if binding(t, result, name).Status != Checked {
			t.Fatalf("%s was rejected: %+v", name, result.Diagnostics)
		}
	}
}

const vectors = `type Vec(T Type; n Nat) sum {
 Nil Unit -> Vec(T, zero)
 Cons struct { N Nat; Head T; Tail Vec(T, N) } -> Vec(T, Nat{Succ: N})
}
`

func TestStructuralRecursionAndDependentPatterns(t *testing.T) {
	checked(t, naturalNumbers+vectors+`
func Add(n Nat, m Nat) Nat {
 switch n { case Nat{Zero: _}: return m; case Nat{Succ: k}: return Nat{Succ: Add(k, m)} }
}
func IsZero(n Nat) bool { switch n { case Nat{Zero: _}: return true; case Nat{Succ: _}: return false } }
func Head(T Type, n Nat, v Vec(T, Nat{Succ: n})) T {
 switch v { case Vec(T, Nat{Succ: n}){Cons: {Head: x, Tail: _}}: return x }
}
func Tail(T Type, n Nat, v Vec(T, Nat{Succ: n})) Vec(T, n) {
 switch v { case Vec(T, Nat{Succ: n}){Cons: {Head: _, Tail: tail}}: return tail }
}
var empty Vec(int, zero) = Vec(int, zero){Nil: Unit{}}
var single Vec(int, one) = Vec(int, one){Cons: {N: zero, Head: 42, Tail: empty}}
var value int = Head(int, zero, single)
type Array(n int) [n]int
var checkedValue Array(value - 42) = [0]int{}`)
}

func TestNestedPatternsAreExhaustive(t *testing.T) {
	checked(t, naturalNumbers+`func IsOne(n Nat) bool {
 switch n {
 case Nat{Zero: _}: return false
 case Nat{Succ: Nat{Zero: _}}: return true
 case Nat{Succ: Nat{Succ: _}}: return false
 }
}
func Pick(b bool, A Type, B Type) Type { switch b { case true: return A; case false: return B } }
var yes Pick(IsOne(one), int, string) = 42
var no Pick(IsOne(two), int, string) = "no"
`)
}

func TestNonStructuralAndMissingCasesAreRejected(t *testing.T) {
	for _, body := range []string{
		`func Loop(n Nat) Nat { return Loop(n) }`,
		`func Loop(n Nat) Nat { var self = Loop; return n }`,
		`func Loop(n Nat) Nat { switch n { case x: return Loop(x) } }`,
		`func Loop(n Nat) Nat { switch n { case Nat{Zero: _}: return n; case Nat{Succ: k}: return Loop(Nat{Succ: k}) } }`,
		`func Missing(n Nat) bool { switch n { case Nat{Zero: _}: return true } }`,
		`func NestedMissing(n Nat) bool { switch n { case Nat{Zero: _}: return true; case Nat{Succ: Nat{Zero: _}}: return false } }`,
	} {
		result := Check("bad.ccgo", []byte(naturalNumbers+body+"\nvar later = 42\n"))
		if result.Status != Invalid || binding(t, result, "later").Status != Checked {
			t.Fatalf("invalid recursion or coverage was accepted: %s: %+v", body, result.Diagnostics)
		}
	}
}

func TestUniversePolymorphism(t *testing.T) {
	checked(t, `func Identity(T Type(u), x T) T { return x }
var small int = Identity(42)
var large Type(1) = Identity(Type(0))
func Use(T Type(u), x T) T { return Identity(x) }
type Box(T Type(u)) struct { Value T }
var boxed Box(Type(1)) = Box(Type(1)){Value: Type(0)}
var universe Type(1) = boxed.Value
type UniverseAt Type(u)
var onlyLevelParameter Type(2) = UniverseAt(1)
`)
}

func TestMalformedDataCannotBecomeProofs(t *testing.T) {
	for _, source := range []string{
		`type Empty sum {}; var fake Empty = Empty{}`,
		`type R struct { X int; Y int }; var bad R = R{X: 1}`,
		`type R struct { X int }; var bad R = R{X: 1, X: 2}`,
		`type R struct { T Type; Value T }; var bad R = R{T: int, Value: false}`,
		`type Bad sum { Node func(Bad) int }`,
		`type Bad(T Type) sum { Node Bad(string) }`,
		`type Bad = Type struct { T Type }`,
		`var array = [2]int{1, 2}; var bad int = array[2]`,
		`func Invalid(u int) Type(1) { return Type(u) }`,
		`func Identity(T Type(u), x T) T { return x }; var bad = Identity(-1, int, 1)`,
		`func Choose(b bool, A Type, B Type) Type { switch b { case true: return A; case false: return B } }; type Bad(b bool) sum { Node Choose(b, func(Bad(b)) int, int) }`,
		`type Bad sum { Node struct { Value Bad; Impossible (func(x Bad) Type { switch x {} })(Value) } }`,
	} {
		result := Check("invalid.ccgo", []byte(source+"\nvar later = 42\n"))
		if result.Status != Invalid || binding(t, result, "later").Status != Checked {
			t.Fatalf("invalid data accepted or stopped later checking: %s: %+v", source, result.Diagnostics)
		}
	}
}

func TestPropositionalRecordsRestrictElimination(t *testing.T) {
	checked(t, `type And(P, Q Prop) = Prop struct { Left P; Right Q }
func Left(P, Q Prop, both And(P, Q)) P { return both.Left }
type Exists(T Type, P func(T) Prop) = Prop struct { Witness T; Proof P(Witness) }
`)
	source := `type Exists(T Type, P func(T) Prop) = Prop struct { Witness T; Proof P(Witness) }
func Extract(T Type, P func(T) Prop, proof Exists(T, P)) T { return proof.Witness }
`
	result := Check("proof.ccgo", []byte(source))
	if result.Status != Invalid || !hasCode(result, "prop-elimination") {
		t.Fatal("a propositional existential exposed computational data")
	}
}

func TestIndexedRecursorsAndMultipleRecursiveFields(t *testing.T) {
	checked(t, naturalNumbers+vectors+`
func Length(T Type, n Nat, v Vec(T, n)) Nat {
 return Vec.Rec(T, func(n Nat, v Vec(T, n)) Type { return Nat }, zero,
  func(n Nat, head T, tail Vec(T, n), ih Nat) Nat { return Nat{Succ: ih} }, n, v)
}
type Tree(T Type) sum { Leaf T; Node struct { Left Tree(T); Right Tree(T) } }
func Size(T Type, tree Tree(T)) Nat {
 return Tree.Rec(T, func(Tree(T)) Type { return Nat },
  func(x T) Nat { return one },
  func(left Tree(T), right Tree(T), ihLeft Nat, ihRight Nat) Nat { return Nat{Succ: ihLeft} }, tree)
}
var empty Vec(int, zero) = Vec(int, zero){Nil: Unit{}}
var single Vec(int, one) = Vec(int, one){Cons: {N: zero, Head: 42, Tail: empty}}
type Same(T Type, x T, y T) func(P func(T) Prop, proof P(x)) P(y)
func Refl(T Type, x T) Same(T, x, x) { return func(P func(T) Prop, proof P(x)) P(x) { return proof } }
var length Same(Nat, Length(int, one, single), one) = Refl(Nat, one)
var size Same(Nat, Size(int, Tree(int){Node: {Left: Tree(int){Leaf: 1}, Right: Tree(int){Leaf: 2}}}), two) = Refl(Nat, two)
`)
}

func TestPositiveFunctionFieldsGenerateFunctionHypotheses(t *testing.T) {
	checked(t, naturalNumbers+`
type W sum { Leaf Unit; Node func(bool) W }
func LeftDepth(tree W) Nat {
 return W.Rec(func(W) Type { return Nat }, zero,
  func(children func(bool) W, ih func(bool) Nat) Nat { return Nat{Succ: ih(false)} }, tree)
}
var leaf W = W{Leaf: Unit{}}
var branch W = W{Node: func(bool) W { return leaf }}
type Same(T Type, x T, y T) func(P func(T) Prop, proof P(x)) P(y)
func Refl(T Type, x T) Same(T, x, x) { return func(P func(T) Prop, proof P(x)) P(x) { return proof } }
var proof Same(Nat, LeftDepth(branch), one) = Refl(Nat, one)
`)
}

func TestEqualityEliminationAndImpossibleIndices(t *testing.T) {
	checked(t, `type Equal(T Type; x T, y T) = Prop sum {
 Refl struct { Value T } -> Equal(T, Value, Value)
}
type False = Prop sum {}
func Transport(T Type, P func(T) Type, x T, y T, eq Equal(T, x, y), value P(x)) P(y) {
 switch eq { case Equal(T, x, y){Refl: {Value: _}}: return value }
}
func NoConfusion(eq Equal(bool, true, false)) False { switch eq {} }
func Absurd(T Type, impossible False) T { switch impossible {} }
`)
	for _, source := range []string{
		`type Or(P, Q Prop) = Prop sum { Left P; Right Q }; func Observe(P, Q Prop, proof Or(P, Q)) bool { switch proof { case Or(P, Q){Left: _}: return true; case Or(P, Q){Right: _}: return false } }`,
		`type Exists(T Type, P func(T) Prop) = Prop sum { Intro struct { Value T; Proof P(Value) } }; func Extract(T Type, P func(T) Prop, proof Exists(T, P)) T { return Exists.Rec(T, P, func(Exists(T, P)) Type { return T }, func(x T, p P(x)) T { return x }, proof) }`,
	} {
		if result := Check("bad-prop.ccgo", []byte(source)); result.Status != Invalid {
			t.Fatalf("computational observation of a proof was accepted: %+v", result)
		}
	}
}

func TestLocalInductivesCaptureTheirEnvironment(t *testing.T) {
	checked(t, `func Box(T Type) Type { type Local sum { Value T }; return Local }
var boxed Box(int) = Box(int){Value: 42}
`)
	result := Check("capture.ccgo", []byte(`func Box(T Type) Type { type Local sum { Value T }; return Local }
var wrong Box(string) = Box(int){Value: 42}
`))
	if result.Status != Invalid {
		t.Fatal("local inductives lost captured type arguments")
	}
}

func TestPositiveNestedContainersAndNegativeParameters(t *testing.T) {
	checked(t, naturalNumbers+`type List(T Type) sum { Nil Unit; Cons struct { Head T; Tail List(T) } }
type Tree sum { Leaf Unit; Branch List(Tree) }
var leaf Tree = Tree{Leaf: Unit{}}
var tree Tree = Tree{Branch: List(Tree){Cons: {Head: leaf, Tail: List(Tree){Nil: Unit{}}}}}
type ArrayTree sum { Leaf Unit; Branch [1]ArrayTree }
type Cover(T Type) = Prop struct { Value T }
type CoveredTree sum { Branch Cover(CoveredTree) }
func Leftmost(tree ArrayTree) ArrayTree {
 switch tree { case ArrayTree{Leaf: _}: return tree; case ArrayTree{Branch: children}: return Leftmost(children[0]) }
}
`)
	for _, source := range []string{
		`type Negative(T Type) sum { Value func(T) int }; type Bad sum { Node Negative(Bad) }`,
		`type Hidden(T Type) = Prop struct { Value func(T) int }; type Bad sum { Node Hidden(Bad) }`,
	} {
		if result := Check("positivity.ccgo", []byte(source)); result.Status != Invalid {
			t.Fatal("a negative recursive occurrence was accepted")
		}
	}
}

func TestProofWitnessesStayHiddenThroughOrdinaryContainers(t *testing.T) {
	for _, extraction := range []string{
		`func Extract(value Wrapper) bool { switch value { case Wrapper{Node: {Witness: x}}: return x } }`,
		`func Extract(value Wrapper) bool { return Wrapper.Rec(func(Wrapper) Type { return bool }, func(x bool) bool { return x }, value) }`,
	} {
		result := Check("hidden.ccgo", []byte(`type Hidden = Prop struct { Witness bool }
type Wrapper sum { Node Hidden }
`+extraction))
		if result.Status != Invalid {
			t.Fatalf("propositional witness leaked through a data wrapper: %+v", result)
		}
	}
	checked(t, `type Exists(T Type, P func(T) Prop) = Prop struct { Witness T; Proof P(Witness) }
func Map(T Type, P func(T) Prop, Q func(T) Prop, f func(x T, p P(x)) Q(x), proof Exists(T, P)) Exists(T, Q) {
 switch proof { case Exists(T, P){Witness: x, Proof: p}: return Exists(T, Q){Witness: x, Proof: f(x, p)} }
}`)
}

func TestRecursiveUniversesAreRecheckedAfterInference(t *testing.T) {
	checked(t, `type Large sum { Universe Type; Child struct { Value Large } }
var universe Large = Large{Universe: int}
var child Large = Large{Child: {Value: universe}}
type List(T Type(u)) sum { Nil struct{}; Cons struct { Head T; Tail List(T) } }
var list List(Large) = List(Large){Cons: {Head: child, Tail: List(Large){Nil: {}}}}
`)
	for _, source := range []string{
		`type Small(T Type) struct { Value T }; type Large sum { Universe Type; Child Small(Large) }`,
		`type Small(T Type) struct { Value T }; type Large = Type(1) sum { Universe Type; Child Small(Large) }`,
	} {
		result := Check("universe.ccgo", []byte(source))
		if result.Status != Invalid || !hasCode(result, "type-mismatch") {
			t.Fatalf("a recursive type bypassed its final universe: %+v", result.Diagnostics)
		}
	}
}

func TestPropositionalProjectionCannotHideAWitnessInItsType(t *testing.T) {
	result := Check("existential.ccgo", []byte(`type Exists(T Type, P func(T) Prop) = Prop struct { Witness T; Proof P(Witness) }
func Bad(T Type, P func(T) Prop, proof Exists(T, P), x T) Prop {
    var escaped = proof.Proof
    return P(x)
}`))
	if result.Status != Invalid || !hasCode(result, "prop-elimination") {
		t.Fatalf("a proof projection exposed a forbidden witness in its type: %+v", result.Diagnostics)
	}
}

func TestDataHolesExposeExpectedTypesAndPatternBindings(t *testing.T) {
	result := Check("goals.ccgo", []byte(naturalNumbers+`func Pred(n Nat) Nat {
 switch n { case Nat{Zero: _}: return zero; case Nat{Succ: k}: return ? }
}`))
	if result.Status != Incomplete || len(result.Diagnostics) != 0 || len(result.Goals) != 1 || result.Goals[0].Expected != "Nat" {
		t.Fatalf("bad constructor-pattern goal: %+v", result)
	}
	found := false
	for _, local := range result.Goals[0].Context {
		found = found || local.Name == "k" && local.Type == "Nat"
	}
	if !found {
		t.Fatal("the predecessor is missing from the hole context")
	}
}

func TestNonStructuralRecursionReportsTheCallOnce(t *testing.T) {
	result := Check("loop.ccgo", []byte(naturalNumbers+`func Loop(n Nat) Nat { return Loop(n) }`))
	if result.Status != Invalid || len(result.Diagnostics) != 1 || !hasCode(result, "non-structural-recursion") {
		t.Fatalf("expected one diagnostic at the recursive call: %+v", result.Diagnostics)
	}
}

func TestRecursiveArgumentCannotComeFromAnUnrelatedFunctionField(t *testing.T) {
	result := Check("contradiction.ccgo", []byte(`package proof
type False func(P Prop) P
type Empty = Prop sum {}
type D = Prop sum {
    Wrap struct { Box struct { Children [0]D; Id func(P Prop, p P) P } }
}
func Loop(t D) False {
    switch t {
    case D{Wrap: {Box: b}}:
        return Loop(b.Id(D, t))
    }
}
func Identity(P Prop, p P) P { return p }
var node D = D{Wrap: {Box: {Children: [0]D{}, Id: Identity}}}
var contradiction False = Loop(node)
var impossible Empty = contradiction(Empty)
`))
	if result.Status != Invalid || !hasCode(result, "non-structural-recursion") {
		t.Fatalf("expected a diagnostic at the recursive call: %s: %+v", result.Status, result.Diagnostics)
	}
	if binding(t, result, "node").Status != Checked || binding(t, result, "impossible").Status == Checked {
		t.Fatalf("the node should check and the purported proof should fail: %+v", result.Diagnostics)
	}
}

func TestStructuralRecursionFollowsStoredChildren(t *testing.T) {
	checked(t, `type Unit struct{}
type Tree sum { Leaf Unit; Branch struct { Box struct { Children [1]Tree } } }
func Depth(tree Tree) int {
    switch tree {
    case Tree{Leaf: _}:
        return 0
    case Tree{Branch: {Box: {Children: children}}}:
        var child = children[0]
        return 1 + Depth(child)
    }
}
var leaf = Tree{Leaf: Unit{}}
var branch = Tree{Branch: {Box: {Children: [1]Tree{leaf}}}}
var proof [Depth(branch) - 1]int = [0]int{}
`)
}
