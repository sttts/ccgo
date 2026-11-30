# ccgo — Calculus of Constructions in Go-like syntax

ccgo expresses the Calculus of Constructions in syntax inspired by Go.
Inductive types and their automatically generated dependent eliminators
extend that core to the Calculus of Inductive Constructions (CIC).

ccgo is an independent language with pure, terminating computations and
immutable values. Go provides familiar surface syntax. Compatibility with
existing Go programs, generics and interfaces is outside the language's
scope.

The language provides:

- First-class types
- Type constructors
- Polymorphic functions
- Dependent types
- Dependent function types
- Product and sum types
- Inductive types
- Automatically generated dependent eliminators
- Propositions and proofs
- A hierarchy of universes
- Definitional equality
- Pure, terminating computation
- Lean Go: proof declarations and goal-directed tactics

## Lean Go keywords

The tactic extension is called **Lean Go**. For proofs, `func`, `theorem`,
`lemma` and `corollary` declare the same ordinary functions with the same
types, calls and evaluation. The three proof labels additionally require one
proposition result in `Prop`. All four accept ordinary bodies or `by { ... }`,
which constructs a term against an expected type.
`tactic` defines a scoped elaboration-time program, while
`extern tactic` binds one to a statically linked GoCCGo handler. These programs
construct ordinary checked terms and introduce no axioms. Function argument
lists retain their fixed Go-style arity. See [TACTICS.md](TACTICS.md) for the
initial vocabulary, scoped syntax categories, imports, host API and IDE states.


## 1. Universes

Types are themselves expressions and have types.

```go
int     // : Type(0)
string  // : Type(0)
bool    // : Type(0)

Type(0) // : Type(1)
Type(1) // : Type(2)
Type(2) // : Type(3)
```

`Type` is shorthand for `Type(0)`.

A type can also describe what would count as evidence for a claim.
Proving the claim then means constructing a value of that type, and
checking the proof means checking the value's type. A type used this way
is called a proposition; its values are proofs.

ccgo groups propositions in a separate universe, `Prop`:

```go
Prop    // : Type(0)
```

This distinction lets the compiler recognize values used only as
evidence and erase them after checking. Ordinary data remains in the
`Type` universes. [Section 18](#18-propositions) develops this logical
reading using products, sums and functions.

`Sort` provides a common notation for definitions, such as dependent
eliminators, that work with both propositions and data types:

```go
Sort(0) // Prop
Sort(1) // Type(0)
Sort(2) // Type(1)
```

Universe levels may themselves be parameters of definitions.
Universe parameters can generally be inferred by the compiler.


## 2. Product Types

Product types use Go-style struct syntax.

```go
// Point is a product of two integers.
type Point struct {
    X int
    Y int
}

const p Point = Point{X: 1, Y: 2}
```

The empty product is the unit type.

```go
// Unit has exactly one inhabitant.
type Unit struct{}

const unit Unit = Unit{}
```


## 3. Sum Types

Sum types are introduced using the `sum` keyword.

```go
// Value is either an integer or a string.
type Value sum {
    Int    int
    String string
}

const a Value = Value{Int: 42}
const b Value = Value{String: "hello"}
```

A sum literal must specify exactly one alternative.

The empty sum has no inhabitants.

```go
// Empty is an uninhabited type.
type Empty sum {}
```

Sum types have no implicit zero value.


## 4. Function Types

Function types and calls use Go-style parameter lists.

```go
// F is a non-dependent function type.
type F func(int) int

const f F = func(x int) int {
    return x + 1
}

const x int = f(42)
```

Multiple parameters belong to one parameter list and are supplied in a
single call, subject to argument inference. Parameter lists retain their
arity; there is no implicit currying or partial application.

```go
// Add takes two arguments in one call.
type Add func(int, int) int

const add Add = func(x int, y int) int {
    return x + y
}

const result int = add(1, 2)
```

Functions may explicitly return functions, as in Go. This is a distinct
function type with a separate call for each parameter list.

```go
// MakeAdder returns a function that adds a fixed integer.
type MakeAdder func(int) func(int) int

const makeAdder MakeAdder = func(x int) func(int) int {
    return func(y int) int {
        return x + y
    }
}

const result int = makeAdder(1)(2)
```


### Multiple Results

Functions can return several values in a parenthesized result list. Each
result type may depend on the function's parameters. Grouped parameters,
return lists and multiple bindings use Go-style syntax.

```go
func Swap(A, B Type, a A, b B) (B, A) {
    return b, a
}

const text, number = Swap(int, string, 42, "hello")
const inferredText, inferredNumber = Swap(42, "hello")

func Forward(A, B Type, a A, b B) (B, A) {
    return Swap(A, B, a, b)
}
```

Result lists retain their arity and order. A multiple-valued call can be
the sole expression in a return or binding list, or supply an entire
function argument list. It cannot be mixed with other expressions in
those lists or stored in one variable. `_` can discard individual results.
Each `?` in `return ?, ?` receives its own expected type and context.


## 5. Type Constructors

Type declarations may abstract over types.

```go
// Pair constructs a product type from two types.
type Pair(A Type, B Type) struct {
    First  A
    Second B
}

const p Pair(int, string) = Pair(int, string){
    First:  42,
    Second: "hello",
}
```

```go
// Either constructs a sum type from two types.
type Either(A Type, B Type) sum {
    Left  A
    Right B
}

const e Either(int, string) = Either(int, string){
    Right: "hello",
}
```

Type constructors can themselves be passed as arguments.

```go
// Constructor is the type of unary type constructors.
type Constructor func(Type) Type

// Optional constructs a type with an optional value.
type Optional(T Type) sum {
    None Unit
    Some T
}

const constructor Constructor = Optional

// Apply applies a type constructor to a type.
type Apply(F Constructor, T Type) F(T)

const value Apply(Optional, int) = Optional(int){Some: 42}
```

A type constructor is a function at the type level.
It is not itself a type until its required arguments have been supplied.


## 6. Polymorphic Functions

Functions may abstract over types just as they abstract over values.

```go
// Identity takes a type and a value in one parameter list.
type Identity func(T Type, t T) T

const identity Identity = func(T Type, t T) T {
    return t
}

const i int = identity(int, 42)
const s string = identity(string, "hello")
```

Type arguments may be inferred.

```go
const i int = identity(42)
```

Polymorphic functions are first-class values.

```go
// UseIdentity takes a polymorphic function as an argument.
func UseIdentity(f Identity) Pair(int, string) {
    return Pair(int, string){
        First:  f(int, 42),
        Second: f(string, "hello"),
    }
}

const p Pair(int, string) = UseIdentity(identity)
```

Polymorphism over `Type` is predicative.
Polymorphism into `Prop` may be impredicative.


## 7. Dependent Type Families

Type declarations may abstract over ordinary values.

```go
// Vector is an array type indexed by its element type and length.
type Vector(T Type, n Nat) [n]T

const v Vector(int, 3) = Vector(int, 3){1, 2, 3}
```

Unlike ordinary Go array types, the length expression need not be a
compile-time constant. It may refer to a bound term variable.

Different indices generally produce different types.

```go
Vector(int, 3)
Vector(int, 4)
```

Type families may abstract over both types and values.

```go
// Matrix is an array type indexed by its dimensions.
type Matrix(T Type, rows Nat, columns Nat) [rows][columns]T

const m Matrix(int, 2, 2) = Matrix(int, 2, 2){
    {1, 2},
    {3, 4},
}
```


## 8. Dependent Function Types

The type of a parameter or result may depend on preceding parameters.

```go
// Append is a dependent function type preserving the vector length.
type Append func(
    T Type,
    n Nat,
    v Vector(T, n),
    x T,
) Vector(T, n+1)

const appendVector Append = func(
    T Type,
    n Nat,
    v Vector(T, n),
    x T,
) Vector(T, n+1) {
    return Vector(T, n+1){...v, x}
}

const v Vector(int, 3) = Vector(int, 3){1, 2, 3}

const w Vector(int, 4) = appendVector(int, 3, v, 4)
```

All function types are therefore potentially dependent function types
(Pi types).

Ordinary function types and polymorphic function types are special cases
of the same construct.

### Open Terms

`?` is an ellipsis representing an unfinished term.

```go
// Identity leaves its implementation open.
func Identity(T Type, value T) T {
    return ?
}
```

For each occurrence, the typechecker records the expected type and the
local context. Here the expected type is `T`, and the context contains
`T Type` and `value T`. The IDE displays this information for the
selected hole next to the source code.

Holes may also occur in type expressions. Each `?` is a separate hole;
completed programs and proofs must have no unsolved holes.

In constructor patterns, `_` ignores the matched component. Such a
wildcard does not introduce an open term.


## 9. Dependent Product Types

The type of a struct field may depend on preceding fields.

```go
// SizedVector is a vector packaged together with its length.
type SizedVector(T Type) struct {
    N Nat
    V Vector(T, N)
}

const v SizedVector(int) = SizedVector(int){
    N: 3,
    V: Vector(int, 3){1, 2, 3},
}
```

Fields may also depend on fields containing types.

```go
// Dynamic packages a type together with a value of that type.
type Dynamic struct {
    T Type
    V T
}

const a Dynamic = Dynamic{
    T: int,
    V: 42,
}

const b Dynamic = Dynamic{
    T: string,
    V: "hello",
}
```

Such structures are dependent product types (Sigma types).

Field projection preserves dependencies.

```go
const t Type = a.T
const v a.T = a.V
```

`const` introduces an immutable binding, globally or locally. Its value may
be a function, a record, a type or a proof, as well as a literal. An initializer
is required; `?` leaves an open goal. Global `var` remains supported with the
same immutable semantics. Local `var` and `:=` bindings permit assignment.
Struct fields are immutable as well. Constructing a different value requires supplying fields whose
types satisfy the dependencies together.


## 10. Type-Level Functions

Types may be computed by ordinary function expressions.

```go
// Select selects one of two types.
func Select(b bool, A Type, B Type) Type {
    switch b {
    case true:
        return A
    case false:
        return B
    }
}

const x Select(true, int, string) = 42
const y Select(false, int, string) = "hello"
```

Type declarations with parameters are transparent abstractions.

```go
// Endomorphism constructs a function type.
type Endomorphism(T Type) func(T) T
```

They are equivalent to type-valued functions.

```go
const Endomorphism = func(T Type) Type {
    return func(T) T
}
```

All functions are pure and terminating, including functions evaluated
during type checking.


## 11. Inductive Types

Inductive types are introduced as recursively defined sum types.

No additional `inductive` keyword is required.

### Natural Numbers

```go
// Nat is the inductive type of natural numbers.
type Nat sum {
    Zero Unit
    Succ Nat
}

const zero Nat = Nat{Zero: Unit{}}
const one Nat = Nat{Succ: zero}
const two Nat = Nat{Succ: one}
```

### Lists

```go
// List is an inductive type parameterized by its element type.
type List(T Type) sum {
    Nil  Unit
    Cons struct {
        Head T
        Tail List(T)
    }
}

const list List(int) = List(int){Cons: {
    Head: 1,
    Tail: List(int){Cons: {
        Head: 2,
        Tail: List(int){Nil: Unit{}},
    }},
}}
```

### Trees

```go
// Tree is an inductive type with multiple recursive occurrences.
type Tree(T Type) sum {
    Leaf T
    Node struct {
        Left  Tree(T)
        Right Tree(T)
    }
}

const tree Tree(int) = Tree(int){Node: {
    Left:  Tree(int){Leaf: 1},
    Right: Tree(int){Leaf: 2},
}}
```

Inductive definitions must be strictly positive.

Recursive occurrences are permitted in constructor fields but not
in negative positions such as function argument types.

```go
// Valid is a strictly positive inductive type.
type Valid sum {
    Leaf Unit
    Node Valid
}
```

```go
// Invalid is rejected by the compiler.
type Invalid sum {
    Node func(Invalid) int
}
```

The compiler introduces any necessary indirection in the runtime
representation of inductive values.

Inductive values represent finite, immutable constructions.
They cannot contain cyclic references to themselves.


## 12. Indexed Inductive Types

Inductive types may additionally have indices.

Each constructor specifies the indices of its resulting type.

```go
// Vec is an inductive list indexed by its length.
type Vec(T Type; n Nat) sum {
    Nil Unit -> Vec(T, zero)

    Cons struct {
        N    Nat
        Head T
        Tail Vec(T, N)
    } -> Vec(T, Nat{Succ: N})
}

const empty Vec(int, zero) = Vec(int, zero){Nil: Unit{}}

const single Vec(int, one) = Vec(int, one){Cons: {
    N:    zero,
    Head: 42,
    Tail: empty,
}}
```

The semicolon separates uniform parameters from indices.

Parameters remain unchanged across recursive occurrences.
Indices may vary between constructors and recursive occurrences.

Constructor applications determine or constrain the resulting indices.

The compiler may infer indices from constructor arguments.


## 13. Automatically Generated Eliminators

Every inductive type automatically receives a dependent eliminator
named `Rec`.

The eliminator is generated by the compiler, including its type and
its computation rules.

### Natural Numbers

```go
// Nat is the inductive type of natural numbers.
type Nat sum {
    Zero Unit
    Succ Nat
}
```

The compiler generates the equivalent of:

```go
// Nat.Rec is the universe-polymorphic dependent eliminator for Nat.
func Nat.Rec(
    P func(Nat) Sort(u),
    zero P(Nat{Zero: Unit{}}),
    succ func(n Nat, ih P(n)) P(Nat{Succ: n}),
    n Nat,
) P(n)
```

`P` describes the result type for every possible natural number.

For every constructor, the caller provides a corresponding case.

For every directly recursive constructor argument, the corresponding
case receives an additional recursively computed result.

This is the induction hypothesis when the result type is a proposition.

### Computation Rules

```go
Nat.Rec(P, z, s, Nat{Zero: Unit{}})
```

reduces to:

```go
z
```

And:

```go
Nat.Rec(P, z, s, Nat{Succ: n})
```

reduces to:

```go
s(n, Nat.Rec(P, z, s, n))
```

These are definitional reductions, not merely runtime equivalences.

### Lists

For `List`, the compiler generates:

```go
// List.Rec is the dependent eliminator for List.
func List.Rec(
    T Type,
    P func(List(T)) Sort(u),
    nil P(List(T){Nil: Unit{}}),
    cons func(
        head T,
        tail List(T),
        ih P(tail),
    ) P(List(T){Cons: {Head: head, Tail: tail}}),
    list List(T),
) P(list)
```

### Trees

For `Tree`, the compiler generates:

```go
// Tree.Rec is the dependent eliminator for Tree.
func Tree.Rec(
    T Type,
    P func(Tree(T)) Sort(u),
    leaf func(x T) P(Tree(T){Leaf: x}),
    node func(
        left Tree(T),
        right Tree(T),
        ihLeft P(left),
        ihRight P(right),
    ) P(Tree(T){Node: {
        Left:  left,
        Right: right,
    }}),
    tree Tree(T),
) P(tree)
```

### Indexed Inductive Types

For `Vec`, the motive abstracts over both the index and the value.

```go
// Vec.Rec is the dependent eliminator for Vec.
func Vec.Rec(
    T Type,
    P func(n Nat, v Vec(T, n)) Sort(u),
    nil P(zero, Vec(T, zero){Nil: Unit{}}),
    cons func(
        n Nat,
        head T,
        tail Vec(T, n),
        ih P(n, tail),
    ) P(
        Nat{Succ: n},
        Vec(T, Nat{Succ: n}){Cons: {
            N:    n,
            Head: head,
            Tail: tail,
        }},
    ),
    n Nat,
    v Vec(T, n),
) P(n, v)
```

The compiler derives the motive and the constructor cases from the
inductive declaration, including all index dependencies.


## 14. Iteration and Recursion

Recursion is a special case of dependent elimination in which the
result type does not depend on the input value.

```go
// Add computes addition by primitive recursion.
func Add(n Nat, m Nat) Nat {
    return Nat.Rec(
        func(Nat) Type { return Nat },
        m,
        func(k Nat, ih Nat) Nat {
            return Nat{Succ: ih}
        },
        n,
    )
}
```

```go
// Length computes the length of a list.
func Length(T Type, list List(T)) Nat {
    return List.Rec(
        T,
        func(List(T)) Type { return Nat },
        zero,
        func(head T, tail List(T), ih Nat) Nat {
            return Nat{Succ: ih}
        },
        list,
    )
}
```

```go
// Map applies a function to every element of a list.
func Map(A Type, B Type, f func(A) B, list List(A)) List(B) {
    return List.Rec(
        A,
        func(List(A)) Type { return List(B) },
        List(B){Nil: Unit{}},
        func(head A, tail List(A), ih List(B)) List(B) {
            return List(B){Cons: {
                Head: f(head),
                Tail: ih,
            }}
        },
        list,
    )
}
```

```go
// Fold folds a list into a value of an arbitrary type.
func Fold(A Type, B Type, z B, f func(A, B) B, list List(A)) B {
    return List.Rec(
        A,
        func(List(A)) Type { return B },
        z,
        func(head A, tail List(A), ih B) B {
            return f(head, ih)
        },
        list,
    )
}
```

Iteration, primitive recursion and induction are not separate
primitive language constructs.

They are different applications of the same dependent eliminator.


## 15. Pattern Matching

Pattern matching uses Go-style switch syntax with constructor patterns.

```go
// IsZero determines whether a natural number is zero.
func IsZero(n Nat) bool {
    switch n {
    case Nat{Zero: _}:
        return true
    case Nat{Succ: k}:
        return false
    }
}
```

Patterns may introduce variables and may be nested.

```go
// Head returns the first element of a list, if present.
func Head(T Type, list List(T)) Optional(T) {
    switch list {
    case List(T){Nil: _}:
        return Optional(T){None: Unit{}}
    case List(T){Cons: {Head: x, Tail: _}}:
        return Optional(T){Some: x}
    }
}
```

The compiler checks pattern matching for exhaustiveness.

Indexed inductive types can omit a constructor case when its data indices
are provably incompatible with the scrutinee's indices. The checker keeps
a branch when the only disagreement is between proofs or between values whose
sort could specialize to `Prop`.


## 16. Structural Recursion

Functions may be written using direct structural recursion instead
of explicitly applying generated eliminators.

```go
// Add computes addition by structural recursion.
func Add(n rec Nat, m Nat) Nat {
    switch n {
    case Nat{Zero: _}:
        return m
    case Nat{Succ: k}:
        return Nat{Succ: Add(k, m)}
    }
}
```

```go
// Length computes the length of a list.
func Length(T Type, list List(T)) Nat {
    switch list {
    case List(T){Nil: _}:
        return zero
    case List(T){Cons: {Head: _, Tail: tail}}:
        return Nat{Succ: Length(T, tail)}
    }
}
```

The compiler verifies that recursive arguments come from a constructor's
stored fields, including through nested patterns and record or array
projections. A function call can establish descent if it reduces to a
known subterm. To recurse on the result of a positive function field,
use the induction hypothesis supplied by `.Rec`.

The checker compiles patterns into dependent case terms and represents
accepted structural recursion with guarded recursive function terms.
A recursive call must decrease the same inductive argument at every call
site. Reduction unfolds a recursive function only when that argument is
a constructor value. Constructor arms retain whether they bind the whole
payload or its immediate record fields; specializing a generic payload to a
record preserves that choice. Generated `.Rec` signatures and computation
rules use the declaration's payload structure and recursive occurrences, so
specialization cannot add fields or induction hypotheses.

Generated `.Rec` eliminators provide the explicit
iteration and induction interface.

More general terminating recursion may be expressed using
well-founded recursion and termination proofs.


## 17. Dependent Pattern Matching

Pattern matching refines both values and their types.

```go
// Head returns the first element of a non-empty vector.
func Head(T Type, n Nat, v Vec(T, Nat{Succ: n})) T {
    switch v {
    case Vec(T, Nat{Succ: n}){Cons: {Head: x, Tail: _}}:
        return x
    }
}
```

There is no `Nil` case because the index of a nil vector is zero.

```go
// Tail removes the first element of a non-empty vector.
func Tail(T Type, n Nat, v Vec(T, Nat{Succ: n})) Vec(T, n) {
    switch v {
    case Vec(T, Nat{Succ: n}){Cons: {Head: _, Tail: tail}}:
        return tail
    }
}
```

The compiler refines the types of constructor fields and the expected
result type in each branch.


## 18. Propositions

The types introduced so far describe how to construct values. The same
constructions also have a logical reading:

- `Unit` has a value, so it can represent a claim that is always provable.
- `Empty` has no values, so it can represent a claim that cannot be proved.
- A product requires values for all its fields, just as proving a
  conjunction requires evidence for both claims.
- A sum requires a value for one alternative, just as proving a
  disjunction requires evidence for one of its claims.
- A function `func(P) Q` turns evidence for `P` into evidence for `Q`,
  expressing implication.

Dependent types extend this reading to claims about particular values.
A function result can require evidence about the very argument it
receives. A returned `bool` records a test result; a proof has a type
that states precisely which claim it establishes.

This interpretation already explains how types can express logic.
ccgo uses the universe `Prop` to make their role as propositions
explicit. A parameter `P Prop` names a proposition, and a parameter
`p P` supplies a proof of that proposition.

The simplest examples reuse the shapes of `Unit` and `Empty`:

```go
// True is the inhabited proposition.
type True = Prop struct{}

const truth True = True{}
```

```go
// False is the uninhabited proposition.
type False = Prop sum {}
```

The annotation `Prop` declares that the resulting type is a proposition
rather than an ordinary data type.

Ordinary values can carry different computational information: choosing
`42` or `43` can change a program's result. For a proposition, the
required information is that a proof exists. Any two proofs of the same
proposition are treated as equal. The compiler can therefore check
proofs and erase them from the generated program.

This choice also restricts how proofs can be used to compute ordinary
data. The restrictions and their exceptions are described in
[section 25](#25-proof-irrelevance). The purity and termination checks
in [section 26](#26-purity-and-termination) ensure that a diverging function
cannot serve as evidence for an arbitrary claim.

Logical implication is a function type between propositions.

```go
// Implies constructs an implication.
type Implies(P Prop, Q Prop) func(P) Q
```

Logical negation is implication into `False`.

```go
// Not constructs the negation of a proposition.
type Not(P Prop) func(P) False
```

Conjunction is a propositional product.

```go
// And constructs the conjunction of two propositions.
type And(P Prop, Q Prop) = Prop struct {
    Left  P
    Right Q
}
```

Disjunction is a propositional sum.

```go
// Or constructs the disjunction of two propositions.
type Or(P Prop, Q Prop) = Prop sum {
    Left  P
    Right Q
}
```

Universal quantification is a dependent function type into `Prop`.

```go
// ∀ x : T, P(x): ForAll constructs a universally quantified proposition.
type ForAll(T Type, P func(T) Prop) func(x T) P(x)
```

Existential quantification is a propositional dependent product.

```go
// ∃ x : T, P(x): Exists constructs an existential proposition.
type Exists(T Type, P func(T) Prop) = Prop struct {
    Witness T
    Proof   P(Witness)
}
```

The standalone symbols `∀` and `∃` may also be declared as ordinary names.
They have no built-in meaning; these optional aliases retain ordinary calls:

```go
type ∀(T Type, P func(T) Prop) = ForAll(T, P)
type ∃(T Type, P func(T) Prop) = Exists(T, P)
```

`Exists` establishes that a suitable witness exists. To return the
witness as usable computational data, an ordinary dependent product
can package the witness together with its proof. A propositional
existential does not generally permit extraction of that witness
into an ordinary data type.


## 19. Impredicativity

The distinction between data and evidence also affects quantification.
A claim about every type, or even every proposition, is still a claim.
ccgo keeps such propositions in `Prop` instead of raising them into
one of the `Type` universes. This rule is called impredicativity.

A function type whose result is a proposition is itself a proposition,
even if it quantifies over types or propositions.

```go
// TrueChurch is the impredicative encoding of truth.
type TrueChurch func(P Prop, p P) P

const truth TrueChurch = func(P Prop, p P) P {
    return p
}
```

```go
// FalseChurch is the impredicative encoding of falsity.
type FalseChurch func(P Prop) P
```

```go
// AndChurch is the impredicative encoding of conjunction.
type AndChurch(P Prop, Q Prop) func(
    R Prop,
    f func(P, Q) R,
) R
```

```go
// OrChurch is the impredicative encoding of disjunction.
type OrChurch(P Prop, Q Prop) func(
    R Prop,
    left func(P) R,
    right func(Q) R,
) R
```

The ordinary `Type` universes remain predicative.

In particular, quantification over `Type(0)` with a result in
`Type(0)` generally produces a type in `Type(1)`.


## 20. Equality

Equality is an indexed inductive proposition.

```go
// Equal is the propositional equality of two values.
type Equal(T Type; x T, y T) = Prop sum {
    Refl struct {
        Value T
    } -> Equal(T, Value, Value)
}

const eq Equal(int, 42, 42) = Equal(int, 42, 42){Refl: {
    Value: 42,
}}
```

The compiler generates the dependent eliminator for equality just as
for other inductive types.

Equality permits substitution in dependent types.

```go
// Transport transports a value along an equality proof.
func Transport(
    T Type,
    P func(T) Type,
    x T,
    y T,
    eq Equal(T, x, y),
    value P(x),
) P(y) {
    switch eq {
    case Equal(T, x, y){Refl: {Value: _}}:
        return value
    }
}
```

Within the `Refl` case, the compiler refines `x` and `y` to the same value.

Transport is the fundamental mechanism for using propositional equality
in dependent types.


## 21. Proofs

A proof is an inhabitant of a proposition.

There is no separate proof language.

```go
// AndComm proves the commutativity of conjunction.
func AndComm(P Prop, Q Prop, p And(P, Q)) And(Q, P) {
    return And(Q, P){
        Left:  p.Right,
        Right: p.Left,
    }
}
```

```go
// EqSym proves the symmetry of equality.
func EqSym(T Type, x T, y T, eq Equal(T, x, y)) Equal(T, y, x) {
    switch eq {
    case Equal(T, x, y){Refl: {Value: v}}:
        return Equal(T, v, v){Refl: {Value: v}}
    }
}
```

```go
// EqTrans proves the transitivity of equality.
func EqTrans(
    T Type,
    x T,
    y T,
    z T,
    p Equal(T, x, y),
    q Equal(T, y, z),
) Equal(T, x, z) {
    switch p {
    case Equal(T, x, y){Refl: {Value: _}}:
        return q
    }
}
```

Proof construction and ordinary programming use the same syntax
and the same fundamental language constructs.


## 22. Induction

Induction is an application of an inductive eliminator with a
propositional motive.

```go
// AddZeroRight proves that adding zero preserves a natural number.
func AddZeroRight(n Nat) Equal(Nat, Add(n, zero), n) {
    return Nat.Rec(
        func(k Nat) Prop {
            return Equal(Nat, Add(k, zero), k)
        },

        Equal(Nat, zero, zero){Refl: {Value: zero}},

        func(
            k Nat,
            ih Equal(Nat, Add(k, zero), k),
        ) Equal(Nat, Add(Nat{Succ: k}, zero), Nat{Succ: k}) {
            return Congruence(
                Nat,
                Nat,
                func(x Nat) Nat { return Nat{Succ: x} },
                Add(k, zero),
                k,
                ih,
            )
        },

        n,
    )
}
```

The induction hypothesis is the recursively computed proof for
the smaller natural number.

The required congruence theorem is itself an ordinary function.

```go
// Congruence proves that functions preserve equality.
func Congruence(
    A Type,
    B Type,
    f func(A) B,
    x A,
    y A,
    eq Equal(A, x, y),
) Equal(B, f(x), f(y)) {
    switch eq {
    case Equal(A, x, y){Refl: {Value: v}}:
        return Equal(B, f(v), f(v)){Refl: {Value: f(v)}}
    }
}
```

Inductive proofs may also use structural recursion directly.

```go
// AddZeroRight proves that adding zero preserves a natural number.
func AddZeroRight(n Nat) Equal(Nat, Add(n, zero), n) {
    switch n {
    case Nat{Zero: _}:
        return Equal(Nat, zero, zero){Refl: {Value: zero}}

    case Nat{Succ: k}:
        return Congruence(
            Nat,
            Nat,
            func(x Nat) Nat { return Nat{Succ: x} },
            Add(k, zero),
            k,
            AddZeroRight(k),
        )
    }
}
```


## 23. Definitional Equality

The compiler compares types up to computation.

```go
type Identity(T Type) T

const x Identity(int) = 42
```

Function application reduces by substitution.

```go
func Double(n Nat) Nat {
    return Add(n, n)
}

const v Vector(int, Double(two)) = Vector(int, 4){1, 2, 3, 4}
```

Inductive eliminators reduce when their constructor argument is known.

```go
Add(zero, n)
```

is definitionally equal to:

```go
n
```

Consequently, no explicit proof is required to establish their equality.

```go
// AddZeroLeft proves an equality that holds definitionally.
func AddZeroLeft(n Nat) Equal(Nat, Add(zero, n), n) {
    return Equal(Nat, n, n){Refl: {Value: n}}
}
```

Definitional equality includes:

- Reduction of function applications
- Unfolding transparent definitions
- Reduction of inductive eliminators
- Reduction of field projections
- Substitution of local definitions

This is distinct from propositional equality, which requires an
explicit inhabitant of `Equal` when definitional equality does not
suffice.

Transparent type-level definitions do not introduce new nominal types.


## 24. Universe Checking

The compiler determines the universe of every type expression.

For dependent function types:

- A result in `Prop` produces a type in `Prop`, independently of the
  universe of the argument.
- A result in `Type` produces a type in a universe large enough to
  contain both the argument type and the result type.

For ordinary product and sum types:

- The resulting universe accommodates the universes of their fields
  or constructor arguments.
- Propositional products and sums are explicitly declared in `Prop`.

```go
type F func(int) int              // : Type(0)
type I func(T Type, t T) T        // : Type(1)
type Q func(P Prop, p P) P        // : Prop

type Dynamic struct {
    T Type
    V T
}                                // : Type(1)
```

Definitions may be universe-polymorphic.

```go
// Identity works at any universe level.
func Identity(T Type(u), t T) T {
    return t
}
```

Universe levels are inferred where possible.

No universe is an inhabitant of itself.


## 25. Proof Irrelevance

Proofs in `Prop` carry no computationally observable information.

Two proofs of the same proposition are definitionally equal.

Proof arguments, proof fields and proof results may be erased during
compilation.

Elimination from `Prop` into ordinary data types is restricted.

In particular, a proof of an existential proposition cannot generally
be used to extract its witness into an ordinary data type.

Exceptions include:

- Elimination of the empty proposition
- Equality elimination
- Eligible singleton elimination

The compiler enforces these restrictions when generating and applying
eliminators.


## 26. Purity and Termination

Every computation in ccgo is pure and terminating. These requirements
apply uniformly to data, type-level computation and proofs.

```go
// Add terminates by structural recursion.
func Add(n rec Nat, m Nat) Nat {
    switch n {
    case Nat{Zero: _}:
        return m
    case Nat{Succ: k}:
        return Nat{Succ: Add(k, m)}
    }
}
```

```go
// Loop is rejected because it does not terminate.
func Loop() int {
    for {
    }
}
```

`Loop` is rejected even when it would only be used at runtime.

The language excludes:

- Unrestricted recursion
- Unrestricted loops
- Observable shared mutable state
- Panics and exceptions
- Goroutines and channels
- I/O
- Unsafe operations
- Calls to potentially effectful or non-terminating functions

Local assignment is pure surface syntax. Each assignment creates a new
immutable variable version. Existing dependent types retain references to
the versions under which they were formed. Parallel assignments read all
right-hand sides before introducing the new versions.

Imperative branches pass one record of local values to a shared continuation.
An `if` statement may omit `else`, in which case that branch preserves the
state. A loop becomes a recursive helper over the carried local slots. The
checker and the independent kernel must prove a common structural decrease
for every next iteration. Accumulators may grow. `continue` runs a loop's post
statement; `break` leaves the nearest loop or switch.

```go
func Count(rest Nat) int {
    var count = 0
    for {
        switch rest {
        case Nat{Zero: _}: return count
        case Nat{Succ: k}: rest = k; count++
        }
    }
}
```

`n rec Nat` selects an explicit decreasing parameter without changing its type
or the function's fixed arity. Existing unmarked recursive definitions still
infer a common decreasing inductive argument. An unchanged or reconstructed
argument is rejected. General integer loops, arbitrary well-founded measures
and lexicographic annotations require further syntax and are currently rejected
when structural decrease cannot be proved.

Functional `if` and `switch` are expressions anywhere a term is expected:

```go
func SelectExpression(b bool, A Type, B Type) Type {
    return if b { A } else { B }
}
func PredExpression(n Nat) Nat {
    return switch n {
    case Nat{Zero: _}: zero
    case Nat{Succ: k}: k
    }
}
```

Expression arms contain one expression, with no `return`. Expression `if`
requires `else`; expression `switch` requires exhaustive cases, including
index-based impossibility checking. All branches are checked against the
appropriate specialization of the dependent result family. There is no
`fallthrough`.

The functional core's general `Case` node inspects only the outer constructor.
It binds constructor fields without computing induction hypotheses. Inductive
`.Rec` elimination and guarded recursive definitions remain separate.

A diverging computation is not a proof of `False`.


## 27. Compilation and Erasure

Type checking takes place before runtime erasure.

The compiler may erase:

- Universe arguments
- Type arguments used only during type checking
- Values whose types live in `Prop`
- Proof fields in data structures
- Indices that are not computationally required

```go
// NonZero packages a natural number with a proof that it is non-zero.
type NonZero struct {
    Value Nat
    Proof Not(Equal(Nat, Value, zero))
}
```

At runtime, `NonZero` need only contain its natural number.

Ordinary dependent data is not automatically erased.

```go
type SizedVector(T Type) struct {
    N Nat
    V Vector(T, N)
}
```

The length may be required at runtime and must then be preserved.

Type erasure must preserve the information necessary for runtime
representation, dispatch and computation.


## 28. The Lambda Cube

All four directions of abstraction are provided by the same
function and type declaration syntax.

```go
// Terms depending on terms.
func Increment(x int) int {
    return x + 1
}

// Terms depending on types.
func Identity(T Type, x T) T {
    return x
}

// Types depending on terms.
type Vector(T Type, n Nat) [n]T

// Types depending on types.
type Endomorphism(T Type) func(T) T
```

Dependent function types unify the corresponding forms of
quantification.

```go
// Ordinary function type.
type F func(int) int

// Polymorphic function type.
type I func(T Type, t T) T

// Dependent function type.
type V func(n Nat) Vector(int, n)

// Universally quantified proposition.
type Q(T Type, P func(T) Prop) func(t T) P(t)
```

The impredicative universe `Prop` provides the full combination of
abstraction and product formation associated with the Calculus
of Constructions.

Inductive definitions and their dependent eliminators extend this
foundation to the Calculus of Inductive Constructions.


## 29. Core Language

The logical core consists of:

- Universes
- Variables
- Function abstraction
- Function application
- Dependent function types
- Inductive type declarations
- Inductive constructors
- Dependent eliminators
- Guarded structural recursion

The following constructs are derived from this core:

| Construct               | Implementation                 |
|-------------------------|--------------------------------|
| Ordinary functions      | Non-dependent Pi types        |
| Polymorphic functions   | Pi types over universes        |
| Type constructors       | Functions returning types      |
| Dependent type families | Functions returning types      |
| Structs                 | Single-constructor inductives  |
| Dependent structs       | Dependent inductive products   |
| Sums                    | Multi-constructor inductives   |
| Pattern matching        | Dependent eliminators          |
| Iteration               | Non-dependent elimination      |
| Structural recursion    | Guarded recursive functions    |
| Induction               | Propositional elimination      |
| Equality                | Indexed inductive proposition  |
| Proofs                  | Ordinary terms                 |


## 30. Open Design Decisions

The logical architecture is intentionally small.

Indexed constructor result types (`->`), uniform parameters separated
from indices (`;`), explicit data universes (`= Prop`), leading implicit
arguments and symbolic universe inference are implemented. Remaining
questions include:

- More general implicit arguments and universe constraints.
- Representation and allocation of recursive sum types.
- Representation of first-class polymorphic functions.
- Termination checking and explicit termination proofs.
- Support for mutual inductive definitions and more general nested induction.
- Compilation of general well-founded recursion.
- Runtime representation of dependently sized arrays.
- Array literals with spread expressions (`...v`).

These are primarily questions of surface syntax, elaboration and
runtime representation. They should not introduce unnecessary
primitives into the logical core.


## 31. Packages and Modules

Source files use Go-style package clauses and import declarations.

```go
package demo

import (
    nat "example.com/project/nat"
    "example.com/project/vector"
)

// Keep returns a vector without changing its length.
func Keep(n nat.Nat, xs vector.Vector(int, n)) vector.Vector(int, n) {
    return xs
}
```

Single imports, import groups and explicit aliases use the same syntax
as Go. Package clauses may be omitted in REPL input and isolated
examples.

A module is identified by a `ccgo.mod` file containing one directive:

```text
module example.com/project
```

Package import paths consist of the module path followed by the
package's relative directory path. The initial `ccgo.mod` format has
no dependency declarations or additional directives.

The checker resolves local packages from a snapshot of the module's
`.ccgo` files. Files in each package are checked in filename order, and
declarations within each file are checked from top to bottom. Each file
declares the same package name for that directory. Imports are local to
their source file; package declarations are shared with subsequent files.
An omitted import alias uses the imported package's declared name.
Only identifiers starting with an uppercase letter are exported. Explicit
aliases, dot imports and blank imports are supported. Import cycles,
missing packages and imports outside the module produce errors. Resolving
remote dependencies is not implemented.

An import is fully checked only when the entire imported package and
its transitive imports are fully checked. An unused export with an open
goal therefore keeps the import incomplete, as does an unused or blank
import of an incomplete dependency. Independent local definitions may
still be checked. Unfinished imported definitions remain unavailable
for reduction until their dependencies are complete.


## 32. Development Tools

The implementation is written in Go and built in successive layers:

| Component | Location | Responsibility |
|-----------|----------|----------------|
| Parser | `./parser` | Source syntax, AST, source ranges and recoverable syntax diagnostics |
| Typechecker | `./typecheck` | Type-directed Surface-to-Core elaboration, hole goals and source contexts |
| Kernel | `./core` | Functional terms, independent verification, conversion and evaluation |
| Language server | `./lsp` | Shared JSON-RPC service for native editors and the browser |
| Interpreter | `./interpreter` | Evaluation and a Scheme-style interactive REPL |
| Web IDE | `./web` | Source editing, diagnostics, types, context and open goals |

The parser, checker, interpreter, REPL, language server and Web IDE are
implemented. Native editors and the browser use the same Go language service;
the browser runs it as WebAssembly inside a Web Worker.

### Evaluation and the REPL

Evaluation uses the reduction kernel that checks definitional equality. The
checker retains elaborated expression values and lexical contexts. The
interpreter normalizes a complete expression or declaration, returning each
binding's name, value and type. It rejects holes, unchecked dependencies and
errors in the selected region; independent checked terms elsewhere still run.
Selecting a subexpression uses its existing lexical context, including local
parameters. Reduction is bounded; deep displays can contain `…`.

In the Web IDE, Shift+Enter evaluates the enclosing top-level term or declaration.
A nonempty selection evaluates that complete expression instead. Hovering over
a checked term shows a green run arrow in the gutter. Results appear below the
term using public Monaco view-zone and overlay-widget APIs. They do not alter
source or downloads. Results remain separate per editor tab and are cleared on
edits, including cached dependent outputs. Pending requests are tied to a source
revision, wait for its check, and cannot display a result from an older revision.
The Play button follows the exact checked cursor or selection target and is
disabled while its inspection is pending. A result's expand action opens a
read-only Monaco editor containing indented, syntax-highlighted value and type
text. The Go formatter preserves literal contents and handles dependent type
applications without requiring Go-compatible type syntax. Edits also close an
expanded result so it cannot retain a stale value.

`go run ./cmd/iccgo` starts a Scheme-style REPL with Go-like source syntax.
Declarations and expressions share a session; multiline input continues until
its syntax is complete. Invalid or unfinished submissions are not committed to
the environment. `:context`, `:reset`, `:help` and `:quit` inspect and control the
session. An optional file argument preloads a checked source file, reading its
local module snapshot from the nearest `ccgo.mod`; reset preserves this base.

### Current Checker Milestone

`typecheck.Check(filename, source)` checks the CC/CIC fragment used by the
complete tutorial:

- Concrete and symbolic universes, including impredicative products into `Prop`.
- Dependent function types with Go-style argument lists and multiple results.
- Function abstraction, application and leading type/universe argument inference.
- Transparent type constructors, shared global references and local SSA bindings.
- Functional `if`/`switch`, local assignments, common branch states and structurally terminating loops.
- Dependent records, complete record literals, projections and fixed-size arrays.
- Strictly positive sums, recursive and indexed inductives with uniform parameters.
- Generated `.Rec` eliminators, computation rules and induction hypotheses.
- Exhaustive nested patterns, impossible indexed cases and dependent refinement.
- Direct structural recursion checked on a common decreasing inductive argument.
- Restricted elimination from `Prop`, including empty and eligible singleton cases.
- Beta reduction, alpha equivalence, proof irrelevance and exact primitive arithmetic during conversion.
- Open `?` terms with expected types, contexts and source ranges.

`typecheck.NewModule(files)` accepts module-relative filenames, including
`ccgo.mod`. `Module.Check(filename, source)` checks a source overlay and
its local dependency graph. `Module.Update` replaces a dependency for
the next check. Each check rebuilds the graph from the current snapshot.

The result contains diagnostics, hole goals, expression information and
visible bindings. States distinguish checked, incomplete, blocked and
invalid source. `Result.At` and `Result.ContextAt` locate the type and
context at a source byte offset. Conversion has a per-item resource
budget; exceeding it does not stop independent later items.

Universe levels are separate from ordinary integer values. Free names in
`Type(u)` and `Sort(u)` introduce leading implicit level parameters;
nonnegative constants and constant offsets such as `Type(u + 1)` are
supported. Recursive constructor payloads are rechecked after the data
universe is inferred, so recursion cannot bypass a universe bound.

Array literals supply every element; indexing currently requires a
statically known index within bounds. Array spreads, mutual recursion,
general well-founded recursion, and remote dependency downloads remain
subsequent layers. Nested strictly positive containers are accepted, but
`.Rec` currently generates induction hypotheses for direct recursive
fields, record components and positive function results, rather than
traversing arbitrary nested inductives. Unsupported constructs produce
a diagnostic instead of being accepted as checked.

### Surface and Core

The Go types `parser.Expr` and `parser.Stmt` represent source syntax and spans.
`core.Term` is a separate sealed interface: imperative AST statements cannot
implement it. Elaboration preserves source information for diagnostics and
contexts while producing functional `Let`, dependent `Case`, applications and
explicit recursive function values. References retain shared closed definitions.

Before a closed definition becomes available to later source, `core.Verify`
checks it independently. It recomputes types, constructor indices, universe
bounds, positivity, elimination restrictions and structural descent. Holes,
unbound variables, unfinished inference and forged annotations are rejected.
The conversion kernel normalizes only as needed. The interpreter uses an
explicit value-machine stack; tail calls replace its control expression.

### Checking Incomplete Programs

The typechecker processes source from top to bottom and checks as much
as possible. A local error does not stop checking independent expressions
or later declarations. The parser likewise preserves later declarations
when it can recover their boundaries after a syntax error.

Each diagnostic includes its exact source range and a message. The IDE
underlines the affected source, as in VS Code, and shows the message on
hover and in a diagnostics list. Existing valid results remain available
for the portions of the current source that still check.

The language server translates UTF-8 byte offsets into LSP's UTF-16
positions so that Unicode text is underlined correctly, including files
with CRLF line endings.

An independently checked signature may remain visible when its body is
invalid or unfinished. That body is unavailable for reduction. Results
depending on an incomplete definition remain incomplete; error recovery
cannot turn an invalid program or an open proof into a checked one.

For each `?`, the checker records the expected type, the local context
and the hole's source range. The right pane follows the cursor or
selected hole and displays its type and context. Unresolved dependencies
are distinguished from independent errors to avoid cascades of
misleading diagnostics.

### Static Web IDE

The deployed IDE consists of static HTML, CSS, JavaScript and WebAssembly
files. Opening its URL starts the editor and language service without
installing a browser extension, a VS Code extension or a local server.
The build bundles Monaco, the matching Go runtime support and the checker.
All assets are served from the same site; checking requires no backend.

The layout follows Coq IDE: program source on the left, type and context
on the right. A full code editor provides ccgo syntax highlighting,
line numbers, indentation, bracket matching and closing, folding,
undo/redo, search and replace, keyboard shortcuts, completion and hover
information. Diagnostics appear directly in the editor. Language-aware
features use the Go checker results.

Checking runs in a worker automatically as the program is edited, without
blocking typing. Results belong to a particular source revision; results from an
older revision cannot overwrite the current diagnostics or context.

While checking edits to the same file, the inspector retains its previous
view until the current revision's result arrives. Unchanged context sections
remain mounted, preserving expansion, focus and scroll position while typing.
Loading another file clears the previous file's inspection instead.

Green backgrounds mark verified source regions, including closed subterms
inside incomplete definitions. A line whose code is entirely verified gets a
green background across the editor width, including valid package clauses;
comments and whitespace do not prevent this. Holes, errors, unresolved
dependencies and uses of unfinished definitions are not verified. Independent
definitions below them can still be green. Editing revokes the enclosing verified region and
later regions until the next result; earlier completed regions retain green.
The language service supplies revision-specific `checkedRanges` in UTF-16
coordinates and zero-based `checkedLines` with each `ccgo/inspect` result.
Checked parameter regions cover their names, grouped declarations and types,
with whitespace and separators between adjacent completed regions. Valid
comments and empty lines are complete independently of their surrounding code.
Cursor-context ranges do not certify syntax: an unfinished function's prefix,
body braces and indentation before an unfinished statement remain unshaded.
Status markers appear only in Monaco's right-hand overview, with orange for
actual goals and red for errors. Clicking one opens its source or dependency
goal; the left margin retains line numbers and folding controls.

The toolbar's question-mark arrows navigate to the previous or next open goal,
stopping at the ends of the current file. They also open the first unfinished
proof of an incomplete dependency. Each icon contains both a question mark and
a direction arrow, separate from the plain history arrows. The controls are
disabled while checking or when no goals remain. Each arrow is grayed out if
there is no goal in its direction from the cursor, including immediately after
cursor movement; navigation never wraps around.

The left pane provides Monaco's command palette, find and replace,
folding, completion, hover, go to definition and document symbols. The
right pane shows the current type, visible bindings, navigable goals
and diagnostics. Drafts and the selected theme are stored locally in
the browser; source files can also be opened and downloaded.

**Open project** accepts a local folder containing `ccgo.mod` and `.ccgo`
files. The Explorer lists project files alongside the examples and saved
individual files. Imports resolve entirely in the WASM worker.
An orange marker in the right-hand overview at an import marks an incomplete
dependency, even when the current file contains no holes. Diagnostics link to
open goals in the dependency, including through transitive imports. Missing or
invalid dependencies receive red error markers. Editing a dependency
and returning to its importer checks the updated project snapshot.
Project edits persist in browser storage; Download saves the selected file or folder.

The context pane has separate groups for Local, Axioms, Current File,
Package and each import. Local always remains open. Other groups start
collapsed and retain their expansion state per editor URI across cursor
movement, edits, file switches and reloads. Groups contain the bindings
visible at the cursor; later declarations and shadowed import namespaces
are not presented as available. Import groups list their source files,
and clicking a file or binding opens its source location.
There are currently no axiom declarations: the Axioms group is empty.
Function parameters, including proof assumptions, belong to Local;
kernel primitives are not displayed as axioms.

An import's orange marker is reserved for actual open hole goals in its
dependency graph. Its message distinguishes an already loaded dependency
with unfinished proofs from an unresolved import. The right-hand marker and
the explicit Open ? goal action navigate to the original goal. Rechecking
alone does not fill holes. F12 on an import path opens its source file.
Missing projects or local packages offer Open project folder; unsupported
external imports explain the restriction without offering a download.

New sessions open `tutorial.ccgo` at the beginning; returning sessions
restore their saved files. **New file** offers the selected folder as its
destination and previews the complete path before creation. It uses an existing
sibling's package name when available. The nearest visible `ccgo.mod` defines
the containing module; folders without one can hold independent source files.
Module configuration can be opened, edited and validated in the editor.
Existing filenames are rejected rather than overwritten.

The Explorer displays one directory tree, with bundled examples under `examples`,
including both source files of the import example. Opening an example reuses
its saved document or project, retaining edits. Identical copies of the old
import demo are merged; projects with different edits remain separate.
The tree has a single file-or-folder selection. Compact actions in the Explorer
header create files or folders, open local files or a project folder, and
download or delete the selection. Checking runs automatically, with no Check button.
Download exports a file or a ZIP of the selected directory's current files and
subdirectories, including manifests and empty folders. Clicking the Explorer
heading selects the root for a complete export. Delete asks for confirmation
with the full path, closes a deleted file's tab and removes the entry from
browser storage. Empty folders can be deleted; nonempty folders and the root
cannot. Empty folders persist after deleting their last file or reloading.
Deleted bundled files and folders are not recreated on reload.
Explorer folders and groups can be collapsed with a click or the arrow keys.
Their state survives tab changes and reloads, even around the active file.
Definition and proof jumps reveal the destination's ancestor folders.

The Explorer also displays loaded projects and their `.ccgo` source folders
on the left. Each opened source has its own Monaco model and tab, including
files reached through proof goals and definition navigation. Models keep
independent undo histories and cursor/scroll state while switching files.
Closing a tab removes it from the tab bar while retaining its source in the
Explorer. Opening multiple individual files is supported. Source text,
project snapshots, tab order and the active file are saved in browser storage;
older single-draft storage is migrated without discarding its source.

When the tab strip overflows, a visible horizontal scrollbar and subtle edge
shadows indicate further tabs. Scrolling does not change the active editor.
Opening or selecting a file reveals its whole tab, including the close button.
Overflow updates when the window or Explorer width changes.

Browser Back and Forward, the editor's navigation arrows and Alt+Left/Right
share one navigation history. Before a jump, the editor records the source
file and selection; returning restores that location, reopening a closed
tab when necessary. The history survives reloads in the same browser tab.
Separate project IDs keep equally named files in different projects distinct.
The URL fragment names the file and its one-based cursor position, for example
`#file=riemann/riemann.ccgo&line=40&column=12`. Opening such a URL restores
that file and position, including in a fresh browser for bundled examples.
Cursor changes replace the current history entry; tab switches and definition
jumps create entries. Selections also retain their anchor line and column.
Personal file links refer to browser-local documents and require the same
workspace files; source content is not included in the URL.
The Explorer, tabs and history are implemented using public Monaco APIs and
standard browser APIs; Monaco is not forked or patched.

The language service also accepts `ccgo/setWorkspace` with
`{files: {"ccgo.mod": "module ...", "main.ccgo": "..."}, rootUri:
"file:///workspace/"}`. Open-document edits update the snapshot and
republish diagnostics for other open documents at their existing versions.
Diagnostics include LSP `relatedInformation` for dependency origins.
`ccgo/inspect` also returns `contextGroups` with stable IDs, visible
bindings and import source locations. The flat `context` remains the
lexical context used by completion and hover.

The IDE is published at [sttts.github.io/ccgo](https://sttts.github.io/ccgo/).
The Pages workflow tests the Go packages and browser behavior before
deploying `dist/` from `main`. Pull requests run the same checks without
deploying.

To build and preview the static site, use Go 1.25 or later and Node.js
22.12 or later:

```text
npm ci
npm run build
npm run preview
```

The preview runs at `http://127.0.0.1:4173/ccgo/`, including the project
path prefix used on GitHub Pages. Only development needs these tools.
The generated `dist/` directory can be served by any static host.

Validation commands:

```text
go test -race ./...
go vet ./...
npm test
npx playwright install --with-deps chromium
npm run test:browser
```

Browser tests exercise the built site. On macOS they use installed Google
Chrome; other platforms use Playwright's Chromium.

### Language Server

`ccgo/evaluate` accepts `textDocument`, `position`, `version` and an optional
selection `range`. Coordinates use the negotiated UTF-16 encoding. It returns
`{uri, version, range, values: [{name?, value, type}], error?}`. Evaluation errors
are ordinary inline results, while obsolete source versions are rejected with
the same version error as other editor requests. `ccgo/inspect` additionally
reports `evaluationTargets` with top-level source ranges and checking status.
The inspection's `evaluable` flag applies to its cursor or optional selection;
each target additionally reports its own availability. Evaluated values include
`formattedValue` and `formattedType` strings for the expanded display.

`go run ./cmd/ccgo-lsp` starts the native language server on standard input
and output using LSP `Content-Length` framing. It supports initialization,
full document synchronization, diagnostics, completion, hover, go to
definition and document symbols. Positions use UTF-16, negotiated during
initialization. No editor-specific server implementation is needed.

The browser uses the same `lsp.Server` over worker messages through
`./cmd/ccgo-wasm`. `ccgo/inspect` returns the type at the cursor, context,
all open goals, document status and check timing. `ccgo/check` explicitly
rechecks the current document. Both accept `textDocument`, `position`
and an optional `version`; requests for an obsolete version are rejected.
Published diagnostics likewise carry their document version.


## 33. Design Philosophy

Go provides familiar syntax for functions, type declarations, products
and bindings. ccgo uses these forms to express its own calculus.

The language uses the same constructs for data, types, polymorphism
and proofs.

Types are expressions.

Type constructors are functions.

Dependent types are computed types.

Polymorphic functions are functions taking types.

Propositions are types.

Proofs are values.

Recursion and induction are applications of automatically generated
dependent eliminators.

The compiler checks the logic.
The programmer uses Go-like syntax.
