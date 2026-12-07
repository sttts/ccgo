<img src="web/assets/ccgo-logo.png" alt="ccgo Gopher holding a lambda cube" width="180" />

[**Open the web IDE →**](https://sttts.github.io/ccgo/)

# ccgo

**A learning tool for the Calculus of Constructions in Go-like syntax: types,
dependent functions and proofs, using the same language constructs.**

**Don't bet your next Millennium Prize Problem proof on it. 😉**<sup>[1](#correctness)</sup>

Foundations: [Calculus of Constructions](https://courses.grainger.illinois.edu/cs522/sp2016/TheCalculusOfConstructions.pdf)
by [Thierry Coquand](https://www.chalmers.se/en/persons/coquand/) and Gérard Huet;
[Calculus of Inductive Constructions](https://docs.rocq-prover.org/master/refman/language/cic.html),
with [Coquand and Paulin's inductive types](https://link.springer.com/chapter/10.1007/3-540-52335-9_47).

Inspired by [Go](https://go.dev/) for syntax,
[Rocq/Coq](https://rocq-prover.org/), [Lean](https://lean-lang.org/),
[Agda](https://wiki.portal.chalmers.se/agda/) and
[Minlog](https://github.com/minlog-system/minlog) for proofs,
[Proof General](https://proofgeneral.github.io/) for proof feedback, and
[Scheme](https://www.scheme.org/) for the REPL.
The editor uses [Monaco](https://microsoft.github.io/monaco-editor/).

[Tutorial](web/tutorial.ccgo) · [Language](LANGUAGE.md) ·
[IDE guide](IDE.md) · [Tactic design](TACTICS.md)

## Contents

- [Go Like Terms with Few Extensions](#go-like-terms-with-few-extensions)
- [Programs are proofs](#programs-are-proofs)
- [Types are values](#types-are-values)
- [The lambda cube](#the-lambda-cube)
- [Induction and recursion](#induction-and-recursion)
- [Lean Go: interactive proofs](#lean-go-interactive-proofs)
- [The Riemann hypothesis](#the-riemann-hypothesis)
- [Correctness](#correctness)
- [Run it locally](#run-it-locally)
- [Build and test](#build-and-test)
- [Advanced: extending Lean Go tactics](#advanced-extending-lean-go-tactics)
- [License](#license)

## Go Like Terms with Few Extensions

```go
package terms

type Point struct { X int; Y int }
type Maybe(T Type) sum { None struct{}; Some T }

func UnwrapOr(T Type, value Maybe(T), fallback T) T {
    switch value {
    case Maybe(T){None: _}: return fallback
    case Maybe(T){Some: x}: return x
    }
}

const increment func(int) int = func(n int) int { return n + 1 }
const point Point = Point{X: increment(41), Y: 0}
const optional Maybe(Point) = Maybe(Point){Some: point}
const chosen Point = UnwrapOr(optional, Point{X: 0, Y: 0})
```

A `struct` contains all its fields; a `sum` chooses one constructor.
`func(int) int` is a function type, and `func(n int) int { ... }` is a function
abstraction. `T Type` abstracts over a type, making `Maybe` a type constructor.
Calls use Go-style argument lists; the type argument to `UnwrapOr` is inferred.

`const` names an immutable value, including functions, records and proofs.
Local `var` bindings and `:=` can be assigned; global `var` remains supported
as an immutable spelling for compatibility. Every binding needs a value or `?`.

### The Ellipse: `?`

`?` is a placeholder for a term of **any expected type**. Think of
`panic("TODO")` in a Go function stub: **there is work left to do here**.

```go
package unfinished

const number int = ?
const message string = ?
func Todo(T Type) T { return ? }
```

Each `?` leaves an open goal. The IDE shows its expected type and local
context: `int`, `string`, and `T` above, with `T Type` available inside `Todo`.
The enclosing declaration stays incomplete until the goal is solved.
Completed programs and proofs have no open goals.

## Programs are proofs

Read a type as a proposition and a value as its evidence. The universe `Prop`
groups propositions; functions turn assumptions into conclusions.

```go
package proofs

type True func(P Prop, p P) P
type False func(P Prop) P

// ∀ x : T, P(x).
type ForAll(T Type, P func(T) Prop) func(x T) P(x)

// ∃ x : T, P(x).
type Exists(T Type, P func(T) Prop) func(R Prop, use func(x T, proof P(x)) R) R

const truth True = func(P Prop, p P) P { return p }

func FromFalse(P Prop, impossible False) P {
    return impossible(P)
}

func ExistsIntro(T Type, P func(T) Prop, x T, proof P(x)) Exists(T, P) {
    return func(R Prop, use func(x T, proof P(x)) R) R {
        return use(x, proof)
    }
}

type Equal(T Type, x T, y T) func(P func(T) Prop, proof P(x)) P(y)

func Refl(T Type, x T) Equal(T, x, x) {
    return func(P func(T) Prop, proof P(x)) P(x) {
        return proof
    }
}

// Congruence transports equality through a function.
func Cong(A, B Type, f func(A) B, x, y A, xy Equal(A, x, y)) Equal(B, f(x), f(y)) {
    return xy(func(t A) Prop { return Equal(B, f(x), f(t)) }, Refl(B, f(x)))
}

// ∀ x : int, x = x.
const reflexivity ForAll(int, func(x int) Prop { return Equal(int, x, x) }) =
    func(x int) Equal(int, x, x) { return Refl(int, x) }

// ∃ x : int, x = 42.
const witness Exists(int, func(x int) Prop { return Equal(int, x, 42) }) =
    ExistsIntro(int, func(x int) Prop { return Equal(int, x, 42) }, 42, Refl(int, 42))

// Same proofs, now dressed for a mathematics paper.
type ∀(T Type, P func(T) Prop) = ForAll(T, P)
type ∃(T Type, P func(T) Prop) = Exists(T, P)
const unicodeReflexivity ∀(int, func(x int) Prop { return Equal(int, x, x) }) = reflexivity
const unicodeWitness ∃(int, func(x int) Prop { return Equal(int, x, 42) }) = witness
```

`True` has a proof; a proof of `False` would prove any proposition.
`ForAll(T, P)` proves `P(x)` for every `x`; `Exists(T, P)` supplies a witness
and its proof to a consumer. These definitions use functions alone.
`Refl` proves `x = x` by returning the evidence unchanged.
`∀` and `∃` are optional ordinary names for these same quantifiers; their
calls retain Go-style argument lists.

## Types are values

```go
package basics

func Identity(T Type, value T) T {
    return value
}

func Swap(A, B Type, a A, b B) (B, A) {
    return b, a
}

const answer int = Identity(42)
const text, number = Swap(42, "hello")
```

Types are ordinary arguments: `Identity(42)` infers `T = int`;
`Swap` returns a `string` and an `int`. Types can also depend on values.
`Type` means `Type(0)`, with `Type(n)` itself in `Type(n+1)`.

Keep output requests in the source with `term`, `eval`, and `extract`:

```go
func F(x int) int { return 1 + 2 }
term F  // Shows the function with its unreduced body.
eval F  // Shows func(x int) int { return 3 }.
extract FCode = F  // Shows named proof-erased code without evaluation.
```

All three display their results automatically in the IDE and work in the REPL.
Extraction displays a Go-like intermediate program, not a native Go backend.

## The lambda cube

Henk Barendregt introduced the lambda cube in
[Introduction to generalized type systems (1991), §2](https://homepages.inf.ed.ac.uk/wadler/papers/barendregt/pure-type-systems.pdf).
Its eight corners classify three independent extensions of ordinary functions:

```text
             G-------------H
            /|            /|
           / |           / |
          C-------------D  |
          |  |          |  |
          |  E----------|--F
          | /           | /
          |/            |/
          A-------------B
```

- **A → B: polymorphism** — terms depending on types.
- **A → C: type operators** — types depending on types.
- **A → E: dependent types** — types depending on terms.

Terms depending on terms are present at every corner. Each parallel edge adds
the same feature; H combines all three in the Calculus of Constructions.

| Corner | System | Example term in ccgo syntax |
| --- | --- | --- |
| A | λ→, simply typed | `func(x int) int { return x }` |
| B | λ2, System F | `func(A Type, x A) A { return x }` |
| C | λω_, type operators | `func(A Type) Type { return func(A) A }` |
| D | λω, System Fω | `func(F func(Type) Type, A Type, x F(A)) F(A) { return x }` |
| E | λP, dependent types | `func(x A, p P(x)) P(x) { return p }` |
| F | λP2 | `func(A Type, P func(A) Type, x A, p P(x)) P(x) { return p }` |
| G | λPω_ | `func(A Type, P func(A) Type, x A) Type { return func(P(x)) P(x) }` |
| H | λC, Calculus of Constructions | `func(A Type, P func(A) Type, x A, F func(Type) Type, p F(P(x))) F(P(x)) { return p }` |

At E, `A Type` and the family `P func(A) Type` are already in the context.
`ω_` denotes weak omega, without polymorphism. These examples illustrate the
dependencies using ccgo's universe hierarchy and primitive types.

The [tutorial](web/tutorial.ccgo) continues through conjunction, disjunction,
boolean laws, induction, indexed vectors, the ASCII lambda cube and universes.
Small `?` exercises have hints and solutions. A `?` is an open proof or program
term; `_` is an ignored binder or pattern wildcard.

## Induction and recursion

Every inductive `sum` gets a dependent recursion operator, `.Rec`. Its motive
chooses a result type for each input; each recursive constructor field supplies
an already computed result. Here is addition, followed by a proof of
**∀ n : Nat, n + 0 = n**, using `Equal`, `Refl` and `Cong` from above:

```go
type Nat sum { Zero struct{}; Succ Nat }
const zero Nat = Nat{Zero: {}}
const one Nat = Nat{Succ: zero}
const two Nat = Nat{Succ: one}

func Add(n, m Nat) Nat {
    return Nat.Rec(
        func(Nat) Type { return Nat },
        m,
        func(k Nat, ih Nat) Nat { return Nat{Succ: ih} },
        n,
    )
}

func AddZero(n Nat) Equal(Nat, Add(n, zero), n) {
    return Nat.Rec(
        func(k Nat) Prop { return Equal(Nat, Add(k, zero), k) },
        Refl(Nat, zero),
        func(k Nat, ih Equal(Nat, Add(k, zero), k)) Equal(Nat, Add(Nat{Succ: k}, zero), Nat{Succ: k}) {
            return Cong(Nat, Nat, func(x Nat) Nat { return Nat{Succ: x} }, Add(k, zero), k, ih)
        },
        n,
    )
}

const twoPlusZero Equal(Nat, Add(two, zero), two) = AddZero(two)
```

At `Zero`, `.Rec` returns the base case. At `Succ(k)`, it calls the step with
`k` and the recursive result for `k`. For `AddZero`, that result `ih` is the
induction hypothesis; `Cong` lifts it through `Succ`.

### Imperative syntax and the recursive argument

Direct recursion selects its decreasing argument with `rec`. The following
helper and loop compute the same count using the `Nat` definitions above:

```go
func CountRecursive(rest rec Nat, count int) int {
    switch rest {
    case Nat{Zero: _}: return count
    case Nat{Succ: k}: return CountRecursive(k, count + 1)
    }
}

func Count(rest Nat) int {
    var count = 0
    for {
        switch rest {
        case Nat{Zero: _}: return count
        case Nat{Succ: k}: rest = k; count++
        }
    }
}

const recursiveCount int = CountRecursive(two, 0) // 2
const imperativeCount int = Count(two)          // 2
```

`rest rec Nat` keeps the type `Nat` and the same argument list. The recursive
call must use a strictly smaller stored child such as `k`; an unchanged or
reconstructed argument is rejected. The loop infers the same decrease from
`rest = k` while its accumulator grows. Assignments become immutable variable
versions, and the loop becomes a recursive helper checked by the core.

## Lean Go: interactive proofs

For proofs, **`func`, `theorem`, `lemma` and `corollary` all declare the same
ordinary functions**. These four definitions have the same type and behavior:

```go
func IdentityFunc(P Prop, p P) P { return p }
theorem IdentityTheorem(P Prop, p P) P { return p }
lemma IdentityLemma(P Prop, p P) P { return p }
corollary IdentityCorollary(P Prop, p P) P { return p }
```

Each has type `func(P Prop, p P) P`, can be called and passed as a value, and
reduces to the same proof. The proof labels describe a mathematical role and
add a check that the declaration returns one proposition in `Prop`; `func`
also supports ordinary data results.

All four accept an ordinary body or `by { ... }`. Tactics construct the same
checked terms; **`func` can use tactics too**:

```go
func Compose(P, Q, R Prop, pq func(P) Q, qr func(Q) R) func(P) R by {
    intro(p)
    have(q, Q, by { exact(pq(p)) })
    exact(qr(q))
}
```

`intro` introduces a complete parameter list; `exact` closes a goal;
`refine` allows `?` subgoals; `apply` creates the missing argument goals.
The [Lean Go tutorial](web/lean-tutorial.ccgo) has five exercises and solutions.
Completed terms pass the independent core checker. Unfinished obligations stay
visible; there is no `admit` or `sorry`.

## The Riemann hypothesis

[**Open the proof in the IDE →**](https://sttts.github.io/ccgo/#file=riemann/riemann.ccgo&line=32&column=6)

Every nontrivial zero of zeta has real part 1/2. The
[Riemann project](web/riemann/) checks this statement against an explicit
mathematical model and leaves exactly one proof unfinished:

```go
package riemann

import "example.com/riemann/logic"
import "example.com/riemann/real"
import "example.com/riemann/complex"
import "example.com/riemann/analysis"
import "example.com/riemann/zeta"

type RiemannHypothesis(R real.Numbers, Zeta func(complex.Number(R)) complex.Number(R)) func(
    s complex.Number(R),
    regular logic.Not(logic.Equal(complex.Number(R), s, complex.One(R))),
    zero logic.Equal(complex.Number(R), Zeta(s), complex.Zero(R)),
    nontrivial logic.Not(zeta.TrivialZero(R, s)),
) logic.Equal(R.Value, s.Real, real.Half(R))

func RiemannProof(
    R real.Numbers,
    realLaws real.CompleteOrderedField(R),
    A analysis.Elementary(R),
    elementaryLaws analysis.StandardElementary(R, A),
    Zeta func(complex.Number(R)) complex.Number(R),
    zetaLaws zeta.Definition(R, A, Zeta),
) RiemannHypothesis(R, Zeta) {
    return ?
}
```

The supporting files define logic, ordered fields, complex arithmetic,
limits, derivatives and zeta's analytic characterization. The model and its
laws are explicit parameters; constructing them is separate work.
The `?` remains the conjecture's open proof. See the
[official problem statement](https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf).

## Correctness

The Go checker elaborates programs into a core that independently checks the
result.

For extra peace of mind, I am exploring consistency through translation into
Lean's kernel as a side experiment. **This verification work is unfinished.**
The [current Lean model](correctness/README.md) proves relative consistency for
a formalized logical fragment. Connecting it to the full language and its Go
implementation remains open. See the [scope of the
result](correctness/README.md#scope-of-the-result).

## Run it locally

The implementation is written in Go. The native REPL uses the same evaluator
as the browser:

```sh
go run ./cmd/iccgo
```

```text
> const answer = 40 + 2
answer = 42 : int
> answer + 1
43 : int
> :quit
```

To check a lesson and report its number of open goals, run
`go run ./cmd/iccgo -check -standalone web/advent/dec-1.ccgo`.
For files in a ccgo module, omit `-standalone` to resolve sibling declarations and local imports.

The parser, checker, functional core, interpreter, REPL, language server and
Web IDE are implemented. ccgo is an independent language with pure,
terminating computation. Local assignments and loops elaborate to immutable
variable versions and structurally terminating recursive helpers; the core
independently checks the result.

See [LANGUAGE.md](LANGUAGE.md) for the language and current limits.

## Build and test

Development requires Go 1.25 or later and Node.js 22.12 or later:

```sh
go test -race ./...
go vet ./...
npm ci
npm test
npm run build
npm run preview
```

The first build also downloads the pinned Lean browser runtime and library
archives (about 1.2 GB of build input). Generated Lean assets are cached under
`web/generated/` and are included in the static site. GitHub Actions caches
the prepared assets; no WASM or generated libraries are committed. The IDE
downloads Lean only when a `.lean` file is opened. See [Lean files](IDE.md#lean-4-files).

Lean's semantic editor module is compiled in CI with the matching 32-bit
compiler. To enable Lean and Mathlib locally, install the versioned browser
library and download the `lean-editor` artifact from a playground CI run matching
the current `web/lean-check.lean` source:

```sh
node scripts/lean/library-assets.mjs browser web/generated/lean-assets
gh run download RUN_ID --name lean-editor --dir web/generated/lean-assets
npm run build
```

The separate [library workflow](.github/workflows/lean-library.yml) builds Mathlib
with Lake when its pinned inputs change. It checks the complete library and the
Lean browser cases before publishing immutable, hashed release archives. Normal
PR checks reuse those archives and compile only the small editor module;
editor changes do not rebuild Mathlib. Go and JavaScript tests run independently.
The first publication of new library inputs must finish before the playground
build can use them. The library workflow then retries matching playground builds
that failed while waiting for that release. An already published version is
reused without rebuilding the library, including during further edits to the PR.

The i386 compiler and Lake build scripts are in [scripts/lean](scripts/lean);
their Linux build dependencies are listed in the library workflow.
Lake runs during the library build; the browser needs no Lake installation.

The preview is served at <http://127.0.0.1:4173/ccgo/>. The build generates
the WASM checker and static assets in `dist/`; generated files are ignored
by Git. GitHub Actions runs the Go and browser tests, builds the site and
deploys successful `main` builds to GitHub Pages.

For browser tests, run `npx playwright install --with-deps chromium`, then
`npm run test:browser`. On macOS the tests use installed Google Chrome.
Set `CCGO_PREVIEW_PORT` to use a separate preview port when testing a worktree.
The native language server runs with `go run ./cmd/ccgo-lsp` over stdio.
See [IMPLEMENTATION.md](IMPLEMENTATION.md) for Go package responsibilities,
typechecker APIs and the language-server protocol.

## Advanced: extending Lean Go tactics

[Extending tactics](TACTIC-EXTENSIONS.md) explains reusable `tactic`
definitions, scoped syntax arguments and GoCCGo handlers for native and WASM
builds. The runnable [tactic-extensions.ccgo](web/tactic-extensions.ccgo)
examples are available separately under **Examples** in the IDE.

## License

[Apache 2.0](LICENSE).

The logo adapts [Renée French's Go Gopher](https://go.dev/blog/gopher),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
holding a hand-drawn lambda cube.
