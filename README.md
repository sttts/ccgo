<img src="web/assets/ccgo-logo.png" alt="ccgo Gopher with a lambda cube on its chest" width="180" />

[**Open the web IDE →**](https://sttts.github.io/ccgo/)

# ccgo

**A learning tool for the Calculus of Constructions in Go-like syntax: types,
dependent functions and proofs, using the same language constructs.**

**Don't bet your next Millennium Prize Problem proof on it. 😉**

Foundations: [Calculus of Constructions](https://courses.grainger.illinois.edu/cs522/sp2016/TheCalculusOfConstructions.pdf)
by [Thierry Coquand](https://www.chalmers.se/en/persons/coquand/) and Gérard Huet;
[Calculus of Inductive Constructions](https://docs.rocq-prover.org/master/refman/language/cic.html),
with [Coquand and Paulin's inductive types](https://link.springer.com/chapter/10.1007/3-540-52335-9_47).

Inspired by [Go](https://go.dev/) for syntax,
[Rocq/Coq](https://rocq-prover.org/) and [Lean](https://lean-lang.org/) for proofs,
[Proof General](https://proofgeneral.github.io/) for proof feedback, and
[Scheme](https://www.scheme.org/) for the REPL.
The editor uses [Monaco](https://microsoft.github.io/monaco-editor/).

[Tutorial](web/tutorial.ccgo) · [Language](LANGUAGE.md) ·
[IDE guide](IDE.md) · [Tactic design](TACTICS.md)

## Types are values

```go
package basics

func Identity(T Type, value T) T {
    return value
}

func Swap(A, B Type, a A, b B) (B, A) {
    return b, a
}

var answer int = Identity(42)
var text, number = Swap(42, "hello")
```

Types are ordinary arguments: `Identity(42)` infers `T = int`;
`Swap` returns a `string` and an `int`. Types can also depend on values.
`Type` means `Type(0)`, with `Type(n)` itself in `Type(n+1)`.

## Programs are proofs

Read a type as a proposition and a value as its evidence. The universe `Prop`
groups propositions; functions turn assumptions into conclusions.

```go
package proofs

type Implies(P, Q Prop) func(P) Q

func Compose(P, Q, R Prop, pq Implies(P, Q), qr Implies(Q, R), p P) R {
    return qr(pq(p))
}

type Equal(T Type, x T, y T) func(P func(T) Prop, proof P(x)) P(y)

func Refl(T Type, x T) Equal(T, x, x) {
    return func(P func(T) Prop, proof P(x)) P(x) {
        return proof
    }
}
```

`Compose` combines `P → Q`, `Q → R` and a proof of `P` to prove `R`.
`Refl` proves `x = x` by returning the evidence unchanged.
Both are ordinary functions checked by the same type system.

The [tutorial](web/tutorial.ccgo) continues through conjunction, disjunction,
boolean laws, induction, indexed vectors, the ASCII lambda cube and universes.
Seven `?` exercises have hints and solutions. A `?` is an open proof or program
term; `_` is an ignored binder or pattern wildcard.

## Lean Go: interactive proofs

Lean Go constructs proofs with tactics while preserving the same types and
fixed function arity. `intro` introduces a parameter list; `exact` closes a goal;
`refine` allows `?` subgoals; `apply` creates the missing argument goals.

```go
theorem Compose(P, Q, R Prop, pq func(P) Q, qr func(Q) R) func(P) R by {
    intro(p)
    have(q, Q, by { exact(pq(p)) })
    exact(qr(q))
}
```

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

## Run it locally

The implementation is written in Go. The native REPL uses the same evaluator
as the browser:

```sh
go run ./cmd/iccgo
```

```text
> var answer = 40 + 2
answer = 42 : int
> answer + 1
43 : int
> :quit
```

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

The preview is served at <http://127.0.0.1:4173/ccgo/>. The build generates
the WASM checker and static assets in `dist/`; generated files are ignored
by Git. GitHub Actions runs the Go and browser tests, builds the site and
deploys successful `main` builds to GitHub Pages.

For browser tests, run `npx playwright install --with-deps chromium`, then
`npm run test:browser`. On macOS the tests use installed Google Chrome.
Set `CCGO_PREVIEW_PORT` to use a separate preview port when testing a worktree.
The native language server runs with `go run ./cmd/ccgo-lsp` over stdio.

## Advanced: extending Lean Go tactics

[Extending tactics](TACTIC-EXTENSIONS.md) explains reusable `tactic`
definitions, scoped syntax arguments and GoCCGo handlers for native and WASM
builds. The runnable [tactic-extensions.ccgo](web/tactic-extensions.ccgo)
examples are available separately under **Examples** in the IDE.

## License

[Apache 2.0](LICENSE).

The logo adapts [Renée French's Go Gopher](https://go.dev/blog/gopher),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
with a hand-drawn lambda-cube emblem.
