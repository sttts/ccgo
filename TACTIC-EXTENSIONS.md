# Extending Lean Go tactics

This advanced guide follows the [Lean Go tutorial](web/lean-tutorial.ccgo).
The complete, runnable examples in
[tactic-extensions.ccgo](web/tactic-extensions.ccgo) appear separately under
**Examples** in the IDE. Ordinary proof construction needs none of the host
registration described below.

## Define a source tactic

A `tactic` declaration runs commands on the caller's focused goal:

```go
tactic Identity() {
    intro(p)
    exact(p)
}

theorem Id(P Prop) func(P) P by { Identity() }
```

The generated proof is an ordinary function term. The tactic is executed
during elaboration, so calling the completed theorem does not run it again.
A declaration has a fixed argument list and no logical result type.

Names introduced privately by a tactic belong to that invocation. Its `p`
cannot capture a caller's `p` or silently become a caller-visible binding.

## Pass scoped syntax

Parameter categories specify how an argument is interpreted:

| Category | Meaning |
|----------|---------|
| `Binder` | A caller-supplied binder identity, intentionally introduced by a tactic |
| `Term` | Quoted term syntax, elaborated in the caller's scope when used |
| `TypeExpr` | Quoted syntax which must elaborate to a type |
| `Tactics` | A delayed computation on the existing proof state |
| `String`, `Bool`, `Nat` | Immutable configuration literals |
| `List(A)` | Finite configuration values, written `list(...)` |

These categories are metalevel descriptions, not CC types or evidence.

```go
tactic Introduce(name Binder) { intro(name) }
tactic Close(proof Term) { exact(proof) }
tactic Present(T TypeExpr) { show(T) }
tactic Otherwise(primary Tactics, fallback Tactics) { first(primary, fallback) }
tactic ExplainFailure(message String) { fail(message) }

theorem Reusable(P Prop) func(P) P by {
    Introduce(p)
    Present(P)
    Otherwise(by { ExplainFailure("try another route") }, by { Close(p) })
}
```

`Introduce(p)` intentionally makes the caller's binder available to `Close(p)`.
Using the same `Binder` before introduction is an error. Passing a `Term`
preserves its original lexical scope; it cannot acquire a private binder from
the callee merely because the spelling matches.

In `Otherwise`, each `by` argument is delayed and operates on the existing
goal. In `have(q, Q, by { ... })`, the third argument constructs a new proof
term of type `Q`. The argument category determines this distinction.

An uppercase name exports a tactic. Import aliases and dot imports follow
the ordinary package rules. A tactic's private helpers resolve in its defining
package, while its quoted arguments retain the caller's scopes. Importing a
package reads these definitions without executing their bodies.

## Implement a Go handler

GoCCGo exposes the same checked operations through
[`tactic.Context`](tactic/tactic.go). For a repository-local example, create
`mytactics/identity.go`:

```go
package mytactics

import "github.com/sttts/ccgo/tactic"

func Identity(ctx *tactic.Context, _ tactic.Arguments) error {
    p := ctx.FreshBinder("p")
    if err := ctx.Intro(p); err != nil {
        return err
    }
    return ctx.Exact(tactic.Ref(p))
}
```

`FreshBinder` creates a private name descriptor. `Ref` constructs a reference
to that identity, and `Exact` elaborates and checks the resulting syntax.
Handlers can also use `Refine`, `Apply`, `Have`, `Show`, `Assumption`, delayed
block operations, and validated goal queries and focus.

The registry validates argument categories and arity before calling a handler.
Read arguments with `args.At(i)`:

| Argument | Go value |
|----------|----------|
| `Binder` | `.Binder`; use `tactic.Ref` to build a term reference |
| `Term`, `TypeExpr` | `.Expr`; its `.Syntax()` method returns a parser-tree snapshot |
| `Tactics` | Pass the value to `ctx.Run`, `ctx.Try`, `ctx.First` or `ctx.AllGoals` |
| `String`, `Bool`, `Nat` | `.Text`, `.Boolean`, `.Number` |
| `List(A)` | `.Items`, containing the element values |

`.Source` retains the original argument text, including comments. Expression
snapshots retain source ranges. The expression builders `Apply`, `Lambda`,
`Ref` and `Hole` preserve scoped syntax and submit it to ordinary checking;
they do not create certified kernel values.

## Register and bind the implementation

An embedding Go host constructs a frozen registry. Import the handler package
alongside `tactic` and `typecheck`, then register its implementation:

```go
registry, err := tactic.NewRegistry(tactic.Implementation{
    ImportPath: "github.com/sttts/ccgo/mytactics",
    Export:     "Identity",
    Version:    tactic.APIVersion,
    ID:         "my-identity-v1",
    Targets:    []string{"native", "wasm"},
    Handler:    mytactics.Identity,
})
if err != nil {
    return err
}

result := typecheck.CheckWithOptions(filename, source, typecheck.CheckOptions{
    Registry: registry,
})
```

The identity handler has no parameters. For a handler taking quoted proof
syntax, for example, set `Parameters: []tactic.Category{tactic.Term}` and
declare its source parameter as `proof Term`. `tactic.BinderCategory` is the
Go constant for the source category `Binder`.

The matching ccgo declaration is:

```go
import "ccgo/goccgo"

extern tactic MyIdentity() = goccgo.Bind("github.com/sttts/ccgo/mytactics", "Identity")

theorem Id(P Prop) func(P) P by { MyIdentity() }
```

The two strings identify an entry already linked into the host. `goccgo.Bind`
is a link-time intrinsic, not a download or dynamic Go import. The declared
parameter schema must match the registry. Duplicate entries, incompatible API
versions and missing target support produce errors. Change the deterministic
implementation `ID` when its behavior changes; the inventory fingerprint
includes identities, schemas, versions and targets.

`CheckWithOptions` supplies this registry to an embedded checker.
For a module graph, set `module.Options.Registry` before checking it.
Supplying a registry replaces the default inventory; include any default
entries that your host still needs.

## Link into the shipped language server and Web IDE

The shipped hosts use the registry in [`goccgo/registry.go`](goccgo/registry.go).
To include the new handler, import `mytactics` there and add its descriptor to
the existing `tactic.NewRegistry(...)` call. Keep handler packages dependent
on `tactic`; put checker and registry wiring in the host to avoid import cycles.

Both the native language server and the WASM checker use this same inventory.
The `ccgo/hostTactics` request reports its implementations and fingerprint.
The existing `goccgo.Identity` entry is a working example available in both
targets and used by the runnable extension tutorial.

Run `go test -race ./...`, `go vet ./...` and `npm run build`. The build links
the selected handlers into WASM; GitHub Actions tests and publishes the static
site. Generated WASM remains ignored by Git. Visitors open the page directly;
there is no browser extension to install and no runtime plugin download.
The one-line `ccgo.mod` format remains unchanged. Go dependency configuration
belongs to the host's Go module.

## Transactions, completion and limits

A whole source or Go tactic invocation is transactional. Returning an error
restores its assignments, goals, introduced binders and constraints, including
changes made by successful inner operations. A recovered host panic interrupts
execution; `first` and `try` do not hide it as a failed search branch.

Returning `nil` with open goals leaves an incomplete construction. Completion
still requires all explicit obligations and deferred conversion constraints
to be resolved and the generated proof to pass final checking. A boolean Go
result asserting that a claim is true cannot replace a proof term.

`Context` is valid only during its handler invocation. Do not retain it for
later operations. Goal handles are validated against their session and focus;
solved or foreign handles cannot be used as fresh goals.

Limits and cancellation are shared through nested calls and failed alternatives.
Long-running Go algorithms should call `ctx.Checkpoint()` and propagate its
error. Native callbacks cooperate with cancellation between checked operations;
they cannot be forcibly preempted in process. The Web IDE can terminate a
stalled worker while retaining the editable draft.

[TACTICS.md](TACTICS.md) specifies contextual goals, hygiene, transactions and
the logical completion rules in detail. General metalevel functions, grammar
plugins and further automation libraries remain later extensions.
