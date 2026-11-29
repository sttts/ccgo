# Lean Go: tactics, proof declarations and GoCCGo

**Lean Go** names ccgo's tactic and proof-declaration extension. The initial
profile is implemented: proof declarations, typed `by` expressions, contextual
goals, the vocabulary in sections 6.1–6.9, scoped source tactics and imports,
and statically linked GoCCGo handlers for native and WASM execution.
[LANGUAGE.md](LANGUAGE.md) describes the underlying language.
For a practical advanced guide to defining and linking extensions, see
[TACTIC-EXTENSIONS.md](TACTIC-EXTENSIONS.md).

`typecheck.CheckWithOptions` accepts a frozen `tactic.Registry`, a cancellation
context and limits for steps, nesting, goals, syntax, trace and elapsed time.
Zero limits select defaults. `Module.Options` applies these options throughout
a package graph. Completed constructions erase their elaboration-time goal
references and pass through the shared core's independent verifier. The same
ordinary core terms are used by the interpreter and browser evaluator.
Deferred conversion constraints must all be discharged without assigning new
metavariables before a construction is accepted.

The IDE exposes input/output checkpoints through `ccgo/inspect.proofState`
and version-required `ccgo/proofState`. `ccgo/hostTactics` reports the linked
inventory and its fingerprint. The default inventory includes
`github.com/sttts/ccgo/goccgo:Identity`, with the same implementation in both
targets. Source imports use the virtual intrinsic package `ccgo/goccgo`;
no Go code is fetched or loaded dynamically.

Equality, rewriting, cases and induction tactics in section 6.10, general
metalevel functions, and the other extensions listed in section 14 are deferred.
The native term forms remain usable as tactic arguments. Host handlers execute
synchronously and must cooperate with cancellation by using checked operations;
an in-process Go callback cannot be forcibly preempted. The browser can terminate
its language worker and retain the editable draft.

The words **must**, **must not** and **may** describe the contract of Lean Go.
The Go host API lives in [`tactic`](tactic/tactic.go).

Contents:

- [Purpose and architecture](#1-purpose-and-architecture)
- [Proof declarations](#2-proof-declarations)
- [Surface syntax](#3-tactic-expressions-and-surface-syntax)
- [Logical and elaboration state](#4-logical-and-elaboration-state)
- [Tactic calculus](#5-the-tactic-calculus)
- [Initial tactics](#6-initial-tactic-vocabulary)
- [Defining tactics](#7-defining-tactics-in-ccgo)
- [Packages and imports](#8-packages-and-imports)
- [GoCCGo](#9-host-interface-and-goccgo)
- [Limits and errors](#10-resource-use-determinism-and-errors)
- [IDE and language server](#11-ide-and-language-server-behavior)
- [Worked construction](#12-worked-construction)
- [Conformance requirements](#13-conformance-requirements)
- [Implementation sequence](#14-implementation-sequence-and-deferred-design)

## 1. Purpose and architecture

Proofs should support both ordinary ccgo terms and interactive, goal-directed
construction. Tactics should be definable in ccgo, exported from packages and
imported using the same package mechanism as other declarations. GoCCGo
additionally permits implementations of tactics and elaboration helpers in Go.

There are three layers:

| Layer | Input and responsibility | Result |
|-------|--------------------------|--------|
| CC/CIC kernel | Check universes, types, terms, conversion and permitted elimination | A checked judgment |
| Tactic calculus | Construct terms using contexts, goals and contextual metavariables | A term, or an incomplete construction |
| GoCCGo | Implement host operations through the tactic interface | The same checked refinements as ccgo tactics |

A successful tactic execution is not itself evidence that a proposition is
true. Before accepting a declaration, the kernel must check its completed
term, with all inference constraints discharged and all metavariables
resolved. This applies equally to built-in, imported and Go-backed tactics.

The generated program contains ordinary ccgo terms. Executing tactics belongs
to elaboration; calling a proved function does not rerun its tactic script.

## 2. Proof declarations

### 2.1. `theorem`, `lemma` and `corollary`

These declarations use the parameter and result syntax of `func`:

```go
theorem Compose(
    P, Q, R Prop,
    pq func(P) Q,
    qr func(Q) R,
) func(P) R by {
    intro(p)
    exact(qr(pq(p)))
}
```

For proofs, `func`, `theorem`, `lemma` and `corollary` declare the same ordinary
functions with the same types, calls and evaluation. Their different names
communicate the mathematical role of a declaration: a function, a theorem,
a supporting lemma or a consequence. All four accept ordinary bodies or
`by { ... }`; tactics also work in a `func` declaration.

After checking the parameters in source order, the declared result `P` must
satisfy `P : Prop` in that parameter context. Each proof declaration has one
proposition result. Ordinary functions retain their own result-list rules.

Parameters may include data, types, propositions and proofs. Quantification
over them uses the existing rules for dependent function types and the
impredicative universe `Prop`.

Proof declarations share ordinary package visibility, name resolution,
argument inference and call syntax with functions. An uppercase initial
letter exports a declaration. The first design adds no separate opacity or
axiom rule: checked bodies have the same transparency as ordinary function
definitions. A bodyless proof declaration is an error.

`func` remains valid for declarations returning proofs.

### 2.2. Ordinary bodies

A proof declaration may have an ordinary body:

```go
lemma ModusPonens(P, Q Prop, pq func(P) Q, p P) Q {
    return pq(p)
}
```

Its body is checked against the declared proposition using the existing
rules. The keyword introduces no additional computational construct.

### 2.3. Direct tactic bodies

A body introduced by `by` is shorthand for returning a tactic expression:

```go
theorem Identity(P Prop) func(P) P by {
    intro(p)
    exact(p)
}
```

It elaborates to the same logical term as:

```go
func Identity(P Prop) func(P) P {
    return func(p P) P {
        return p
    }
}
```

The theorem's declared parameters are already in the initial context. In
this example `P` is available before `intro(p)` runs; `intro(p)` introduces
the parameter of the result function.

## 3. Tactic expressions and surface syntax

### 3.1. `by` constructs a term

`by { ... }` is an expression checked against an expected type. It may occur
wherever such a type is available:

```go
const identity func(P Prop, p P) P = by {
    intro(P, p)
    exact(p)
}

const answer int = by {
    exact(42)
}
```

Tactic construction can produce ordinary data as well as proofs. The
restriction to a result in `Prop` belongs to proof declarations, not to
the `by` expression itself. Kernel restrictions on eliminating proofs into
data continue to apply.

The initial version requires an expected type. An unannotated binding such
as `const value = by { ... }` produces a diagnostic requesting an annotation
when no surrounding constraint determines its type. Executing an arbitrary
script to guess its own initial goal is not an inference rule.

### 3.2. Calls, delimiters and names

Tactics use call syntax:

```go
intro(p)
exact(proof)
apply(f)
have(q, Q, pq(p))
```

Round parentheses delimit arguments. Braces delimit blocks. Newline and
semicolon handling follows ccgo's Go-inspired rules. Tactics do not require
indentation-sensitive parsing.

Names such as `intro`, `exact` and `apply` are declarations in a tactic
prelude, not new parser keywords. An implementation must accept an arbitrary
qualified call in a tactic block before knowing whether it denotes a
built-in, a ccgo definition or a Go-backed definition.

The initial new keywords are `theorem`, `lemma`, `corollary`, `by`, `tactic`
and `extern`. Importing a package does not change the lexer or grammar.

### 3.3. Grammar outline

The following is an outline; existing expression, parameter and type
productions retain their definitions in the main language:

```text
ProofDecl    = ProofKeyword Name Parameters Result ProofBody .
ProofKeyword = "theorem" | "lemma" | "corollary" .
ProofBody    = OrdinaryBlock | "by" TacticBlock .

ByExpr       = "by" TacticBlock .
TacticDecl   = "tactic" Name MetaParameters TacticBlock .
ExternDecl   = "extern" "tactic" Name MetaParameters "=" HostBinding .

TacticBlock  = "{" [ TacticStmt { Separator TacticStmt } [ Separator ] ] "}" .
TacticStmt   = QualifiedName "(" [ SyntaxArguments ] ")" | "?" .
```

The grammar preserves argument syntax and source ranges. The resolved
tactic's signature determines whether an argument is a binder, a term, a
type expression, a block or a metalevel value. Balanced argument parsing
must preserve nested calls, literals, comments and nested `by` blocks.

Full user-defined grammar extensions are outside this initial design.
Extending the set of callable tactics requires no grammar extension.

### 3.4. Term blocks and tactic blocks

The signature of the enclosing call distinguishes these cases:

```go
have(q, Q, by {
    exact(pq(p))
})

first(by {
    assumption()
}, by {
    apply(f)
})
```

The third argument of `have` constructs a term of type `Q`, with its own
root goal. The arguments of `first` are delayed tactic computations acting
on the caller's existing goal. Although both use `by { ... }`, their
expected argument categories differ. This distinction must be explicit in
the resolved signature and editor information.

## 4. Logical and elaboration state

### 4.1. Kernel judgments

Write a kernel judgment as:

```text
Sigma ; Gamma |- t : A
```

`Sigma` is the checked global environment. `Gamma` is an ordered context of
local bindings. Every binding's type is well formed using preceding
bindings. Definitional equality, written `A == B` below, is the kernel's
conversion relation; this notation does not refer to a boolean `==`
expression in source code.

The kernel checks completed terms without unresolved elaboration
metavariables. The tactic engine may temporarily manipulate terms containing
such metavariables, but those terms are not completed kernel evidence.

### 4.2. Contextual metavariables

Each metavariable has an immutable declaration:

```text
m : [Gamma_m] A_m
```

It represents a missing term of type `A_m` in exactly the recorded context
`Gamma_m`. Its assignment is an expression abstracted over that context.
This contextual abstraction is elaborator machinery, not a source-level
curried function.

A use `m[rho]` supplies an explicit, well-typed substitution from its
recorded context into the use site's context. Its assignment must:

1. Have the declared type under the recorded context.
2. Refer only to permitted local identities and checked global declarations.
3. Pass an occurs check, including dependencies through other metavariables.
4. Respect universe constraints and the kernel's elimination restrictions.

A solution cannot capture a binder introduced in another branch or escape
the scope of a local hypothesis. Printed names are not binder identities.

There are two kinds of metavariable:

- **Goal metavariables** represent user-visible missing terms.
- **Inference metavariables** represent implicit arguments and elaboration
  constraints. They cannot silently become assumptions when inference fails.

### 4.3. Proof state

An abstract state is:

```text
S = (Sigma, M, C, G, F, D)
```

| Field | Meaning |
|-------|---------|
| `Sigma` | Immutable checked declarations available to this construction |
| `M` | Contextual metavariable declarations and assignments |
| `C` | Pending typing, conversion and universe constraints |
| `G` | Ordered user-visible goals, identified by metavariable identity |
| `F` | Focus frames restricting which goals the current block owns |
| `D` | Diagnostics, source mappings and execution trace |

The **main goal** is the first unsolved goal in the current focus frame.
Solved goals are removed from the visible queue, while their assignments
remain in `M`. Goal types and contexts are displayed after applying known
assignments and bounded normalization.

A fresh `by` expression starts with a root goal `[Gamma] A`. Its result is
the root's completed assignment. A nested `by` shares its enclosing
elaboration session's metavariables and constraints but owns a separate
root and focus frame. This records dependencies on unfinished nested
constructions without giving the nested block permission to refine unrelated
goals. Independent top-level constructions use separate sessions.

Evaluation also has an execution context `R`, containing the fresh-identity
allocator, operation budgets, cancellation state and diagnostic tracing.
These resources are not transactional. The `run(t, S)` notation below
implicitly threads the same `R` through every call and alternative.

### 4.4. Unification

Unification may assign inference metavariables and propagate already
justified constraints. It must preserve the contextual typing rules above.
It may be incomplete: an unsupported equation yields remaining goals or a
diagnostic, rather than an unjustified solution.

Proof irrelevance is available only through kernel conversion after the
proposition types agree. It does not identify arbitrary propositions or
allow a metavariable of the wrong universe to be assigned.

No tactic may add a new equation to definitional equality. A rewrite using
propositional equality must construct a term using an admissible equality
eliminator or a checked substitution theorem.

## 5. The tactic calculus

### 5.1. Computations and outcomes

At the metalevel, a computation has a result type `A`:

```text
Tactic(A) = State -> Outcome(A)

Outcome(A) = Success(A, State)
           | Failure(Diagnostic)
           | Interrupted(Reason)
```

This is semantic notation, not a new source-level CC type former. `State`,
syntax values and capabilities to refine goals belong to elaboration. They
cannot be used as ordinary logical hypotheses or returned as runtime data.

Most surface tactics have type `Tactic(Unit)`. Success means that the
computation performed its specified operation. A successful computation may
leave goals. Completion is a separate condition on the entire construction.

`Interrupted` covers cancellation, resource exhaustion and unavailable host
execution. It is distinct from a recoverable proof-search failure.

### 5.2. Core operations

The metalevel value language supplies immutable values, functions,
application, sums, products and finite collections. The following operations
give tactic computations their effects:

```text
pure(a)                         : Tactic(A)
bind(t, func(a A) Tactic(B))     : Tactic(B)
fail(diagnostic)                : Tactic(A)
orElse(left, right)             : Tactic(A)
focus(goal, computation)        : Tactic(A)
readGoals()                    : Tactic(List(Goal))
readContext(goal)              : Tactic(Context)
freshBinder(hint)              : Tactic(Binder)
refine(goal, expression)        : Tactic(Unit)
```

`refine` is the fundamental state-changing proof operation. The other
proof-building tactics can be expressed using queries, elaboration and
refinement. The implementation may expose additional efficient operations,
but each must preserve the same state invariants.

An implementation may represent computations as an intermediate language,
closures or an interpreter. These representations must agree on the
operational behavior specified here.

### 5.3. Sequencing

A block sequences computations. In the successful case:

```text
run(t1, S) = Success(a, S1)
run(k(a), S1) = Success(b, S2)
---------------------------------
run(bind(t1, k), S) = Success(b, S2)
```

A failure or interruption stops that sequence. Commands after a failed
command are retained for editor recovery, but are not reported as executed
against a successful predecessor state.

### 5.4. Transactions and alternatives

Every tactic invocation executes in a transaction. Failure rolls back its
goal assignments, constraints, contexts, focus changes and local names.
An outer transaction also rolls back successful inner operations when the
outer computation fails.

```text
run(left, S) = Failure(d)
run(right, S) = outcome
---------------------------------
run(orElse(left, right), S) = outcome
```

On success of `left`, `right` is not executed. On interruption of `left`,
the interruption propagates: resource exhaustion and cancellation are not
interpreted as reasons to try another branch.

Fresh identities consumed by an abandoned attempt need not be reused, but
abandoned bindings must not remain visible. Search budgets and elapsed
time are not restored by rollback. Otherwise backtracking could evade
execution limits.

Failed-attempt diagnostics may remain in an expandable trace; they do not
appear as active source errors when an alternative succeeds.

### 5.5. Refinement rule

To refine an unsolved goal `m : [Gamma] A` with syntax `e`:

1. Resolve and elaborate `e` in `Gamma`, using its hygienic source scopes.
2. Check the resulting partial term `t` against `A`, producing any fresh
   contextual metavariables and constraints.
3. Validate the assignment `m := [Gamma] t`, including scope and occurs checks.
4. Replace `m` in the focused queue with its new user-visible subgoals in
   source order. Preserve unrelated goals.

These steps commit together. Refinement may use existing open goals only
through valid contextual substitutions; dependencies must remain acyclic.

The operation must not accept a host assertion that a term has a type.
Types supplied by a caller are checked annotations.

### 5.6. Focus

`focus(g, t)` gives `t` ownership of `g` and the new goals descended from
its refinements. It hides unrelated goals from ordinary goal-changing
operations. A saved `Goal` handle is an opaque identity and is validated
against the current session and focus frame before use.

If the goal was already solved through another constraint, an explicit
`focus(g, ...)` fails with a stale-goal diagnostic. Internal iteration over
a previously captured goal list skips entries solved by earlier iterations.

Version one does not use list indices as persistent goal identities.

### 5.7. Completion

A construction is complete only when:

- Its root assignment exists.
- All reachable goal and inference metavariables are resolved.
- All constraints reachable from the construction are discharged.
- Substitution produces a closed term relative to its declared local context.
- The kernel accepts that term at the expected type.

The engine must also report every explicitly introduced unsolved goal owned
by the block, including one no longer needed by a later simplification.
Abandoning a subgoal does not silently discharge an obligation.

Open holes give an incomplete result. A failed tactic, ill-typed assignment
or failed kernel recheck gives an error result. Neither produces a checked
proof declaration.

## 6. Initial tactic vocabulary

The signatures in this section describe syntax categories and metalevel
values. They are not ordinary ccgo function signatures.

### 6.1. `intro(names...)`

`intro` requires the main goal to reduce to a function type with one
parameter list:

```text
func(x1 A1, ..., xn An) B
```

It takes exactly `n` binder arguments, extends the context in order and
creates one body goal. Later parameter types are substituted with the new
identities introduced for preceding parameters. It refines the original
goal with a function abstraction whose body is that fresh goal.

```go
const identity func(T Type, value T) T = by {
    intro(T, value)
    exact(value)
}
```

The generated abstraction has one list containing two parameters. Calling
`intro(T)` in this example is an arity error; it must not silently construct
`func(T Type) func(value T) T`.

A goal explicitly containing a function returning a function can be
introduced in successive steps:

```go
const keep func(P Prop) func(P) P = by {
    intro(P)
    intro(p)
    exact(p)
}
```

An underscore binder discards its source name without introducing a hole.
The internal binder still exists when required by dependent typing.

### 6.2. `exact(expression)`

`exact` elaborates its argument against the main goal's expected type and
assigns the goal. It succeeds only when this operation leaves no newly
created unresolved obligations. In particular, `exact(?)` fails with a
diagnostic suggesting `refine(?)` for an intentionally unfinished step.

The expression may refer to existing hypotheses and already tracked open
dependencies. Assigning the current goal does not discharge those other
dependencies. The entire proof remains incomplete until they are resolved.

Extra syntax arguments, a type mismatch or absence of a main goal cause
failure and rollback.

### 6.3. `refine(expression)`

`refine` implements the fundamental refinement operation from section 5.5.
It permits fresh subgoals. Every explicit `?` in its argument creates a
distinct contextual goal with its own source range.

```go
theorem Identity(P Prop) func(P) P by {
    refine(func(p P) P {
        return ?
    })
    exact(p)
}
```

The subgoal has expected type `P` and context containing `P` and the binder
`p` from the partial abstraction. A binder written in caller-owned syntax
remains visible when the caller continues in that subgoal. Hygiene rules
prevent a binder generated privately by an imported tactic from capturing
unrelated caller syntax.

The example is complete after `exact(p)`: the generated term contains no
hole. The `?` is a request for a subgoal during construction, not an axiom.
Without the final command, the result is incomplete.

### 6.4. `apply(expression)`

`apply(f)` first elaborates `f` without performing a partial source-level
application. If its type is `func(x1 A1, ..., xn An) B`, it creates a full
argument list of contextual metavariables and constrains the substituted
result `B` to the main goal type.

Arguments determined by conversion and inference are solved immediately.
Remaining arguments become goals in parameter order, including an explicit
type argument when `apply` has not determined it. The original goal is
assigned the fully applied term `f(a1, ..., an)`.

This deliberate introduction of argument goals differs from an ordinary
term call whose omitted type argument cannot be inferred; that term call
still reports an inference diagnostic.

For a non-function proof whose type matches the goal, `apply` behaves as
`exact`. A mismatching result fails transactionally.

For a function that explicitly returns another function, one `apply`
consumes one parameter list. Further application requires another explicit
step. No tactic changes the function's arity.

### 6.5. `have(name, proposition, proof)`

`have` checks `proposition : Prop` and checks `proof : proposition` before
extending the continuation's context with `name : proposition`.

```go
theorem Compose(P, Q, R Prop, pq func(P) Q, qr func(Q) R) func(P) R by {
    intro(p)
    have(q, Q, by {
        exact(pq(p))
    })
    exact(qr(q))
}
```

The nested `by` constructs the proof argument. It sees the context preceding
the `have`; it cannot use `q` to prove itself.

For a main goal `A`, the logical construction is equivalent to a checked
local definition, or to applying `func(q Q) A { return continuation }` to
the constructed proof of `Q`. This makes the dependency explicit in the
generated CC term.

If the nested construction contains an open hole, the editor may continue
checking the continuation using the known type of `q`. It must mark the
dependency as incomplete, retain the nested obligation and withhold a
checked final proof. The incomplete proof is not available for reduction.
The continuation becomes the main goal; unfinished nested proof obligations
remain separately visible and retain their own source locations.

A term-level binding for data continues to use ordinary ccgo syntax.
`have` specifically expresses a local proof step.

### 6.6. `show(type)`

`show(T)` checks that `T` is well formed and definitionally equal to the
main goal's expected type. It presents the goal using `T`, preserving its
logical obligation. It is useful for exposing an unfolded proposition or
an inferred instance of a dependent type.

It does not rewrite by an unproved propositional equality or replace the
expected type with an arbitrary annotation.

### 6.7. `assumption()`

`assumption` searches the visible context from the innermost binding
outward. It tries `exact` with each candidate. Each unsuccessful candidate
is rolled back before trying the next one. It fails when none fits.

It uses local hypotheses and checked local definitions. An incomplete local
definition retains its dependency obligations even when its type fits.

### 6.8. Holes as steps

A standalone `?` in a tactic block abbreviates `refine(?)`. It preserves an
explicit source position for the missing construction. A later tactic can
solve that subgoal; otherwise the block remains incomplete.

No `sorry`, `admit` or equivalent successful operation is part of this
design. An unsolved goal cannot become a theorem by suppressing a diagnostic.

### 6.9. Combinators

The initial library also supplies these combinators:

| Call | Behavior |
|------|----------|
| `first(t1, ..., tn)` | Execute the first computation that succeeds, with rollback between failures |
| `try(t)` | Execute `t`; turn recoverable failure into success without a state change |
| `allGoals(t)` | Apply `t` in turn to every goal captured at entry |
| `focus(label, t)` | Select the unique currently visible goal with that label, then execute `t` on its descendants |
| `fail(message)` | Produce a recoverable diagnostic without changing state |

Here `t` denotes a delayed tactic block, for example `by { assumption() }`.
These computations may succeed while leaving goals; reaching the end of
the outer proof still requires completion as specified in section 5.7.

`allGoals` captures goal identities once. It does not repeatedly revisit
newly created descendants. It skips captured goals solved by an earlier
iteration. Failure in any iteration rolls back the entire `allGoals` call.

Labels are display and selection aids, not proof identities. An ambiguous
or missing label causes an error. A source-level label selection resolves
to a validated opaque goal identity at invocation time.

Unbounded repetition is not an initial primitive. A later search combinator
must define progress, resource use and cancellation explicitly.

### 6.10. Equality, cases and induction

Later libraries may provide calls such as `rfl()`, `rewrite(equality)`,
`cases(value)` and `induction(value)`. They use the same call and import
mechanisms. Their logical results must use checked constructors, equality
transport and the dependent eliminators described in the language design.

`rfl()` needs a known equality family and a checked reflexivity constructor
or theorem. It does not equate source-level boolean comparison with a
proposition, and it does not prove arbitrary goals by conversion alone.

An implementation must not advertise cases or induction as operational
before the corresponding inductive types and eliminators are checked by
the kernel. Eliminating from `Prop` into data remains subject to the same
restrictions as in an ordinary term.

## 7. Defining tactics in ccgo

### 7.1. Tactic declarations

A `tactic` declaration defines an elaboration-time computation. Its block
has the same command syntax as a `by` block, but runs on the caller's
currently focused goal rather than creating a new logical root.

```go
package logic

tactic Identity() {
    intro(p)
    exact(p)
}

tactic Finish() {
    first(by {
        assumption()
    }, by {
        Identity()
    })
}
```

`Identity` is intended for a unary identity-function goal. Calling it on
another goal may fail. A declaration is well formed when its metalevel
program and argument usage are well formed; it need not solve every
possible goal on which a caller could invoke it.

The initial surface declaration returns `Tactic(Unit)` implicitly. It
compiles to the typed tactic calculus. It does not add a new proof rule or
become an ordinary CC function capable of inspecting elaborator state.

### 7.2. Metalevel argument categories

Tactic parameter types describe how arguments are interpreted:

| Category | Argument representation |
|----------|-------------------------|
| `Binder` | A caller-supplied name and scope for introducing a new binding |
| `Term` | Quoted ccgo expression syntax, elaborated in the appropriate goal context |
| `TypeExpr` | Quoted syntax that must elaborate to a type |
| `Tactics` | A delayed tactic computation on an existing proof state |
| `String`, `Bool`, `Nat` | Immutable metalevel configuration values |
| `List(A)` | A finite collection of metalevel values |

These categories are predefined in tactic declaration signatures. They do
not inhabit a CC universe and cannot be passed as logical evidence. In
particular, the category `Term` means syntax under construction, not a
claim that an expression is already well typed.

```go
tactic SolveWith(e Term) {
    exact(e)
}

tactic IntroduceAndClose(name Binder) {
    intro(name)
    exact(name)
}

tactic Otherwise(primary Tactics, fallback Tactics) {
    first(primary, fallback)
}
```

At instantiation, syntax parameters are substituted according to their
categories. A `Binder` used in term position becomes a reference to that
binder's identity; using it before introduction is an unbound-name error.
It is not converted to a string and resolved again by spelling.

A `Term` parameter retains its caller's source scopes. It is elaborated
when the corresponding tactic executes, so prior checked refinements and
inference solutions can affect its expected type. It cannot capture a
private binder introduced by the tactic definition.

The definition's parameter list has fixed arity. Variable-length signatures
for selected prelude combinators are supplied by their explicit syntax
schemas, not by implicit currying of tactic definitions.

The calculus admits pure metalevel helper functions and structural
recursion. Their complete surface notation is a later extension. The first
source profile exposes tactic declarations, typed parameters, composition
and delayed blocks; GoCCGo can supply algorithms requiring more extensive
metalevel computation.

### 7.3. Hygiene and scope

Syntax carries source ranges, lexical scope marks and resolved binder
identities where available. Instantiating a tactic definition introduces
fresh private marks for names written in its body.

For `logic.Identity()` above, the generated `p` belongs to that invocation.
It neither captures a caller's `p` nor exports a new caller-visible name
just because it has the same spelling.

A `Binder` argument intentionally carries the caller's scope. Thus a
tactic such as `IntroduceAndClose(p)` can introduce exactly the caller's
requested binder. A tactic that only introduces that binder can make it
available to subsequent caller-owned syntax in the resulting goal context.

Names written inside an explicit term argument to `refine` also retain
their caller-owned scope, as in the example in section 6.3. This allows
subsequent commands to work on the explicitly written abstraction's body.

Every introduced local still gets a fresh identity. Duplicate introductions
in the same source block are diagnosed; nested scopes follow ordinary
shadowing rules. Display-name disambiguation must not change binding.

### 7.4. Quotation and execution stages

The stages are:

1. Parse source without executing tactics.
2. Resolve tactic exports and validate syntax argument categories.
3. Instantiate the tactic program with hygienic syntax arguments.
4. Execute its metalevel operations against the focused proof state.
5. Elaborate proof expressions when requested by those operations.
6. Resolve constraints and have the kernel check the completed term.

Calling a tactic is not unrestricted textual substitution. A proof term
cannot execute arbitrary metalevel code by containing a similarly named
ordinary function call. Likewise, a host syntax object cannot serve as
evidence until it has passed elaboration and kernel checking.

## 8. Packages and imports

### 8.1. Exporting and using tactics

An uppercase initial letter exports a tactic just as it exports other
package declarations. Imported names use Go-style qualification:

```go
package demo

import "example.com/logic"

theorem Identity(P Prop) func(P) P by {
    logic.Identity()
}
```

Import aliases and dot imports follow the main language's import rules.
Tactics, functions, types and proof declarations share the package's
declaration-name collision rules. A call in command position must resolve
to a tactic export; a call inside a quoted proof expression uses ordinary
term name resolution. These are distinct elaboration stages.

Proof-local variables do not accidentally replace metalevel commands by
having names such as `exact`. Qualified calls remain available to resolve
package ambiguity.

The tactic prelude supplies the initial unqualified command names. A package
may add its own exported tactics without modifying the parser or kernel.

### 8.2. Availability and dependency order

Loading a ccgo package reads its declarations and export metadata. Its
tactics execute when invoked by a construction, not merely because the
source contains an import.

Ordinary terms and proof declarations can use only checked definitions
available under the language's dependency rules. An active theorem's own
unfinished signature is not an assumption with which to prove its body.
Unresolved import cycles cannot manufacture checked evidence.

An imported tactic resolves its private helper names in its defining
package. Syntax supplied by its caller resolves ordinary references in
the caller's scopes. The package environment must be recorded with cached
or serialized tactic programs.

### 8.3. Module format

This design preserves the initial one-line `ccgo.mod` format:

```text
module example.com/project
```

It does not add dependency declarations, version selection or a network
package manager to that file. Package delivery is a separate host concern.
An initial implementation may resolve packages from the current module,
a configured local package set or a static browser package bundle.

## 9. Host interface and GoCCGo

### 9.1. External tactic declarations

An external declaration binds a tactic export to an explicitly registered
Go implementation:

```go
package logic

import "ccgo/goccgo"

extern tactic Identity() = goccgo.Bind(
    "example.com/logic-go",
    "Identity",
)
```

`goccgo.Bind` in this declaration is a link-time intrinsic. Its arguments
must be string literals identifying a Go import path and exported binding
name. It is not an ordinary logical call or a request to fetch code at
proof-execution time.

The registered Go export must declare a compatible syntax-argument schema
and host API version. A missing or incompatible export is an elaboration
diagnostic at the external declaration or use site.

Callers use `logic.Identity()` in exactly the same way whether the export
has a ccgo body or a GoCCGo binding.

In this first design, `extern` is restricted to metalevel tactics and,
when specified, elaboration helpers. It does not declare unchecked ordinary
functions, axioms or foreign proofs in the logical kernel.

### 9.2. Go handler API

The Go-facing handler shape is:

```go
type Handler func(ctx *Context, args Arguments) error
```

`Context` is an opaque, transaction-scoped capability. `Arguments` has
already passed the registered syntax-category and arity checks. It retains
source locations for diagnostics and cannot be treated as an untyped list
of evaluated logical values.

An implementation of the identity tactic is:

```go
package logicgo

import "github.com/sttts/ccgo/tactic"

func Identity(ctx *tactic.Context, args tactic.Arguments) error {
    p := ctx.FreshBinder("p")
    if err := ctx.Intro(p); err != nil {
        return err
    }
    return ctx.Exact(tactic.Ref(p))
}
```

`FreshBinder` creates a private hygienic binder descriptor.
`tactic.Ref(p)` constructs syntax referring to its identity; it does not
assert that the reference is well typed. `Intro` and `Exact` execute the
same validated operations as the source tactics.

The host wraps the whole handler in one transaction. A returned error rolls
back the `Intro` even if it succeeded before `Exact` failed. A panic is
converted into a host-execution error when recoverable and invalidates that
transaction. A fatal host runtime failure aborts execution without accepting
the construction.
Returning `nil` while leaving a goal open does not produce a complete proof.

An ordinary returned error denotes a recoverable tactic failure; typed
engine interruptions retain their interruption class. A recovered panic
denotes `Interrupted(HostExecutionError)`, so `first` and `try` do not hide a
broken host implementation by treating it as a normal failed search branch.

### 9.3. Required capabilities

The host interface must support these capability families:

| Capability | Requirements |
|------------|--------------|
| Read goals and contexts | Immutable views with validated session-local identities |
| Inspect terms | Explicit syntax/core-expression views; no writable kernel structures |
| Build expressions | Hygienic references, applications, abstractions and explicit holes |
| Query typing and conversion | Engine-checked queries with context, constraints and resource accounting |
| Refine a goal | The transactional refinement rule from section 5.5 |
| Compose and focus | The same sequencing, rollback and focus restrictions as source tactics |
| Report diagnostics | Source-anchored messages and optional trace entries |
| Observe cancellation | A host execution context and charged operation budget |

No public capability may mark a declaration checked, install an axiom,
change conversion rules, mutate the checked environment or bypass the
completion recheck. A handler obtains evidence by constructing terms.

Retaining a `Context`, goal handle or mutable transaction object after the
handler returns is invalid. Later use must be rejected by session and
transaction validation. Host-side caches may retain immutable, versioned
data only.

### 9.4. Refinement and checking

A Go implementation may construct a whole proof expression and submit it
in one refinement, or perform several interactive refinements through
`Context`. Both routes are subject to the same checks and final kernel
validation.

For example, a decision procedure can compute a candidate externally and
return a certificate expressed using checked ccgo definitions. A boolean
host result stating that a claim is true is not a certificate.

Logical soundness relies on the kernel checking the actual completed
expression. Process integrity is a separate assumption: Go code linked
into the same process, especially code using `unsafe`, shares that process's
trust domain. This API boundary does not make arbitrary hostile Go code
safe to execute in the kernel's address space.

### 9.5. Registration and linking

The host build records an explicit set of GoCCGo exports. Registration
includes:

- Go import path and exported binding name.
- Syntax-argument schema, including binder and delayed-block categories.
- GoCCGo API version.
- Supported execution targets and a deterministic implementation identity.

The build validates every external declaration against this inventory.
Duplicate registrations are errors. The registry is frozen before proof
execution; a source-level tactic cannot install a new Go handler.

The precise host build-configuration format is independent of `ccgo.mod`.
Its role is to select and link Go packages, not to add logical assumptions.
Ordinary Go dependency pinning belongs to the host's Go module build.

### 9.6. Native and browser execution

Native and browser hosts expose the same tactic semantics and registry
schema. The initial deployment strategy statically links selected Go
implementations into the native executable or Go WASM artifact.

For the static Web IDE:

1. The repository selects the GoCCGo implementations available on the site.
2. GitHub Actions builds them together with the checker and tactic engine.
3. The generated WASM and package inventory are published with the site.
4. An imported external tactic resolves against that published inventory.

Opening the site requires no extension installation or local service.
Adding a new Go implementation to the site requires a new host build;
editing an import in the browser does not compile arbitrary Go source.
Pure ccgo tactic definitions can run through the metalevel interpreter
when their packages are available to the host.

An unavailable external tactic produces a specific diagnostic, preserving
the current goal. The engine must not silently replace it with an axiom or
an unrequested remote service.

Go's dynamic `plugin` mechanism is not the portability basis for this
design. Its documented supported platforms are Linux, FreeBSD and macOS;
see the [Go plugin documentation](https://pkg.go.dev/plugin). A future
isolated worker or process protocol can implement the same refinement
interface without changing source imports or proof validity.

## 10. Resource use, determinism and errors

### 10.1. Execution limits

The metalevel evaluator, elaborator, unifier and conversion checker each
charge work to the construction's execution budget. Nested calls and failed
alternatives share that budget. A tactic cannot reset it by creating a new
goal, opening a transaction or calling a Go handler.

The host additionally limits recursion depth, generated syntax size,
metavariable count, trace size and elapsed execution time. The exact numeric
limits are host configuration, not logical rules. Exhaustion produces a
resource diagnostic and leaves the declaration unaccepted.

In-process Go code can run between API calls; an operation counter cannot
measure or preempt all arbitrary Go computation. Handlers must cooperate
with cancellation and check execution limits during substantial work.
Hard interruption of a non-cooperating handler requires an isolation
boundary, such as terminating its worker or process.

The browser keeps this work in a Web Worker. Terminating a worker must
preserve the source draft and report an interrupted construction. A native
host requiring hard cancellation of arbitrary Go handlers needs a separate
worker process. A goroutine alone is not a hard execution boundary.

### 10.2. Determinism

For identical source, checked dependencies, host registry and execution
limits, the default tactic environment is deterministic. Generated binder
identities may differ internally, but printed results, selected proof-search
branches and checked terms must agree up to renaming and kernel conversion.

Default GoCCGo handlers are expected to depend on their arguments and
provided proof context. Ambient clocks, random values, network state and
filesystem contents are not implicit proof-search inputs. A host can define
an explicit capability profile for additional inputs, but must record those
inputs for reproducibility and cache invalidation.

This requirement governs host implementations; the Go API is not an
operating-system sandbox. Regardless of how a candidate was computed, its
completed proof term still passes the kernel check.

### 10.3. Error classes

Errors distinguish at least:

| Class | Examples | Behavior |
|-------|----------|----------|
| Syntax or resolution | Unknown tactic, wrong category, missing import | Source diagnostic before that call executes |
| Recoverable tactic failure | `assumption()` finds no candidate, `apply(f)` does not fit | Rollback; an enclosing alternative may recover |
| Incomplete construction | An explicitly open subgoal or unresolved inference obligation | Preserve goals; withhold a checked declaration |
| Resource or cancellation | Work limit, user edit, worker termination | Interrupt; do not try another search alternative |
| Host execution | Missing export, ABI mismatch, recoverable Go panic | Preserve source and report the host failure |
| Kernel rejection | Ill-typed, out-of-scope or otherwise invalid completed candidate | Reject the declaration |

A failed kernel check cannot be caught as a successful tactic or downgraded
to a warning. An error in one top-level declaration does not prevent
checking independent later declarations. Dependents of an incomplete or
invalid declaration retain the existing incomplete/blocked distinction.

## 11. IDE and language server behavior

### 11.1. States at source positions

Every executed tactic command has a source range, an input-state checkpoint
and, on success, an output-state checkpoint. The inspector shows:

- The focused goal and its expected type.
- The goal's local context, including data, propositions and proofs.
- Other open goals in their current order.
- Whether the state is checked, incomplete, blocked, failed or interrupted.
- Optional details of the generated term and the execution trace.

Inside a command's range, the default proof-state view is its input state.
In the following gap, the view is its output state. A failed command shows
its input state with its failure diagnostic; the transaction's abandoned
state is available only as optional trace information.

Term arguments still support ordinary expected-type inspection, hover and
definition navigation. The editor should distinguish the goal being acted
on from the type of a selected subexpression.

An explicit `?` is associated with the goal it introduced. Solved holes can
show their assigned terms; they do not count as open goals. Unsolved holes
show the expected type and captured context at that exact position.

### 11.2. Completion and navigation

Completion in command position includes the tactic prelude and available
package exports. Completion inside a term argument uses that argument's
goal context and expected type. Completion for a binder argument indicates
that the name introduces a binding rather than referring to an existing one.

Go to definition on an imported tactic leads to its `tactic` or `extern
tactic` declaration. An external declaration can additionally expose the
registered Go source location when available, but browser proof execution
does not depend on the user having Go tooling installed.

Failures inside imported definitions point to the caller's invocation and
include a definition-site note and tactic call stack. An argument type
error should underline the corresponding argument rather than only the
whole proof declaration.

### 11.3. Revisions and cancellation

All state, diagnostics, handles and trace entries belong to a document
revision and a construction session. An edit invalidates later checkpoints
and cancels obsolete work. A result from an older revision must not replace
the current editor's diagnostics, goals or context.

Checkpoints before an edit may be reused only when their source, lexical
environment, checked dependencies and tactic implementation identities are
unchanged. Reusing a human-readable goal label does not make a stale goal
handle valid.

The existing `ccgo/inspect` behavior remains available for ordinary terms.
A proof-state extension may add an optional proof summary there and expose
a dedicated `ccgo/proofState` request for input/output checkpoints, goal
identities and trace selection. The request must carry the document
identity, position and revision, and reject stale revisions.

### 11.4. Cache identity

A cached elaboration or tactic result records at least:

- Source and imported export fingerprints.
- Relevant checked environment and universe policy.
- Tactic program or Go implementation identity.
- Kernel, tactic calculus and GoCCGo API versions.
- Host capabilities and any explicit external inputs.

An API version alone does not identify the implementation of a tactic.
Changing a Go solver while keeping its signature invalidates its old
execution results. Loading a serialized completed proof still requires
kernel validation in the current checked environment; an untrusted cached
`checked` flag is not evidence.

## 12. Worked construction

Consider:

```go
theorem Compose(P, Q, R Prop, pq func(P) Q, qr func(Q) R) func(P) R by {
    intro(p)
    have(q, Q, pq(p))
    exact(qr(q))
}
```

Initially:

```text
Gamma = P : Prop, Q : Prop, R : Prop,
        pq : func(P) Q, qr : func(Q) R

m0 : [Gamma] func(P) R
goals = [m0]
```

After `intro(p)`:

```text
m0 := [Gamma] func(p P) R { return m1 }
m1 : [Gamma, p : P] R
goals = [m1]
```

After `have(q, Q, pq(p))`, a checked local-definition construction gives:

```text
m1 := [Gamma, p : P] (func(q Q) R { return m2 })(pq(p))
m2 : [Gamma, p : P, q : Q] R
goals = [m2]
```

After `exact(qr(q))`:

```text
m2 := [Gamma, p : P, q : Q] qr(q)
goals = []
```

The metavariable notation above omits explicit contextual substitutions for
readability. The engine retains them internally. Substituting the
assignments produces a term equivalent to:

```go
func(p P) R {
    return (func(q Q) R {
        return qr(q)
    })(pq(p))
}
```

The kernel checks this term in `Gamma` at `func(P) R`. It does not need the
original tactic names, their execution trace or a claim from GoCCGo that
the construction succeeded.

## 13. Conformance requirements

These requirements are exercised by the parser, checker, registry, LSP and
browser conformance tests. Native and WASM runs use the same Lean Go cases.

### Syntax and declarations

- Accept all three proof keywords with ordinary bodies and direct `by` bodies.
- Accept `by` in a typed term position and diagnose a missing expected type.
- Keep arbitrary imported tactic calls parseable without parser registration.
- Parse nested term and delayed-tactic blocks using their resolved categories.
- Reject proof declarations whose result is not in `Prop`.
- Preserve function parameter-list arity, including dependent multi-parameter `intro`.

### Logical invariants

- Recheck the generated term after every construction reported complete.
- Reject an out-of-scope assignment, occurs cycle and universe mismatch.
- Preserve restrictions on elimination from `Prop` into data.
- Keep unsolved inference variables and explicit holes visible as obligations.
- Reject self-justifying and mutually unfinished proof declarations.
- Require actual certificates from Go-backed decision procedures.

### Tactic execution

- Check the examples in this specification after their prerequisites exist.
- Roll back assignments and introduced binders after a failed compound tactic.
- Do not restore execution fuel when an alternative fails.
- Preserve unrelated goals across focus and reject stale or foreign handles.
- Distinguish `exact` from `refine` when new goals remain.
- Retain incomplete nested `have` obligations while checking its continuation.
- Preserve hygiene when a caller and an imported tactic both use `p`.
- Verify intentional caller binding through a `Binder` parameter.
- Skip goals solved by an earlier `allGoals` iteration without reusing indices.

### GoCCGo and deployment

- Reject missing exports, conflicting registrations and incompatible schemas.
- Run ccgo and Go implementations of the same tactic against the same cases.
- Treat a returned host error and a recoverable panic as transaction failures.
- Reject capability use after its transaction or construction session ends.
- Execute the same packaged examples natively and through the WASM host.
- Build GoCCGo implementations into the site's published WASM inventory.
- Display an unavailable-host-tactic diagnostic without losing the draft.

### IDE behavior

- Underline the failing argument or invocation with its exact source range.
- Show input and output goal states at the specified cursor positions.
- Keep solved and unresolved hole locations distinct.
- Prevent stale execution results from overwriting a newer document revision.
- Preserve editable source when a host worker is interrupted or fails.

## 14. Implementation sequence and deferred design

Implementation can proceed in independently reviewable steps:

1. Parse proof declarations, tactic expressions, declarations and lossless calls;
   diagnose unsupported execution explicitly.
2. Add contextual goal assignments, checked refinement and final kernel recheck.
3. Implement `intro`, `exact`, `refine` and source-mapped goal inspection.
4. Add `apply`, nested `have`, unification and transactional combinators.
5. Add hygienic tactic definitions, typed syntax parameters and package exports.
6. Add the GoCCGo registry, native handlers and statically linked WASM exports.
7. Add equality, cases and induction tactics as their checked logical
   prerequisites become available.

Each step must preserve ordinary term checking and error recovery. A parser
accepting a future construct must not cause the checker to accept it as a
completed proof before its semantics exist.

These matters remain separate extensions:

- Full surface syntax for general metalevel helper functions and reflection.
- User-defined grammar, notation and syntax quotation beyond typed call arguments.
- Proof search libraries, simplification databases and automation strategies.
- A dependency/version manager beyond the initial `ccgo.mod` format.
- Separately distributed or isolated host-extension protocols.
- Opacity controls for checked proof declarations.
- General foreign runtime functions and their purity/termination contract.

None of those extensions may weaken contextual typing, kernel validation,
rollback behavior or the distinction between an incomplete and a checked proof.

## References

- [ccgo language design](LANGUAGE.md), especially universes, propositions,
  proof irrelevance, packages and development tools.
- [Lean: Tactic proofs](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/),
  for the model of tactics constructing independently checkable proof terms.
- [Lean: The tactic language](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/The-Tactic-Language/),
  for comparison of goal-directed composition and local proof steps.
- [Go: package plugin](https://pkg.go.dev/plugin), for the documented limits
  of Go's dynamic plugin mechanism.
