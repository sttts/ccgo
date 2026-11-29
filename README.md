[**Open the web IDE →**](https://sttts.github.io/ccgo/)

# ccgo

**A learning tool for the Calculus of Constructions in Go-like syntax: types,
dependent functions and proofs, using the same language constructs.**

**Don't bet your next Millennium Prize Problem proof on it. 😉**

ccgo is an independent language with immutable values and pure, terminating
computations. Its syntax borrows from Go; its type system comes from dependent
type theory. The implementation is written in Go. Local assignments and loops
are pure surface syntax: the elaborator creates immutable variable versions,
shared branch states and structurally terminating recursive helpers. The
separate functional core independently checks the elaborated result.

The IDE runs directly in your browser, without installation. Edit source on
the left; inspect types, contexts and open goals on the right. Completion,
hover and error underlines use the Go checker running as WebAssembly in a
worker.

New sessions open a [complete tutorial](web/tutorial.ccgo) in the editor,
from values and dependent functions to propositional logic, equality and
proofs of boolean laws, with an ASCII lambda cube and worked universe
examples. Seven goals are exercises, with hints and solutions
in the same file. Existing browser drafts are restored when you return.

An inactive [riemann.ccgo](web/riemann/riemann.ccgo) tab opens immediately
to the right of the tutorial. It states the
[Riemann hypothesis](https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf)
and leaves exactly the body of `RiemannProof` as an open goal. Supporting
files define logic, complete ordered fields, complex arithmetic, limits,
derivatives and the analytic characterization of zeta; these files start
closed and can be reached with F12 or through **Examples → riemann**.
The theorem explicitly takes a mathematical model and its laws as parameters.
Constructing the real and analytic model is separate work; the example does
not supply an axiom or a proof of the conjecture. Closing its tab is remembered.

Use **New file** to create a named `.ccgo` file, then switch between your
files, the tutorial and examples in the Explorer. Files are saved in
this browser; **Download** exports the current file. New files join an open
project, or start a local `playground` module when no project is open.
The **Examples** group contains the tutorial, the cross-package proof example
under **imports**, and the Riemann project. The former short demos are covered
by the tutorial. Untouched browser copies are removed; edited copies remain
under **Files**. File actions are compact icons in the Explorer
header; hovering shows their names. Checking runs automatically as you type.

Green backgrounds mark fully checked terms. When all code on a line is checked,
its background spans the editor width, including valid `package` clauses.
Comments and empty lines are green too. Checked parameter declarations include
their names and the spaces between them. An unfinished function's name and body
braces remain unshaded, as does the indentation before an open `return ?`.
Open goals, errors and uses of unfinished definitions stay outside the green
regions; independent completed parts below them can still be green.
Status markers appear only in the overview on the right. Orange marks open goals;
red marks errors. Click a marker to open its source or unfinished import proof.

The Explorer shows source folders on the left. Files open in separate tabs,
including files reached through imports, proof goals and F12. Each file
retains its edits, undo history and cursor while switching tabs. Closing a
tab keeps the file in the Explorer; open tabs and source text are restored
after reloading. **Open file** also accepts several files at once.
When tabs do not fit, a visible scrollbar and subtle edge shadows show where
more tabs are available. Scrolling keeps the current file active.

Use the browser's Back and Forward buttons, the editor's arrow buttons or
Alt+Left/Right to return to earlier files and cursor positions. This also
works for definition jumps within one file. Monaco remains the unmodified
npm package; ccgo's Explorer, tabs and navigation use its public APIs.

Files and positions can be opened directly, for example
`#file=tutorial.ccgo&line=20&column=1` or
`#file=riemann/riemann.ccgo&line=40&column=12` after the IDE URL.
Lines and columns start at one. A direct link focuses the editor at its target
so typing works without another click. Switching tabs and moving the cursor
update the address; cursor movement replaces the current history entry so Back
returns to earlier jumps. Built-in example links work in a fresh browser.
Links to personal files and projects require those files in that browser's
workspace; their contents are not embedded in the URL.

The orange question-mark arrows above the editor jump to the previous or next
open goal. Unfinished imports lead directly to their open proof. Each arrow
is grayed out when no goal lies in its direction from the cursor. Without
open goals, both are disabled; navigation stops at the first and last goal.

The context pane groups visible bindings under **Local**, **Axioms**,
**Current File**, **Package** and one collapsible row per import. Local stays
open; the other sections remember their expanded state per editor file,
including after reload. Imported files and binding definitions open with a
click. Axioms is currently empty: the language has no axiom declarations;
function parameters and local proof assumptions appear under Local.

## Evaluate values

Press **Shift+Enter** in a term or declaration to show its value and type below
the code. Select a complete expression to evaluate that expression in its local
context. The green gutter arrow shown on hover and the editor's **▶** button
perform the same action. Results use the Go reduction kernel running as WASM.
They are separate from the source and are omitted from downloads. Tabs retain
their results; editing clears results, including outputs that may depend on
another edited file. Terms with open goals or unchecked dependencies cannot run.
The Play button is enabled only for an evaluable term or complete selection.
Use the small **⤢** button beside a result to open its value and type in a larger,
indented view with syntax highlighting. Escape closes this read-only view.

The native interpreter uses the same evaluator:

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

The REPL accepts multiline functions, dependent types and inductive data. A
failed submission leaves the previous environment intact. Use **:context** for
bindings, **:reset** to discard submissions, and **:help** for commands.
`go run ./cmd/iccgo path/to/file.ccgo` preloads a checked file and resolves local
imports through its nearest `ccgo.mod`. Reset then returns to that preloaded
environment. Long or deeply nested values may be abbreviated with `…`.

## Types are expressions

A function can take a type and then take a value of that type. A type
constructor can compute a new type from its arguments.

```go
package basics

func Identity(T Type, value T) T {
    return value
}

var answer int = Identity(int, 42)
var greeting string = Identity("hello")

type Endomorphism(T Type) func(T) T

var increment Endomorphism(int) = func(n int) int {
    return n + 1
}

var next int = increment(answer)
```

`T Type` is an ordinary parameter whose value is a type. Later parameters and
the result can refer to it. In `Identity("hello")`, the checker infers the
leading type argument as `string`.

`Endomorphism(int)` reduces to `func(int) int`. This computation participates
in type checking: types are compared up to definitional equality, including
function application and reduction.

`int`, `string` and `bool` have type `Type(0)`, abbreviated `Type`. Universes
form a hierarchy: `Type(0)` has type `Type(1)`, and so on.

Parameter lists keep their arity, as in Go. Multiple arguments are passed in
one call; a function returning another function is written explicitly.

## Multiple results, as in Go

Result types can refer to the function's parameters, too:

```go
package results

func Swap(A, B Type, a A, b B) (B, A) {
    return b, a
}

var text, number = Swap(42, "hello")
```

The checker infers `A = int` and `B = string`. The results are `text string`
and `number int`. Multiple results can also be forwarded with
`return Swap(...)`, or passed together to another function.

## Types can depend on values

Here the boolean argument determines the type of the next argument and of
the result:

```go
package dependent

func Select(b bool, A Type, B Type) Type {
    switch b {
    case true: return A
    case false: return B
    }
}

func Keep(b bool, value Select(b, int, string)) Select(b, int, string) {
    switch b {
    case true: return value
    case false: return value
    }
}

var number int = Keep(true, 42)
var text string = Keep(false, "hello")
```

In the `true` branch, `value` has type `int`; in the `false` branch, it has
type `string`. The checker refines the context as it checks each branch.

## Leave a goal with `?`

Replace an unfinished term with `?` and let its expected type guide the next
step:

```go
package goals

func Identity(T Type, value T) T {
    return ?
}

var answer int = 42
```

Select `?` in the IDE. The expected type is `T`, and the context contains
`T Type` and `value T`. Replace the hole with `value`, or use completion.
Each hole is a separate goal. A finished program or proof has no open goals.

Checking proceeds from top to bottom. An unfinished body or a local error
does not prevent independent later declarations, such as `answer`, from
being checked. `_` is an ignored binder or pattern wildcard; `?` is the open
term.

## Programs can be proofs

A type describes what a value must provide. Read a type as a proposition,
and constructing a value becomes proving that proposition. For example,
`func(P) Q` turns evidence for `P` into evidence for `Q`: logical implication.

ccgo groups propositions in the universe `Prop`. A parameter `P Prop` names
a proposition; `proof P` supplies evidence for it. Proofs use the same
function declarations, arguments and return values as other programs.

### Implication and composition

Modus ponens applies an implication to its premise. Composing implications
proves that `P → Q` and `Q → R` imply `P → R`.

```go
package implication

type Implies(P Prop, Q Prop) func(P) Q

func ModusPonens(P Prop, Q Prop, implication Implies(P, Q), proof P) Q {
    return implication(proof)
}

func Compose(P Prop, Q Prop, R Prop, pq Implies(P, Q), qr Implies(Q, R)) Implies(P, R) {
    return func(proof P) R {
        return qr(pq(proof))
    }
}
```

These functions work for arbitrary propositions. Their types state the
claims, and their bodies construct the evidence.

### Conjunction commutes

We can encode `P ∧ Q` using functions alone. A proof of `And(P, Q)` can
produce any proposition `R` when given a function that combines evidence
for `P` and `Q` into evidence for `R`. This is a Church encoding.

```go
package conjunction

type And(P Prop, Q Prop) func(R Prop, combine func(P, Q) R) R

func Both(P Prop, Q Prop, p P, q Q) And(P, Q) {
    return func(R Prop, combine func(P, Q) R) R {
        return combine(p, q)
    }
}

func AndComm(P Prop, Q Prop, both And(P, Q)) And(Q, P) {
    return both(And(Q, P), func(p P, q Q) And(Q, P) {
        return Both(Q, P, q, p)
    })
}
```

`Both` constructs a conjunction. `AndComm` consumes the given evidence and
rebuilds it in the opposite order. Quantification over propositions stays
in `Prop`, which makes this encoding possible.

### Equality by substitution

Leibniz equality says that evidence for any property of `x` can be
transported to evidence for the same property of `y`. Reflexivity needs
only to return the evidence unchanged:

```go
package equality

type Equal(T Type, x T, y T) func(P func(T) Prop, proof P(x)) P(y)

func Refl(T Type, x T) Equal(T, x, x) {
    return func(P func(T) Prop, proof P(x)) P(x) {
        return proof
    }
}
```

Here `P(x)` and `P(y)` are propositions computed from particular values.
This is the same dependency mechanism used by `Select` above.

Each ccgo example is self-contained and can be pasted into the IDE. The
hole example intentionally remains incomplete; the others fully typecheck.

## Packages and implementation status

Source files accept Go-style `package` clauses and import syntax. A
`ccgo.mod` identifies the module with a single line and no dependency list:

```text
module example.com/project
```

Use **Open project** in the IDE to select a local folder with `ccgo.mod`
and `.ccgo` files. The Explorer shows the project's source folders.
Imports resolve packages within that module, with Go-style exported names
and aliases. No remote dependencies are fetched.

An orange marker in the right-hand overview at an import means that the loaded
dependency contains actual open `?` goals, including in transitive imports.
Click the right-hand marker or **Open ? goal** in Problems to jump directly
to the unfinished proof. F12 on the import path opens its source file.
The message identifies the first goal's file and line. Replace the hole to
complete the proof; the checker updates automatically as you type.
Closing all dependency goals clears the marker. Missing packages or
invalid proofs produce red errors. Try the
**Examples → imports → main.ccgo** in the Explorer to follow this workflow.
Project edits are stored in this browser; **Download** saves the current file.
If a project or local dependency is missing, **Open project folder** in
Problems loads the module folder. External dependencies are not downloaded.

The parser, checker, interpreter, REPL, language server and Web IDE are
implemented. The checker supports dependent functions, concrete and symbolic universes,
leading type and universe argument inference, immutable dependent records,
fixed arrays, sums, recursive and indexed inductive types, generated `.Rec`
eliminators, exhaustive dependent patterns and structural recursion. Chapter 18
adds expression `if`/`switch`, assignments, dependent variable versions and
terminating loops. `n rec Nat` selects a decreasing parameter without changing
its type or call arity. Tail calls use an explicit interpreter stack.
Propositional inductives enforce the restrictions on eliminating proofs
into ordinary data. Chapter 17 of the default tutorial contains executable
examples, including natural-number induction and indexed vectors.

External dependency downloads remain to come.
Array indexing currently requires a statically known index within bounds;
array spreads, mutual recursion and general well-founded recursion are not
implemented. Unsupported constructs produce diagnostics.

See [LANGUAGE.md](LANGUAGE.md) for the full language design and current
checker scope.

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

## License

[Apache 2.0](LICENSE).
