# ccgo implementation and tools

[Language definition](LANGUAGE.md) · [IDE guide](IDE.md) · [Build and test](README.md#build-and-test)

This document describes the Go implementation and its tool interfaces.
The language's syntax and semantics are defined in [LANGUAGE.md](LANGUAGE.md).

## Go packages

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

## Typechecking and verification

`typecheck.Check(filename, source)` elaborates source into the functional core.
See the [language definition](LANGUAGE.md) for supported constructs and
[current limits](LANGUAGE.md#32-current-language-limits).

`typecheck.NewModule(files)` accepts module-relative filenames, including
`ccgo.mod`. `Module.Check(filename, source)` checks a source overlay and
its local dependency graph. `Module.Update` replaces a dependency for
the next check. Each check rebuilds the graph from the current snapshot.

The result contains diagnostics, hole goals, expression information and
visible bindings. States distinguish checked, incomplete, blocked and
invalid source. `Result.At` and `Result.ContextAt` locate the type and
context at a source byte offset. Conversion has a per-item resource
budget; exceeding it does not stop independent later items.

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

The parser recovers later declarations when it can identify their boundaries
after a syntax error. Checking proceeds past local errors, retaining independent
results. Diagnostics include source ranges and messages. Open goals carry their
expected type, local context and source range. Unresolved dependencies are
reported separately from independent errors to reduce cascading diagnostics.

## Evaluation and the REPL

The parser represents `term`, `eval`, and `extract` as output-command nodes.
Checking records their source spans and lexical scopes without adding a logical
binding or runtime effect. `interpreter.Outputs` processes them in source order
using the same checked values as manual evaluation. `term` uses `core.TermValue`,
which runs the verified value machine and preserves function bodies during
formatting; `eval` uses the ordinary normalizing display. Both cross the
independent verifier boundary before execution.

`extract` calls `core.Extract` on the same verified terms and lexical context.
It traverses the typed core without running the value machine. It computes
erasure from the sorts of parameter, field, result and payload types,
preserves computational constructor tags, and collects the reachable runtime
definitions. It emits a bounded intermediate display and rejects unsupported
or open runtime terms rather than running or guessing their values.

Inspection results include revision-specific `outputs`, cached per checked
document. The frontend renders these with the existing public Monaco view-zone
and overlay APIs and replaces them after source or dependency changes.

Evaluation uses the reduction kernel that checks definitional equality. The
checker retains elaborated expression values and lexical contexts. The
interpreter normalizes a complete expression or declaration, returning each
binding's name, value and type. It rejects holes, unchecked dependencies and
errors in the selected region; independent checked terms elsewhere still run.
Selecting a subexpression uses its existing lexical context, including local
parameters. Reduction is bounded; deep displays can contain `…`.

`go run ./cmd/iccgo` starts a Scheme-style REPL with Go-like source syntax.
Declarations and expressions share a session; multiline input continues until
its syntax is complete. Invalid or unfinished submissions are not committed to
the environment. `:context`, `:reset`, `:help` and `:quit` inspect and control the
session. An optional file argument preloads a checked source file, reading its
local module snapshot from the nearest `ccgo.mod`; reset preserves this base.

For inline evaluation, keyboard shortcuts and expanded results, see
[Evaluate values](IDE.md#evaluate-values).

## Language service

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

The language service also accepts `ccgo/setWorkspace` with
`{files: {"ccgo.mod": "module ...", "main.ccgo": "..."}, rootUri:
"file:///workspace/"}`. Open-document edits update the snapshot and
republish diagnostics for other open documents at their existing versions.
Diagnostics include LSP `relatedInformation` for dependency origins.
`ccgo/inspect` also returns `contextGroups` with stable IDs, visible
bindings and import source locations. The flat `context` remains the
lexical context used by completion and hover.

The server translates source byte offsets into LSP UTF-16 positions, including
Unicode source with CRLF line endings. Inspection results contain
revision-specific `checkedRanges` in UTF-16 coordinates and zero-based
`checkedLines` for verified source regions.

The web frontend uses the published, unmodified `monaco-editor` package and
public Monaco and browser APIs. Results appear in view zones and overlay
widgets. Expanded evaluation results use a read-only Monaco editor; formatted
values and types preserve literal contents and dependent type applications.

## Lean browser service

`.lean` models use the same published Monaco package as ccgo. `lean-language.js`
registers their tokenizer and Unicode completions. `LeanClient` translates
Lean diagnostics, hover, completions and goal information into the existing
revision protocol and inspector. Lean positions count Unicode code points;
the adapter converts them to UTF-16. Results for replaced clients or document
versions cannot update the current inspector. Syntax failures suppress goal
queries because the WASM editor API may retain an earlier incomplete info tree.

`lean.worker.js` hosts the pinned distribution from
[cauli/lean4-wasm-in-browser](https://github.com/cauli/lean4-wasm-in-browser).
One resident instance handles interactive checks and position queries. A
separate, short-lived instance runs Lean's normal CLI to generate real `.olean`
artifacts for local dependencies. Dependency order is computed from workspace
imports; unrelated files are not built. Compiled artifacts are cached by source
and dependencies. A changed dependency or project creates a fresh resident
instance, preventing an old import-set environment from accepting stale code.

`lean-check.lean` is an ordinary Lean module compiled with the matching i386
compiler in CI. It elaborates user text with Lean's frontend and keeps its native
information trees for goals, hover and completion. Checked regions come from
closed expressions and types in those trees, excluding metavariables, `sorry`
and dependencies on incomplete local declarations. Whole commands require an
error-free elaboration. The adapter joins checked binder punctuation and closed
comments, then fills the line only when every term is covered. User source and
positions remain unchanged. The reporter uses the distribution's existing
WASM entry point; neither Lean's kernel nor Monaco is patched.

`lean-runtime.json` pins the binary, its paired Init snapshot and library
archives. `lean-assets.mjs` verifies SHA-256 before extraction and prepares the
full runtime, compressed snapshot, core library and optional Std/Lean packs.
Only generated build artifacts contain these files. Browser cache keys include
the pinned runtime version. The browser library and native files under
`correctness/` have separate builds; native `.olean` files are not reused as
WASM artifacts.

`lean-mathlib.json` pins Mathlib and its toolchain. The CI builds a native i386
compiler from the release's recorded recipe, with the same compiler identity,
pointer width and serialization settings as the browser. Lake builds Mathlib
and the exact package revisions from its manifest. The packager verifies the
browser core's `.olean` identity for every module, checks coverage of every
Mathlib source module and emits a dependency catalog plus compressed, hashed
module artifacts. These are generated assets, never source-controlled binaries.
The native compiler keeps its full standard library, including the private APIs
used to elaborate dependencies. Browser core files come from the original
pinned SDK. No compiler headers are rewritten. After the complete Lake build,
`replay-sdk.lean` kernel-checks each compiled module's actual private proof bodies
in its native dependency context, where opaque public SDK declarations have
their private implementations. Module data and import regions are released
after each check to stay within the 32-bit address space. Every compiled Mathlib
and package module is inventoried; import-only modules are checked for empty
declarations. Browser-facing declarations must equal the checked private source
or Lean's axiom abstraction with the same signature and safety. Private proofs
are checked with the original implementations, so hiding a constructor does not
invalidate them. Regressions reject changed exports and forged proof bodies.
Public core payloads must match
the original browser SDK outside their descriptive commit fields. The later
recipe changes `Lean.Shell`; the audit compares those declarations individually
against metadata compiled in isolation from the SDK's original source pin and
rejects dependencies on any changed frontend API.
The packager uses the original SDK for core modules and native outputs for
Mathlib and its packages. Any replay or comparison failure blocks publication.
The separate library workflow checks the known compatibility cases first, then
the entire library and the Lean browser tests. Its release ID hashes the pins,
compiler recipe, compatibility patches, import lexer and packaging scripts.
Editor source, styling and the semantic reporter do not change this ID. Normal
playground CI downloads that release, verifies its provenance and SHA-256 hashes,
and compiles the reporter with the matching cached or released i386 compiler.
The library ID also versions browser asset URLs, so a new library cannot reuse
an older cached catalog merely because its compiler pin stayed the same.
An initial version job reuses an existing published release even when GitHub's
PR path filters still include earlier library edits. After publication or reuse,
a separate job retries only matching playground runs whose library installation
failed; ordinary test failures are left for the next source correction.

Compatibility options affect elaboration transparency in the identified pinned
dependency files; they do not disable Lean's kernel checks or add axioms. The
Lake runner removes verbose upstream frontend debug messages, preserves errors,
and retries an unreadable cached `.olean` once after removing that build output.
An unresolved proof always fails the build. Partial Lake results survive failed
builds, while incomplete libraries are never published as complete releases.
For a module part whose logical serialization address crosses the 32-bit
boundary, the runner instead rechecks its source with the original Lake setup
and uses Lean's public `saveModuleDataParts` API with a safe arbitrary address
seed. It reads the resulting parts back before retrying the import. Declaration
names, types and kernel checking are preserved; the Lean binary is unchanged.

`LeanLibrary` resolves import closures, limits downloads to eight at a time,
verifies hashes and installs artifacts into the worker's filesystem. Both the
resident checker and local module compiler use this loader. CacheStorage is
optional; a corrupt download is evicted before retrying.

`lean-isolation.js` supplies COOP/COEP within the site's service-worker scope,
allowing the pthread runtime to run on GitHub Pages. It is registered lazily
when Lean is first opened. The workspace must save successfully before the
single reload; failure leaves the editable file in place. The service worker
does not provide an offline copy of the complete IDE.

## Static site and validation

The site bundles HTML, CSS, JavaScript, the matching Go runtime support and
the Go checker compiled to WebAssembly. All assets are served from the same
site. Checking runs in a worker and requires no backend or browser extension.
The generated `dist/` directory can be served by any static host.

See [Build and test](README.md#build-and-test) for prerequisites, local preview
and validation commands. GitHub Actions runs the Go, JavaScript and browser
checks for pull requests. Successful `main` builds deploy to
[GitHub Pages](https://sttts.github.io/ccgo/); pull requests do not deploy.

## Open implementation and design questions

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
