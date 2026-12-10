# Using the ccgo IDE

[**Open the web IDE →**](https://sttts.github.io/ccgo/) · [Language overview](README.md)

The IDE runs directly in your browser, without installation. Edit source on
the left; inspect types, contexts and open goals on the right. Completion,
hover and error underlines use the Go checker running as WebAssembly in a
worker. Checking runs automatically as you type.
Results belong to a source revision; an older check cannot overwrite newer
results. While checking edits in the same file, the inspector keeps its
previous view until current results arrive. Unchanged context sections retain
their expansion, focus and scroll position. Switching files clears the previous
file's inspection.

## Lean Go proof states

The [Lean Go tutorial](web/lean-tutorial.ccgo) covers goal-directed proof
construction with five exercises and solutions. The separate advanced
[tactic extensions](web/tactic-extensions.ccgo) example demonstrates defining
and binding new tactics; [the extension guide](TACTIC-EXTENSIONS.md) explains
the Go API and build mechanics.

Inside a tactic command, the **Lean Go** pane shows its input goals. In the gap
after it, the pane shows the output goals. Failed commands retain their input
state. Term arguments keep ordinary type inspection and diagnostic underlines.

## Tutorial and examples

New sessions open the [complete tutorial](web/tutorial.ccgo) at the beginning.
It develops products and sums, dependent functions and records, `Type` versus
`Prop`, proofs, inductive types, the lambda cube, universes and terminating
control flow. Practice exercises follow complete introductions and include
hints and solutions. Returning sessions restore saved files and cursor positions.

A `●` before an example's filename means it differs from the current bundled
original. A notice above the editor opens **Compare / update**, with a Monaco
diff and **Keep copy and restore original**. The copy appears separately under
the workspace root and in its own tab; restoring one example never changes other files.
If the root has a `ccgo.mod`, the copy gets its own folder and manifest so its
declarations do not affect the root package.
The previous original is retained for edited examples. When a newer original
arrives, **Prepare three-way merge** combines independent edits and retains
conflicting hunks, including all three versions, for manual resolution. The
merge result can be edited in the comparison before applying it. The ordinary
live checker checks the applied result. Older copies without a known previous
original still support direct comparison and restoration with a copy.

A [Riemann](web/riemann/riemann.ccgo) tab starts beside the tutorial. Its statement
and supporting definitions are checked; `RiemannProof` has one open goal.
Supporting files are available in **examples → riemann** or through F12.
Closing the tab is remembered.

The Explorer has one ordinary directory tree. The **examples**
folder contains both tutorials, the tactic extensions, the import example and
Riemann. Personal files can live beside them, including inside example folders.
Each tutorial has its own module folder, keeping the lessons independent even
when a personal module is created at the workspace root.
Opening a file retains its edits. Copies and edited retired examples appear at
the workspace root. A file's bundled origin controls comparison and updating;
it does not give the file a separate place in the tree.

## Files and tabs

Use **New file** in the Explorer header to create a named `.ccgo` file.
Choose its **Folder** and filename; **Will create** shows the full destination
before creation. The selected directory is the default, independently of any
previously visited module. A filename may include subdirectories. Existing
filenames are rejected. New source files inherit an available sibling's package.
The visible, editable **ccgo.mod** names its containing module. Its contents are
validated as module configuration rather than parsed as a source program.
**New folder** creates a folder inside the selected directory; the dialog shows
its full path. Empty folders remain after reloading or deleting their last file.
The header's compact icons also provide **Open file**, **Open project**,
**Download** and **Delete**; hovering shows their names and destinations.

Select one file or folder in the tree, then use the header's actions. Only that
entry is selected; choosing a folder keeps the current editor open. **Download**
saves the selected file or exports the selected folder as a ZIP, including
current edits, `ccgo.mod`, subdirectories and empty folders. Click the
**Explorer** heading to select the root and export the whole tree.
Extraction recreates the selected folder and its relative paths.
The trash button **Delete** removes the selected file or empty folder after
confirmation showing its path. It is disabled for nonempty folders and the root.
Deletion removes a file's tab and persists across reloads, including for bundled
files and folders. Cancel leaves the entry in place. Deleting an imported file
rechecks its dependents; a deleted manifest removes that directory's module boundary.

Files open in separate tabs, including files reached through imports, proof
goals and F12. Each file retains its edits, undo history, cursor and scroll
position while switching tabs. Closing a tab keeps its source in the Explorer.
Open tabs and source text are restored after reloading. **Open file** accepts
several files at once.

When tabs do not fit, a visible scrollbar and subtle edge shadows show where
more tabs are available. Scrolling keeps the current file active. Opening a
file reveals its full tab, including the close button.

Explorer folders can be collapsed with a click or arrow keys. Their state
survives cursor movement, tab changes and reloads. Definition and proof jumps
reveal the destination's folders.

Edits are saved in this browser. **Download** exports the selected source file;
it does not include inline evaluation results.

## Checked regions and open goals

Green backgrounds mark fully checked terms. When all code on a line is checked,
its background spans the editor width, including valid `package` clauses.
Comments and empty lines are green too. Checked parameter declarations include
their names and the spaces between them. An unfinished function's name and body
braces remain unshaded, as does the indentation before an open `return ?`.
Open goals, errors and uses of unfinished definitions stay outside the green
regions; independent completed parts below them can still be green.
Editing revokes the enclosing checked region and later regions until the next
check; earlier completed regions retain green.

Select `?` to see its expected type and local context. Replace it with a term,
or use **Ctrl Space** for completion. Each hole is a separate goal. `_` is an
ignored binder or pattern wildcard, rather than an open term.

Orange `?` circles beside the line numbers open the corresponding proof goal,
including goals in imported files. They disappear when those goals are closed.
The same goals appear in orange in the overview on the right; red marks errors.
Click a marker to open its source or unfinished import proof.
The question-mark arrows above the editor jump to the previous or next goal.
Each arrow is gray when no goal lies in its direction from the cursor.
Without open goals, both are disabled; navigation stops at the first and last.
Unfinished imports lead directly to their open proof.

## Types and context

The context pane groups visible bindings under **Local**, **Axioms**,
**Current File**, **Package** and one collapsible row per import. Local stays
open; the other sections remember their expanded state per editor file,
including after reload. Imported files and binding definitions open with a
click. Axioms is currently empty: the language has no axiom declarations;
function parameters and local proof assumptions appear under Local.

## Navigation and direct links

Use F12 to open a definition or an imported package's source. The browser's
Back and Forward buttons, the editor's plain arrow buttons and Alt+Left/Right
return to earlier files and cursor positions, including jumps within one file.
Monaco remains the unmodified npm package; ccgo's Explorer, tabs and navigation
use its public APIs.

Files and positions can be opened directly, for example
[the tutorial](https://sttts.github.io/ccgo/#file=tutorial.ccgo&line=20&column=1)
or [Riemann's proof](https://sttts.github.io/ccgo/#file=riemann/riemann.ccgo&line=32&column=6).
Lines and columns start at one. A direct link focuses the editor at its target,
so typing works without another click. Switching tabs and moving the cursor
update the address; cursor movement replaces the current history entry so Back
returns to earlier jumps. Built-in example links work in a fresh browser.
Links to personal files and projects require those files in that browser's
workspace; their contents are not embedded in the URL.

## Evaluate values

Write `term expression`, `eval expression`, or `extract Name = expression`
to keep an output request in the source. Results appear automatically below
each command when the file opens or changes. `term` preserves computation
inside function bodies; `eval` normalizes them. Both show a value and its type.
Commands inside functions use the local context at their source position,
including the current versions of assigned variables. Unknown parameters stay
symbolic in `term` and `eval`. Outputs are queries performed while inspecting
the source; calling a function does not print them again.

```go
func F(x int) int { return 1 + 2 }
term F  // Displays a function whose body contains 1 + 2.
eval F  // Displays a function whose body returns 3.
```

`extract` shows proof-erased code without executing the term; it includes
runtime dependencies and is displayed in the same output widget. Expand it
to inspect the full program. The intermediate notation is not executable Go.

The commands survive saving and downloading; their output is recomputed.
Removing a command removes its output. Editing revokes results immediately,
then the checker refreshes them. An unfinished or invalid command shows an
inline error while independent commands continue to display their results.

Press **Shift+Enter** in a term or declaration to show its value and type below
the code. Select a complete expression to evaluate that expression in its local
context. The green gutter arrow shown on hover and the editor's **▶** button
perform the same action. Results use the Go reduction kernel running as WASM.
They are separate from the source and omitted from downloads. Tabs retain
their results; editing clears results, including outputs that may depend on
another edited file. Terms with open goals or unchecked dependencies cannot run.
The Play button is enabled only for an evaluable term or complete selection.
On an output command it repeats that command; on an ordinary expression it
normalizes, like `eval`.
Use the small **⤢** button beside a result to open its value and type in a larger,
indented view with syntax highlighting. Escape closes this read-only view.

The [native REPL](README.md#run-it-locally) accepts multiline functions,
dependent types and inductive data. A failed submission leaves the previous
environment intact. Use **:context** for bindings, **:reset** to discard
submissions, and **:help** for commands.
`go run ./cmd/iccgo path/to/file.ccgo` preloads a checked file and resolves local
imports through its nearest `ccgo.mod`. Reset returns to that preloaded
environment. Long or deeply nested values may be abbreviated with `…`.

## Lean 4 files

Open **lean4.lean** in the Explorer for an introduction to real Lean 4, or
create or upload a file with the `.lean` extension. These files use Lean's
syntax and are checked by a pinned Lean WASM build in your browser.
`lean-tutorial.ccgo` remains the introduction to ccgo's Lean Go tactics.

The first Lean file downloads the compiler and core library. The browser
enables isolation with a service worker and reloads once after saving your
workspace. No browser extension or proof server is needed. The core library,
`Std` and `Lean` are cached; the latter two load only when imported.
Green backgrounds mark checked commands and terms, including imports, types
and parameters in unfinished declarations. Independent declarations after an
open proof can still be green. Closed comments and blank lines are green too;
unfinished terms and their indentation stay unshaded.

Place the cursor on a term or tactic to see its expected type, hypotheses
and tactic goals on the right. `sorry` and `?_` mark unfinished work.
Symbol completion and hover use Lean's own information. Type an abbreviation
such as `\forall` or `\exists` and accept its completion with Tab for Unicode.
`#check`, `#eval`, `#reduce` and `#print` display their output below the command.
The ccgo Play command is unavailable for Lean files; use Lean's commands instead.

Lean source files share the normal tree, tabs, downloads and browser storage.
A folder containing `.lean` files needs no `ccgo.mod`. Local imports are built
with Lean in a separate worker; their first build can take longer. F12 on a
local import opens its file. Changing a dependency invalidates the imported
environment. An unfinished dependency has an orange marker linking to its proof.

`lean-toolchain`, `lakefile.lean`, `lakefile.toml` and `lake-manifest.json` are
preserved when opening and downloading a project. They do not select a different
browser compiler or execute Lake. Mathlib and its locked packages are built
with the matching compiler in GitHub Actions. Importing a Mathlib module loads
only its transitive dependencies, with progress shown while downloading; later
checks and visits reuse the browser cache. Open `mathlib.lean` for a `ring` example
and an exercise. Prefer specific imports: importing the entire library can
exceed browser memory. Arbitrary additional Lake packages are not installed.
Navigation into bundled library source and the full Lean Infoview widget system
are outside this integration.

## Projects and imports

Source files accept Go-style `package` clauses and import syntax. A
`ccgo.mod` identifies the module with a single line and no dependency list:

```text
module example.com/project
```

Use **Open project** to select a local folder with `ccgo.mod` and `.ccgo` files.
The Explorer shows the project's source folders. Imports resolve packages within
that module, with Go-style exported names and aliases. No remote dependencies
are fetched.

An orange marker at an import means the loaded dependency contains actual open
`?` goals, including in transitive imports. Click the marker or **Open ? goal**
in Problems to jump to the unfinished proof. F12 on the import path opens its
source file. The message identifies the first goal's file and line.
Complete the proof to clear the marker; the checker updates automatically.
Missing packages and invalid proofs produce red errors.
Try **examples → imports → main.ccgo** to follow this workflow.

If a project or local dependency is missing, **Open project folder** in Problems
loads the module folder. Project edits persist in this browser;
**Download** saves the selected file or folder.

## Implementation and local development

The [implementation guide](IMPLEMENTATION.md) describes the Go packages,
typechecker API, interpreter and language-server protocol. See
[Build and test](README.md#build-and-test) for local builds and browser tests.
