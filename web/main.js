import { monaco } from "./monaco.js";
import { LanguageClient } from "./client.js";
import { defaultExample, examples } from "./examples.js";
import { editorRange, protocolPosition, RevisionQueue } from "./protocol.mjs";
import "./styles.css";

const $ = (id) => document.getElementById(id);
const uri = monaco.Uri.parse("file:///program.ccgo");
const storageKey = "ccgo.playground.v1";
const stored = readStorage(storageKey, null);
let currentExample = stored?.example ?? defaultExample;
let filename = stored?.filename || examples[defaultExample].filename;
let dark = readStorage(
  "ccgo.theme",
  matchMedia("(prefers-color-scheme: dark)").matches,
);
let client, queue, inspection;
let ready = false;
let generation = 0;
let cursorRequest = 0;
let checkTimer, inspectTimer, saveTimer;
let diagnostics = [];
let gutterLines = new Map();

const model = monaco.editor.createModel(
  stored?.source ?? examples[defaultExample].source,
  "ccgo",
  uri,
);
$("editor").replaceChildren();
const editor = monaco.editor.create($("editor"), {
  model,
  theme: dark ? "ccgo-dark" : "ccgo-light",
  ariaLabel: "ccgo source editor",
  fontFamily: '"SFMono-Regular", Consolas, "Liberation Mono", Menlo, monospace',
  fontSize: 15,
  lineHeight: 25,
  padding: { top: 20, bottom: 24 },
  minimap: { enabled: false },
  automaticLayout: true,
  tabSize: 4,
  insertSpaces: true,
  scrollBeyondLastLine: false,
  renderLineHighlight: "line",
  glyphMargin: true,
  lineDecorationsWidth: 12,
  folding: true,
  showFoldingControls: "mouseover",
  bracketPairColorization: { enabled: true },
  quickSuggestions: { other: true, comments: false, strings: false },
  suggest: { showWords: false },
  wordBasedSuggestions: "off",
  wordWrap: examples[currentExample]?.wordWrap ?? "off",
  stickyScroll: { enabled: false },
  cursorSmoothCaretAnimation: "off",
  overviewRulerBorder: false,
});
const goalDecorations = editor.createDecorationsCollection();
const gutterDecorations = editor.createDecorationsCollection();

for (const [key, example] of Object.entries(examples)) {
  const option = document.createElement("option");
  option.value = key;
  option.textContent = example.title;
  $("example-select").append(option);
}
$("example-select").value = currentExample;
$("filename").textContent = filename;
applyTheme();
editor.setPosition(
  model.validatePosition(
    stored?.position || model.getPositionAt(startOffset(model.getValue())),
  ),
);
updateCursor(editor.getPosition());

function startOffset(source) {
  return examples[currentExample]?.startAtTop
    ? 0
    : Math.max(0, source.indexOf("?"));
}

function readStorage(key, fallback) {
  try {
    return JSON.parse(localStorage.getItem(key)) ?? fallback;
  } catch {
    return fallback;
  }
}

function persist() {
  try {
    localStorage.setItem(
      storageKey,
      JSON.stringify({
        source: model.getValue(),
        position: editor.getPosition(),
        filename,
        example: currentExample,
      }),
    );
    $("save-status").textContent = "Saved in this browser";
  } catch {
    $("save-status").textContent = "Draft not saved · use Download";
  }
}

function applyTheme() {
  document.body.classList.toggle("dark", dark);
  monaco.editor.setTheme(dark ? "ccgo-dark" : "ccgo-light");
  $("theme-button").setAttribute(
    "aria-label",
    dark ? "Switch to light theme" : "Switch to dark theme",
  );
  try {
    localStorage.setItem("ccgo.theme", JSON.stringify(dark));
  } catch {}
}

function status(state, text, millis) {
  $("service-indicator").className = `status-indicator ${state}`;
  $("check-status").textContent = text;
  $("check-time").textContent =
    millis === undefined ? "" : `${Math.round(millis)} ms`;
}

function pending() {
  inspection = null;
  cursorRequest++;
  $("expected-type").textContent = "…";
  $("selection-status").textContent = ready ? "Checking…" : "Starting…";
  $("type-caption").textContent = "Waiting for the current source revision.";
  $("context-list").replaceChildren(empty("Checking the current context…"));
  $("context-count").textContent = "…";
  $("goal-count").textContent = "…";
  $("problem-count").textContent = "…";
  $("goal-list").replaceChildren(
    empty("Waiting for the current source revision."),
  );
  $("problem-list").replaceChildren(
    empty("Waiting for the current source revision."),
  );
  $("complete-button").hidden = true;
  $("next-goal-button").disabled = true;
  goalDecorations.clear();
  gutterDecorations.clear();
  gutterLines.clear();
  monaco.editor.setModelMarkers(model, "ccgo", []);
  if (document.body.dataset.service !== "error")
    status("checking", ready ? "Checking…" : "Starting language service…");
}

function fatal(error) {
  ready = false;
  client?.dispose();
  document.body.dataset.service = "error";
  $("error-banner").hidden = false;
  $("error-message").textContent = error.message;
  $("check-button").disabled = true;
  $("expected-type").textContent = "Unavailable";
  $("selection-status").textContent = "Service stopped";
  $("type-caption").textContent =
    "Your draft is still editable and can be downloaded.";
  status("error", "Language service unavailable");
}

async function startService() {
  // A replaced worker must never update the current editor session.
  const session = ++generation;
  client?.dispose();
  ready = false;
  document.body.dataset.service = "loading";
  $("error-banner").hidden = true;
  $("check-button").disabled = true;
  pending();
  queue = new RevisionQueue((method, { version, text }) => {
    if (method === "textDocument/didOpen")
      client.notify(method, {
        textDocument: {
          uri: uri.toString(),
          languageId: "ccgo",
          version,
          text,
        },
      });
    else
      client.notify(method, {
        textDocument: { uri: uri.toString(), version },
        contentChanges: [{ text }],
      });
  });
  queue.update(model.getVersionId(), model.getValue());
  client = new LanguageClient(
    (method, params) => {
      if (session !== generation) return;
      if (method === "window/logMessage" && params.type === 1)
        return fatal(new Error(params.message));
      if (
        method !== "textDocument/publishDiagnostics" ||
        params.uri !== uri.toString()
      )
        return;
      if (
        !queue.complete(params.version) ||
        params.version !== model.getVersionId()
      )
        return;
      diagnostics = params.diagnostics;
      renderProblems();
      inspect();
    },
    (error) => {
      if (session === generation) fatal(error);
    },
  );
  try {
    await client.start();
    if (session !== generation) return;
    ready = true;
    document.body.dataset.service = "ready";
    $("check-button").disabled = false;
    queue.flush();
  } catch (error) {
    if (session === generation && error.code !== -32800) fatal(error);
  }
}

function queryParams(position = editor.getPosition()) {
  return {
    textDocument: { uri: uri.toString() },
    position: protocolPosition(position),
    version: model.getVersionId(),
  };
}

async function request(method, position, token, fallback = null) {
  if (!ready || queue.checked !== model.getVersionId()) return fallback;
  try {
    return await client.request(method, queryParams(position), token);
  } catch (error) {
    if (error.code !== -32800 && error.code !== -32801) fatal(error);
    return fallback;
  }
}

async function inspect() {
  // Cursor movement can make a result obsolete without changing the source.
  const ticket = ++cursorRequest;
  const version = model.getVersionId();
  const value = await request("ccgo/inspect", editor.getPosition());
  if (
    !value ||
    ticket !== cursorRequest ||
    value.version !== version ||
    version !== model.getVersionId()
  )
    return;
  inspection = value;
  renderInspection();
}

function empty(text) {
  const node = document.createElement("p");
  node.className = "empty-state";
  node.textContent = text;
  return node;
}

function focusRange(range) {
  const target = editorRange(range);
  editor.setSelection(
    new monaco.Selection(
      target.endLineNumber,
      target.endColumn,
      target.startLineNumber,
      target.startColumn,
    ),
  );
  editor.revealRangeInCenterIfOutsideViewport(target);
  editor.focus();
  inspect();
}

function listButton(kind, symbol, text, detail, range) {
  const button = document.createElement("button");
  button.className = `${kind}-item`;
  const icon = document.createElement("span");
  icon.className = `${kind}-symbol`;
  icon.textContent = symbol;
  const copy = document.createElement("span");
  copy.className = "item-copy";
  const title = document.createElement(kind === "goal" ? "code" : "span");
  title.textContent = text;
  const caption = document.createElement("small");
  caption.textContent = detail;
  copy.append(title, caption);
  button.append(icon, copy);
  button.onclick = () => focusRange(range);
  return button;
}

function renderInspection() {
  const value = inspection;
  const selected = value.selection;
  document
    .querySelector(".type-section")
    .classList.toggle("has-goal", !!selected?.goal);
  $("type-heading").textContent = selected?.goal
    ? "Expected type"
    : "Type at cursor";
  $("expected-type").textContent = selected?.type || "—";
  $("selection-status").textContent = selected?.goal
    ? "Open goal"
    : selected?.status || "No selection";
  $("selection-location").textContent = selected
    ? `Ln ${selected.range.start.line + 1}`
    : "at cursor";
  $("type-caption").textContent = selected?.goal
    ? "Replace this goal with a term of the expected type."
    : selected
      ? "Inferred in the visible context below."
      : "Select an expression or an open goal to inspect it.";
  $("complete-button").hidden = !selected?.goal;
  $("context-count").textContent = value.context.length;
  $("context-list").replaceChildren(
    ...value.context.map((binding) => {
      const row = document.createElement("div");
      row.className = "context-binding";
      const name = document.createElement("span");
      name.className = "binding-name";
      name.textContent = binding.name;
      if (binding.status !== "checked") {
        const state = document.createElement("small");
        state.textContent = binding.status;
        name.append(state);
      }
      const type = document.createElement("span");
      type.className = "binding-type";
      type.textContent = binding.type;
      row.append(name, type);
      return row;
    }),
  );
  if (!value.context.length)
    $("context-list").append(
      empty("No bindings are visible at this position."),
    );
  $("goal-count").textContent = value.goals.length;
  $("next-goal-button").disabled = !value.goals.length;
  $("goal-list").replaceChildren(
    ...value.goals.map((goal) => {
      const button = listButton(
        "goal",
        "?",
        goal.expected,
        `Line ${goal.range.start.line + 1}, column ${goal.range.start.character + 1}`,
        goal.range,
      );
      if (
        selected?.goal &&
        selected.range.start.line === goal.range.start.line &&
        selected.range.start.character === goal.range.start.character
      )
        button.classList.add("selected");
      return button;
    }),
  );
  if (!value.goals.length)
    $("goal-list").append(
      empty(
        value.errors
          ? "No open goals in the parsed regions."
          : "No open goals. All definitions are complete.",
      ),
    );
  goalDecorations.set(
    value.goals.map((goal) => ({
      range: editorRange(goal.range),
      options: {
        inlineClassName: "ccgo-hole",
        stickiness:
          monaco.editor.TrackedRangeStickiness.NeverGrowsWhenTypingAtEdges,
      },
    })),
  );
  const parts = [];
  if (value.errors)
    parts.push(`${value.errors} ${value.errors === 1 ? "error" : "errors"}`);
  if (value.goals.length)
    parts.push(
      `${value.goals.length} open ${value.goals.length === 1 ? "goal" : "goals"}`,
    );
  status(value.status, parts.join(" · ") || "Checked", value.checkMillis);
}

function renderProblems() {
  renderGutter();
  const severity = {
    1: monaco.MarkerSeverity.Error,
    2: monaco.MarkerSeverity.Warning,
    3: monaco.MarkerSeverity.Info,
    4: monaco.MarkerSeverity.Hint,
  };
  monaco.editor.setModelMarkers(
    model,
    "ccgo",
    diagnostics.map((diagnostic) => ({
      ...editorRange(diagnostic.range),
      message: diagnostic.message,
      severity: severity[diagnostic.severity],
      code: diagnostic.code,
      source: "ccgo",
    })),
  );
  const problems = diagnostics.filter((diagnostic) => diagnostic.severity < 4);
  $("problem-count").textContent = problems.length;
  $("problem-list").replaceChildren(
    ...problems.map((diagnostic) => {
      const button = listButton(
        "problem",
        diagnostic.severity === 1 ? "×" : "i",
        diagnostic.message,
        `Line ${diagnostic.range.start.line + 1} · ${diagnostic.code}`,
        diagnostic.range,
      );
      if (diagnostic.severity !== 1) button.classList.add("info");
      return button;
    }),
  );
  if (!problems.length)
    $("problem-list").append(empty("No errors or warnings."));
}

function renderGutter() {
  gutterLines = new Map();
  for (const diagnostic of diagnostics) {
    const error = diagnostic.severity === 1;
    if (!error && diagnostic.code !== "hole") continue;
    const { start, end } = diagnostic.range;
    const lastLine =
      end.line > start.line && end.character === 0 ? end.line - 1 : end.line;
    for (let line = start.line; line <= lastLine; line++) {
      let entry = gutterLines.get(line + 1);
      if (!entry) {
        entry = {
          kind: error ? "error" : "goal",
          target: diagnostic.range,
          messages: [],
        };
        gutterLines.set(line + 1, entry);
      }

      // One marker per line; an error takes precedence over an open goal.
      if (error) {
        entry.kind = "error";
        entry.target = diagnostic.range;
      }
      entry.messages.push(diagnostic.message);
    }
  }
  gutterDecorations.set(
    [...gutterLines].map(([line, entry]) => ({
      range: new monaco.Range(line, 1, line, 1),
      options: {
        glyphMarginClassName: `ccgo-glyph ccgo-glyph-${entry.kind}`,
        glyphMarginHoverMessage: {
          value: entry.messages.join("\n\n"),
          isTrusted: false,
          supportHtml: false,
        },
        linesDecorationsClassName: `ccgo-line-${entry.kind}`,
        linesDecorationsTooltip: entry.messages.join("\n"),
        stickiness:
          monaco.editor.TrackedRangeStickiness.NeverGrowsWhenTypingAtEdges,
      },
    })),
  );
}

editor.onMouseDown(({ target }) => {
  const { GUTTER_GLYPH_MARGIN, GUTTER_LINE_DECORATIONS } =
    monaco.editor.MouseTargetType;
  if (
    target.type !== GUTTER_GLYPH_MARGIN &&
    target.type !== GUTTER_LINE_DECORATIONS
  )
    return;
  const entry = gutterLines.get(target.position?.lineNumber);
  if (entry) focusRange(entry.target);
});

monaco.languages.registerHoverProvider("ccgo", {
  provideHover: async (model, position, token) => {
    const hover = await request("textDocument/hover", position, token);
    return hover
      ? {
          range: editorRange(hover.range),
          contents: [
            {
              value: hover.contents.value,
              isTrusted: false,
              supportHtml: false,
            },
          ],
        }
      : null;
  },
});
monaco.languages.registerCompletionItemProvider("ccgo", {
  triggerCharacters: ["?"],
  provideCompletionItems: async (model, position, context, token) => {
    const items = await request("textDocument/completion", position, token, []);
    const kinds = {
      3: "Function",
      6: "Variable",
      7: "Class",
      14: "Keyword",
      15: "Snippet",
    };
    return {
      suggestions: items.map((item) => ({
        label: item.label,
        detail: item.detail,
        kind: monaco.languages.CompletionItemKind[kinds[item.kind] || "Text"],
        sortText: item.sortText,
        filterText: item.filterText,
        insertText: item.textEdit.newText,
        insertTextRules:
          item.insertTextFormat === 2
            ? monaco.languages.CompletionItemInsertTextRule.InsertAsSnippet
            : 0,
        range: editorRange(item.textEdit.range),
      })),
    };
  },
});
monaco.languages.registerDefinitionProvider("ccgo", {
  provideDefinition: async (model, position, token) => {
    const locations = await request(
      "textDocument/definition",
      position,
      token,
      [],
    );
    return locations.map((location) => ({
      uri: monaco.Uri.parse(location.uri),
      range: editorRange(location.range),
    }));
  },
});
monaco.languages.registerDocumentSymbolProvider("ccgo", {
  provideDocumentSymbols: async (model, token) => {
    const symbols = await request(
      "textDocument/documentSymbol",
      editor.getPosition(),
      token,
      [],
    );
    const kinds = { 12: "Function", 13: "Variable", 26: "TypeParameter" };
    return symbols.map((symbol) => ({
      name: symbol.name,
      detail: symbol.detail,
      kind: monaco.languages.SymbolKind[kinds[symbol.kind] || "Variable"],
      tags: [],
      range: editorRange(symbol.range),
      selectionRange: editorRange(symbol.selectionRange),
    }));
  },
});

async function forceCheck() {
  if (!ready || queue.busy) return;
  if (queue.sent !== model.getVersionId()) return queue.flush();
  pending();
  queue.busy = true;
  try {
    await client.request("ccgo/check", queryParams());
  } catch (error) {
    if (error.code !== -32800 && error.code !== -32801) fatal(error);
  }
}

editor.addAction({
  id: "ccgo.check",
  label: "ccgo: Check document",
  keybindings: [monaco.KeyMod.CtrlCmd | monaco.KeyCode.Enter],
  run: forceCheck,
});
editor.addAction({
  id: "ccgo.nextGoal",
  label: "ccgo: Next open goal",
  run: () => $("next-goal-button").click(),
});
editor.onDidChangeModelContent(() => {
  queue?.update(model.getVersionId(), model.getValue());
  pending();
  clearTimeout(checkTimer);
  checkTimer = setTimeout(() => {
    if (ready) queue.flush();
  }, 170);
  clearTimeout(saveTimer);
  saveTimer = setTimeout(persist, 350);
});
editor.onDidChangeCursorPosition(({ position }) => {
  updateCursor(position);
  clearTimeout(inspectTimer);
  inspectTimer = setTimeout(inspect, 70);
});

function updateCursor(position) {
  $("cursor-position").textContent =
    `Ln ${position.lineNumber}, Col ${position.column}`;
}

function replaceSource(source, name = "program.ccgo") {
  filename = name;
  $("filename").textContent = filename;
  editor.updateOptions({
    wordWrap: examples[currentExample]?.wordWrap ?? "off",
  });
  editor.pushUndoStop();
  editor.executeEdits("ccgo.load", [
    { range: model.getFullModelRange(), text: source },
  ]);
  editor.pushUndoStop();
  editor.setPosition(model.getPositionAt(startOffset(source)));
  editor.revealLineInCenter(editor.getPosition().lineNumber);
  editor.focus();
  persist();
}

$("example-select").onchange = () => {
  currentExample = $("example-select").value;
  const example = examples[currentExample];
  replaceSource(example.source, example.filename);
};
$("open-button").onclick = () => $("file-input").click();
$("file-input").onchange = async () => {
  const file = $("file-input").files[0];
  if (!file) return;
  if (file.size > 8 * 1024 * 1024) {
    $("save-status").textContent = "File exceeds the 8 MiB limit";
    return;
  }
  currentExample = "";
  $("example-select").value = "";
  replaceSource(await file.text(), file.name);
  $("file-input").value = "";
};
$("download-button").onclick = () => {
  const url = URL.createObjectURL(
    new Blob([model.getValue()], { type: "text/plain;charset=utf-8" }),
  );
  const link = document.createElement("a");
  link.href = url;
  link.download = filename;
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
};
$("check-button").onclick = forceCheck;
$("theme-button").onclick = () => {
  dark = !dark;
  applyTheme();
};
$("commands-button").onclick = () => {
  editor.focus();
  editor.trigger("ccgo", "editor.action.quickCommand", null);
};
$("complete-button").onclick = () => {
  editor.focus();
  editor.trigger("ccgo", "editor.action.triggerSuggest", {});
};
$("next-goal-button").onclick = () => {
  if (!inspection?.goals.length) return;
  const offset = model.getOffsetAt(editor.getPosition());
  const goal =
    inspection.goals.find(
      (goal) =>
        model.getOffsetAt({
          lineNumber: goal.range.start.line + 1,
          column: goal.range.start.character + 1,
        }) > offset,
    ) || inspection.goals[0];
  focusRange(goal.range);
};
$("help-button").onclick = () => $("help-dialog").showModal();
$("close-help").onclick = () => $("help-dialog").close();
$("retry-button").onclick = startService;

const splitter = $("splitter");
function resize(width) {
  const clamped = Math.max(300, Math.min(window.innerWidth - 320, width));
  document.documentElement.style.setProperty("--right-width", `${clamped}px`);
  splitter.setAttribute("aria-valuenow", Math.round(clamped));
}
splitter.onpointerdown = (event) => {
  splitter.setPointerCapture(event.pointerId);
};
splitter.onpointermove = (event) => {
  if (splitter.hasPointerCapture(event.pointerId))
    resize(window.innerWidth - event.clientX);
};
splitter.onpointerup = (event) =>
  splitter.releasePointerCapture(event.pointerId);
splitter.onkeydown = (event) => {
  if (event.key === "ArrowLeft" || event.key === "ArrowRight") {
    event.preventDefault();
    resize(
      document.querySelector(".inspector").getBoundingClientRect().width +
        (event.key === "ArrowLeft" ? 20 : -20),
    );
  }
};
window.addEventListener("beforeunload", persist);
startService();
