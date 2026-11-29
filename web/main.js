import { monaco } from "./monaco.js";
import { LanguageClient } from "./client.js";
import { ContextView } from "./context.js";
import { Workspace } from "./workspace.mjs";
import { Navigation } from "./navigation.mjs";
import { FileNavigation } from "./files.js";
import { defaultExample, examples } from "./examples.js";
import { editorRange, protocolPosition, RevisionQueue } from "./protocol.mjs";
import {
  newSourceFile,
  projectRoot,
  readProject,
  suggestFilename,
  sourceName,
} from "./projects.mjs";
import "./styles.css";

const $ = (id) => document.getElementById(id);
const inspectorPane = document.querySelector(".inspector");
const storageKey = "ccgo.workspace.v2";
const workspace = new Workspace(
  readStorage(storageKey, null),
  readStorage("ccgo.playground.v1", null),
  {
    source: examples[defaultExample].source,
    filename: examples[defaultExample].filename,
    example: defaultExample,
  },
);
const historyLocation = history.state?.ccgo?.location;
if (historyLocation?.id && workspace.documents[historyLocation.id])
  workspace.open(historyLocation.id);
let project = workspace.project;
let activeFile = workspace.document?.projectId
  ? workspace.document.filename
  : null;
let currentExample = workspace.document?.example ?? "";
let filename = workspace.document?.filename ?? "";
const models = new Map();
let navigation;
let changingDocument = false;
let dark = readStorage(
  "ccgo.theme",
  matchMedia("(prefers-color-scheme: dark)").matches,
);
let client, queue, inspection, serviceStarted;
let displayedInspectionURI = null;
let ready = false;
let generation = 0;
let cursorRequest = 0;
let loadRequest = 0;
let checkTimer, inspectTimer, saveTimer;
let diagnostics = [];
let gutterLines = new Map();

let model = workspace.document ? documentModel(workspace.document) : null;
let uri = model?.uri;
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
const contextView = new ContextView(
  $("context-list"),
  openLocation,
  readStorage("ccgo.context.v1", {}),
  (state) => {
    try {
      localStorage.setItem("ccgo.context.v1", JSON.stringify(state));
    } catch {}
  },
);
const fileNavigation = new FileNavigation(
  $("file-tree"),
  $("editor-tabs"),
  (id) => activateDocument(id),
  closeTab,
);

renderFiles();
$("filename").textContent = filename || "No file open";
$("download-button").disabled = !model;
$("commands-button").disabled = !model;
applyTheme();
if (workspace.document?.view) editor.restoreViewState(workspace.document.view);
else if (model)
  editor.setPosition(
    model.validatePosition(
      workspace.document.position ||
        model.getPositionAt(startOffset(model.getValue())),
    ),
  );
if (historyLocation?.id === workspace.active && historyLocation.selection)
  applySelection(historyLocation.selection);
updateCursor(editor.getPosition());
navigation = new Navigation(
  navigationLocation,
  restoreNavigation,
  (back, forward) => {
    $("back-button").disabled = !back;
    $("forward-button").disabled = !forward;
  },
);
setExplorer(readStorage("ccgo.explorer", window.innerWidth > 720));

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
  syncSource();
  try {
    localStorage.setItem(storageKey, JSON.stringify(workspace.snapshot()));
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
  inspectorPane.setAttribute(
    "aria-busy",
    String(document.body.dataset.service !== "error"),
  );

  // Keep the last view of this file until its next revision has been checked.
  if (!model || displayedInspectionURI !== uri.toString()) {
    displayedInspectionURI = null;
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
    goalDecorations.clear();
    gutterDecorations.clear();
    gutterLines.clear();
    if (model) monaco.editor.setModelMarkers(model, "ccgo", []);
  }
  $("complete-button").disabled = true;
  $("next-goal-button").disabled = true;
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
  inspectorPane.setAttribute("aria-busy", "false");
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
  if (model) queue.update(model.getVersionId(), model.getValue());
  client = new LanguageClient(
    (method, params) => {
      if (session !== generation) return;
      if (method === "window/logMessage" && params.type === 1)
        return fatal(new Error(params.message));
      if (
        method !== "textDocument/publishDiagnostics" ||
        !model ||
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
    if (activeFile) {
      await client.request("ccgo/setWorkspace", {
        files: project.files,
        rootUri: projectURI(project).toString(),
      });
      if (session !== generation) return;
    }
    ready = true;
    document.body.dataset.service = "ready";
    $("check-button").disabled = !model;
    if (!model) {
      inspectorPane.setAttribute("aria-busy", "false");
      status("ready", "Open or create a file");
      $("expected-type").textContent = "—";
      $("selection-status").textContent = "No file";
      $("type-caption").textContent =
        "Open a file in the Explorer or create a new one.";
      $("context-list").replaceChildren(empty("No file open."));
      $("context-count").textContent = "0";
      $("goal-count").textContent = "0";
      $("problem-count").textContent = "0";
      $("goal-list").replaceChildren(empty("No file open."));
      $("problem-list").replaceChildren(empty("No file open."));
    }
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
  if (!model || !ready || queue.checked !== model.getVersionId())
    return fallback;
  try {
    return await client.request(method, queryParams(position), token);
  } catch (error) {
    if (error.code !== -32800 && error.code !== -32801) fatal(error);
    return fallback;
  }
}

async function inspect() {
  if (!model) return;
  // Cursor movement can make a result obsolete without changing the source.
  const ticket = ++cursorRequest;
  const version = model.getVersionId();
  const value = await request("ccgo/inspect", editor.getPosition());
  if (
    !value ||
    ticket !== cursorRequest ||
    value.version !== version ||
    version !== model?.getVersionId()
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
  if (uri) openLocation({ uri: uri.toString(), range });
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
  displayedInspectionURI = value.uri;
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
  $("complete-button").disabled = false;
  $("context-count").textContent = value.contextGroups.reduce(
    (sum, group) => sum + group.bindings.length,
    0,
  );
  contextView.render(uri.toString(), value.contextGroups);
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
          : value.pendingImports
            ? "No local goals. Dependencies are still incomplete."
            : value.status !== "checked"
              ? "No local goals. See Problems for unchecked definitions."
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
  if (value.pendingImports)
    parts.push(
      `${value.pendingImports} incomplete ${value.pendingImports === 1 ? "dependency" : "dependencies"}`,
    );
  status(
    value.status,
    parts.join(" · ") ||
      (value.status === "checked" ? "Checked" : "Checking blocked"),
    value.checkMillis,
  );
  inspectorPane.setAttribute("aria-busy", "false");
}

function incompleteDependency(diagnostic) {
  return (
    ["incomplete-import", "incomplete-package"].includes(diagnostic.code) &&
    diagnostic.relatedInformation?.some((related) => related.code === "hole")
  );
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
      relatedInformation: diagnostic.relatedInformation?.map((related) => ({
        ...editorRange(related.location.range),
        resource: monaco.Uri.parse(related.location.uri),
        message: related.message,
      })),
    })),
  );
  const problems = diagnostics.filter((diagnostic) => diagnostic.severity < 4);
  $("problem-count").textContent = problems.length;
  $("problem-list").replaceChildren(
    ...problems.map((diagnostic) => {
      const button = listButton(
        "problem",
        diagnostic.severity === 1
          ? "×"
          : incompleteDependency(diagnostic)
            ? "?"
            : "i",
        diagnostic.message,
        `Line ${diagnostic.range.start.line + 1} · ${diagnostic.code}`,
        diagnostic.range,
      );
      if (diagnostic.severity !== 1) button.classList.add("info");
      if (incompleteDependency(diagnostic)) button.classList.add("incomplete");
      const entry = document.createElement("div");
      entry.append(button);
      if (
        diagnostic.action === "open-project" ||
        diagnostic.relatedInformation?.some(
          (related) => related.action === "open-project",
        )
      ) {
        const resolve = document.createElement("button");
        resolve.className = "dependency-action";
        resolve.textContent = "Open project folder";
        resolve.onclick = () => $("project-input").click();
        entry.append(resolve);
      }
      for (const related of diagnostic.relatedInformation ?? []) {
        const origin = document.createElement("button");
        origin.className = "problem-origin";
        const name = sourceName(related.location.uri);
        const isGoal = related.code === "hole";
        if (isGoal) origin.classList.add("open-proof");
        origin.textContent = `${isGoal ? "Open ? goal" : "Open source"} · ${name}:${related.location.range.start.line + 1}`;
        const detail = document.createElement("small");
        detail.textContent = related.message;
        origin.append(detail);
        origin.onclick = () => openLocation(related.location);
        entry.append(origin);
      }
      return entry;
    }),
  );
  if (!problems.length)
    $("problem-list").append(empty("No errors or warnings."));
}

function renderGutter() {
  gutterLines = new Map();
  for (const diagnostic of diagnostics) {
    const error = diagnostic.severity === 1;
    if (
      !error &&
      diagnostic.code !== "hole" &&
      !incompleteDependency(diagnostic)
    )
      continue;
    const { start, end } = diagnostic.range;
    const lastLine =
      end.line > start.line && end.character === 0 ? end.line - 1 : end.line;
    for (let line = start.line; line <= lastLine; line++) {
      let entry = gutterLines.get(line + 1);
      if (!entry) {
        entry = {
          kind: error ? "error" : "goal",
          target: incompleteDependency(diagnostic)
            ? diagnostic.relatedInformation.find(
                (related) => related.code === "hole",
              ).location
            : { uri: uri.toString(), range: diagnostic.range },
          messages: [],
        };
        gutterLines.set(line + 1, entry);
      }

      // One marker per line; an error takes precedence over an open goal.
      if (error) {
        entry.kind = "error";
        entry.target = { uri: uri.toString(), range: diagnostic.range };
      }
      entry.messages.push(diagnostic.message);
      for (const related of diagnostic.relatedInformation ?? []) {
        entry.messages.push(
          `${related.location.uri.replace(projectRoot, "")}:${related.location.range.start.line + 1}: ${related.message}`,
        );
      }
    }
  }
  gutterDecorations.set(
    [...gutterLines].map(([line, entry]) => ({
      range: new monaco.Range(line, 1, line, 1),
      options: {
        glyphMarginClassName: `ccgo-glyph ccgo-glyph-${entry.kind}`,
        glyphMarginHoverMessage: {
          value:
            entry.messages.join("\n\n") +
            (entry.kind === "goal" && entry.target.uri !== uri.toString()
              ? "\n\nClick the ? in the gutter to open the first unfinished proof."
              : ""),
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
  if (entry) openLocation(entry.target);
});

monaco.languages.registerHoverProvider("ccgo", {
  provideHover: async (model, position, token) => {
    if (model !== editor.getModel()) return null;
    const hover = await request("textDocument/hover", position, token);
    return hover
      ? {
          range: editorRange(hover.range),
          contents: [
            {
              value:
                hover.contents.kind === "plaintext"
                  ? hover.contents.value.replace(
                      /[\\`*_{}\[\]()#+.!|>\-]/g,
                      "\\$&",
                    )
                  : hover.contents.value,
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
    if (model !== editor.getModel()) return { suggestions: [] };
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
    if (model !== editor.getModel()) return [];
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
    if (model !== editor.getModel()) return [];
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
  if (!model || !ready || queue.busy) return;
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
  if (!model) return;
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
let blurredLocation;
editor.onDidBlurEditorText(() => {
  if (!changingDocument) blurredLocation = navigationLocation();
});
editor.onDidFocusEditorText(() => {
  if (changingDocument || !blurredLocation || !navigation) return;
  const origin = blurredLocation;
  blurredLocation = null;
  const current = navigationLocation();
  if (origin.id !== current.id || navigation.isCurrent(current)) return;
  if (JSON.stringify(origin) === JSON.stringify(current)) return;

  // Monaco's native quick navigation previews locations before returning focus.
  navigation.capture(origin);
  navigation.push();
  persist();
});

function updateCursor(position) {
  $("cursor-position").textContent = position
    ? `Ln ${position.lineNumber}, Col ${position.column}`
    : "No file";
}

function syncSource() {
  if (model) workspace.update(model.getValue(), editor.saveViewState());
}

function projectURI(project, name = "") {
  return monaco.Uri.file(`/projects/${project.id}/${name}`);
}

function documentURI(doc) {
  return doc.projectId
    ? projectURI(workspace.projects[doc.projectId], doc.filename)
    : monaco.Uri.file(`/documents/${doc.id}/${doc.filename}`);
}

function documentModel(doc) {
  if (!models.has(doc.id))
    models.set(
      doc.id,
      monaco.editor.createModel(
        workspace.source(doc.id),
        "ccgo",
        documentURI(doc),
      ),
    );
  return models.get(doc.id);
}

function renderFiles() {
  const select = $("example-select");
  select.replaceChildren();
  const group = (label, options) => {
    const node = document.createElement("optgroup");
    node.label = label;
    for (const [value, title] of options) {
      const option = document.createElement("option");
      option.value = value;
      option.textContent = title;
      node.append(option);
    }
    select.append(node);
  };
  if (project) {
    group(
      "Project files",
      Object.keys(project.files)
        .filter((name) => name.endsWith(".ccgo"))
        .sort()
        .map((name) => [`project:${name}`, name]),
    );
    if (workspace.lastLoose)
      group("Draft", [
        ["draft", workspace.documents[workspace.lastLoose].filename],
      ]);
  }
  const loose = Object.values(workspace.documents).filter(
    (doc) => !doc.projectId,
  );
  group(
    "Files",
    loose.map((doc) => [`doc:${doc.id}`, doc.filename]),
  );
  group(
    "Examples",
    Object.entries(examples).map(([key, example]) => [key, example.title]),
  );
  select.value = activeFile
    ? `project:${activeFile}`
    : currentExample || (workspace.active ? `doc:${workspace.active}` : "");
  fileNavigation.render(workspace);
}

function useModel(doc, selection) {
  clearTimeout(checkTimer);
  clearTimeout(inspectTimer);
  clearTimeout(saveTimer);
  project = workspace.project;
  activeFile = doc?.projectId ? doc.filename : null;
  currentExample = doc?.example ?? "";
  model = doc ? documentModel(doc) : null;
  uri = model?.uri;
  filename = doc?.filename ?? "";
  $("filename").textContent = filename || "No file open";
  editor.setModel(model);
  editor.updateOptions({
    wordWrap: examples[currentExample]?.wordWrap ?? "off",
  });
  if (doc?.view) editor.restoreViewState(doc.view);
  else if (model)
    editor.setPosition(model.getPositionAt(startOffset(model.getValue())));
  if (selection && model) applySelection(selection);
  $("download-button").disabled = !model;
  $("commands-button").disabled = !model;
  updateCursor(editor.getPosition());
  renderFiles();
}

function applySelection(selection) {
  editor.setSelection(new monaco.Selection(...selection));
  editor.revealPositionInCenterIfOutsideViewport(editor.getPosition());
}

function navigationLocation() {
  syncSource();
  const selection = editor.getSelection();
  return {
    id: workspace.active,
    selection: selection
      ? [
          selection.selectionStartLineNumber,
          selection.selectionStartColumn,
          selection.positionLineNumber,
          selection.positionColumn,
        ]
      : null,
  };
}

function restoreNavigation(location) {
  if (location.id && !workspace.documents[location.id]) return;
  activateDocument(location.id, location.selection, false);
}

function activateDocument(id, selection, record = true) {
  if (id && !workspace.documents[id]) return false;
  changingDocument = true;
  blurredLocation = null;
  if (record) navigation?.capture();
  syncSource();
  loadRequest++;
  if (id) workspace.open(id);
  else workspace.active = null;
  const previous = model;
  useModel(workspace.document, selection);
  if (previous !== model) restartService();
  else {
    if (ready) queue.flush();
    inspect();
  }
  if (record) navigation?.push();
  if (model) editor.focus();
  changingDocument = false;
  persist();
  return true;
}

function closeTab(id) {
  const active = workspace.active;
  syncSource();
  workspace.close(id);
  const next = workspace.active;
  workspace.active = active;
  if (active === id) activateDocument(next);
  else {
    renderFiles();
    persist();
  }
}

function restartService() {
  serviceStarted = startService();
  return serviceStarted;
}

function selectProjectFile(name) {
  if (!Object.hasOwn(project?.files ?? {}, name)) return false;
  return activateDocument(workspace.projectDocument(project.id, name));
}

function openLocation(location) {
  if (
    model &&
    location.uri === uri.toString() &&
    queue?.checked !== model.getVersionId()
  )
    return false;
  const doc = Object.values(workspace.documents).find(
    (doc) => documentURI(doc).toString() === location.uri,
  );
  if (!doc) return false;
  const { start, end } = location.range;
  return activateDocument(doc.id, [
    end.line + 1,
    end.character + 1,
    start.line + 1,
    start.character + 1,
  ]);
}

monaco.editor.registerEditorOpener({
  openCodeEditor: (source, resource, selection) => {
    const doc = Object.values(workspace.documents).find(
      (doc) => documentURI(doc).toString() === resource.toString(),
    );
    if (!doc) return false;
    const target = !selection
      ? undefined
      : "startLineNumber" in selection
        ? [
            selection.endLineNumber,
            selection.endColumn,
            selection.startLineNumber,
            selection.startColumn,
          ]
        : [
            selection.lineNumber,
            selection.column,
            selection.lineNumber,
            selection.column,
          ];
    activateDocument(doc.id, target);
    editor.focus();
    return true;
  },
});

function replaceSource(source, name = "program.ccgo", example = "") {
  const id = workspace.addLoose(
    name,
    source,
    example,
    example ? `example:${example}` : undefined,
  );
  activateDocument(id);
  editor.focus();
}

async function loadProject(files, entry, ticket) {
  // Validate the folder before replacing any active project or draft.
  await serviceStarted;
  if (ticket !== loadRequest) return;
  if (!ready)
    throw new Error("Restart the language service before opening a project.");
  const config = await client.request("ccgo/setWorkspace", {
    files,
    rootUri: projectRoot,
    validateOnly: true,
  });
  if (ticket !== loadRequest) return;
  const added = workspace.addProject(files, config.module);
  const name = config.files.includes(entry)
    ? entry
    : config.files.includes("main.ccgo")
      ? "main.ccgo"
      : config.files[0];
  activateDocument(workspace.projectDocument(added.id, name));
}

$("example-select").onchange = async () => {
  const ticket = ++loadRequest;
  const key = $("example-select").value;
  if (key.startsWith("project:")) return selectProjectFile(key.slice(8));
  if (key.startsWith("doc:")) return activateDocument(key.slice(4));
  if (key === "draft") return activateDocument(workspace.lastLoose);
  const example = examples[key];
  if (example.files) {
    try {
      await loadProject({ ...example.files }, example.filename, ticket);
    } catch (error) {
      if (ticket === loadRequest) {
        $("save-status").textContent = error.message;
        renderFiles();
      }
    }
  } else replaceSource(example.source, example.filename || `${key}.ccgo`, key);
};
$("open-button").onclick = () => $("file-input").click();
$("new-button").onclick = () => {
  loadRequest++;
  $("new-filename").value = suggestFilename(project?.files ?? {});
  $("new-file-error").textContent = "";
  $("new-file-context").textContent = project
    ? "Add a file to your current project. Use / for a subdirectory."
    : "Start your own project in this browser.";
  $("new-file-dialog").showModal();
  $("new-filename").select();
};
$("cancel-new-file").onclick = () => $("new-file-dialog").close();
$("new-file-form").onsubmit = (event) => {
  event.preventDefault();
  try {
    syncSource();
    const files = project?.files ?? { "ccgo.mod": "module playground\n" };
    const { name, source } = newSourceFile(files, $("new-filename").value);
    const target = project ?? workspace.addProject(files, "playground");
    target.files[name] = source;
    activateDocument(workspace.projectDocument(target.id, name), [3, 1, 3, 1]);
    $("new-file-dialog").close();
    editor.focus();
    persist();
  } catch (error) {
    $("new-file-error").textContent = error.message;
  }
};
$("project-button").onclick = () => $("project-input").click();
$("project-input").onchange = async () => {
  const ticket = ++loadRequest;
  try {
    if ($("project-input").files.length)
      await loadProject(
        await readProject($("project-input").files),
        undefined,
        ticket,
      );
  } catch (error) {
    if (ticket === loadRequest) $("save-status").textContent = error.message;
  } finally {
    $("project-input").value = "";
  }
};
$("file-input").onchange = async () => {
  const files = [...$("file-input").files];
  if (!files.length) return;
  const ticket = ++loadRequest;
  if (files.some((file) => file.size > 8 * 1024 * 1024)) {
    $("save-status").textContent = "File exceeds the 8 MiB limit";
    return;
  }
  const sources = await Promise.all(files.map((file) => file.text()));
  if (ticket === loadRequest) {
    const ids = files.map((file, i) =>
      workspace.addLoose(file.name, sources[i]),
    );
    workspace.tabs.push(...ids);
    activateDocument(ids[0]);
  }
  $("file-input").value = "";
};
$("download-button").onclick = () => {
  if (!model) return;
  const url = URL.createObjectURL(
    new Blob([model.getValue()], { type: "text/plain;charset=utf-8" }),
  );
  const link = document.createElement("a");
  link.href = url;
  link.download = filename.split("/").at(-1);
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
$("retry-button").onclick = restartService;

const splitter = $("splitter");
function resize(width) {
  const explorerWidth = $("explorer").hidden
    ? 0
    : $("explorer").getBoundingClientRect().width;
  const clamped = Math.max(
    300,
    Math.min(window.innerWidth - explorerWidth - 325, width),
  );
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
function setExplorer(open) {
  $("explorer").hidden = !open;
  $("explorer-button").setAttribute("aria-expanded", String(open));
  document.body.dataset.explorer = String(open);
  try {
    localStorage.setItem("ccgo.explorer", JSON.stringify(open));
  } catch {}
}
$("explorer-button").onclick = () => setExplorer($("explorer").hidden);
$("explorer-new-button").onclick = () => $("new-button").click();
$("back-button").onclick = () => navigation.back();
$("forward-button").onclick = () => navigation.forward();
editor.addAction({
  id: "ccgo.navigateBack",
  label: "ccgo: Navigate back",
  keybindings: [
    monaco.KeyMod.Alt | monaco.KeyCode.LeftArrow,
    monaco.KeyMod.WinCtrl | monaco.KeyCode.Minus,
  ],
  run: () => {
    if (!$("back-button").disabled) navigation.back();
  },
});
editor.addAction({
  id: "ccgo.navigateForward",
  label: "ccgo: Navigate forward",
  keybindings: [
    monaco.KeyMod.Alt | monaco.KeyCode.RightArrow,
    monaco.KeyMod.WinCtrl | monaco.KeyMod.Shift | monaco.KeyCode.Minus,
  ],
  run: () => {
    if (!$("forward-button").disabled) navigation.forward();
  },
});
window.addEventListener("beforeunload", () => {
  navigation.capture();
  persist();
});
restartService();
