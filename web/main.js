import { monaco } from "./monaco.js";
import { LanguageClient } from "./client.js";
import { LeanClient, ensureLeanIsolation } from "./lean-client.js";
import { leanConfiguration, sourceLanguage } from "./languages.mjs";
import "./lean-language.js";
import { ContextView } from "./context.js";
import { EvaluationView } from "./evaluation.js";
import { ExampleUpdate } from "./example-update.js";
import { Workspace } from "./workspace.mjs";
import { Navigation, locationFragment, resolveFragment } from "./navigation.mjs";
import { FileNavigation } from "./files.js";
import { workspaceTree, treeFolders, documentNode, documentModule, folderEntries, createTreeFile, createTreeFolder, removeTreeFolder } from "./tree.mjs";
import { zipArchive, downloadBlob } from "./zip.mjs";
import { defaultExample, examples, retiredExamples } from "./examples.js";
import { editorRange, protocolPosition, RevisionQueue } from "./protocol.mjs";
import {
  projectRoot,
  readProject,
  suggestFilename,
  sourceFilename,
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
await workspace.updateExamples(examples, retiredExamples);

// Move tabs for former Advent helpers to the December 1 lesson.
const advent = workspace.projects["example:advent"];
if (advent) {
  for (const helper of ["arithmetic.ccgo", "parity/parity.ccgo"]) {
    if (!Object.hasOwn(advent.files, helper)) continue;
    const old = workspace.projectDocument(advent.id, helper);
    workspace.aliases[old] = workspace.projectDocument(advent.id, "dec-1.ccgo");
    delete workspace.documents[old];
    delete advent.files[helper];
  }
}
workspace.addExamples(examples);
const requestedLink = resolveFragment(workspace, window.location.hash);
const historyLocation = requestedLink.location ?? history.state?.ccgo?.location;
if (
  historyLocation?.id &&
  workspace.documents[workspace.documentID(historyLocation.id)]
)
  workspace.open(historyLocation.id);
let project = documentModule(workspace, workspace.active);
let activeFile = project?.filename ?? null;
let currentExample = documentExample(workspace.document);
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
let checkTimer, inspectTimer, saveTimer, cursorTimer;
let diagnostics = [];
let overviewLines = new Map();
let checkedRanges = [];
let checkedLines = [];

let model = workspace.document ? documentModel(workspace.document) : null;
let uri = model?.uri;
$("editor").replaceChildren();
const editor = monaco.editor.create($("editor"), {
  model,
  theme: dark ? "ccgo-dark" : "ccgo-light",
  ariaLabel: model?.getLanguageId() === "lean" ? "Lean 4 source editor" : "ccgo source editor",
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
  glyphMargin: false,
  overviewRulerLanes: 1,
  lineDecorationsWidth: 18,
  folding: true,
  showFoldingControls: "mouseover",
  bracketPairColorization: { enabled: true },
  quickSuggestions: { other: true, comments: false, strings: false },
  suggest: { showWords: false },
  fixedOverflowWidgets: true,
  wordBasedSuggestions: "off",
  wordWrap: examples[currentExample]?.wordWrap ?? "off",
  stickyScroll: { enabled: false },
  cursorSmoothCaretAnimation: "off",
  overviewRulerBorder: false,
});
const goalDecorations = editor.createDecorationsCollection();
const overviewDecorations = editor.createDecorationsCollection();
const checkedDecorations = editor.createDecorationsCollection();
const runDecorations = editor.createDecorationsCollection();
const evaluationView = new EvaluationView(editor);
let evaluationJob = null;
let hoveredEvaluation = null;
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
  readStorage("ccgo.tree.v1", {}),
  (state) => {
    try {
      localStorage.setItem("ccgo.tree.v1", JSON.stringify(state));
    } catch {}
  },
  $("tabs-scrollbar"),
  updateFileActions,
);

const exampleUpdate = new ExampleUpdate(workspace, editor, applyExampleUpdate);
$("compare-example-button").onclick = () => {
  syncSource();
  exampleUpdate.open(workspace.active);
};
renderFiles();
$("filename").textContent = filename || "No file open";
$("language-name").textContent = model?.getLanguageId() === "lean" ? "Lean 4" : "ccgo";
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
if (
  workspace.documentID(historyLocation?.id) === workspace.active &&
  historyLocation?.selection
)
  applySelection(historyLocation.selection);
updateCursor(editor.getPosition());
navigation = new Navigation(
  navigationLocation,
  restoreNavigation,
  (back, forward) => {
    $("back-button").disabled = !back;
    $("forward-button").disabled = !forward;
  },
  {
    format: (location) => locationFragment(workspace, location),
    resolve: (fragment) => resolveFragment(workspace, fragment),
    invalid: showLinkError,
  },
);
showLinkError(requestedLink.error);
setExplorer(readStorage("ccgo.explorer", window.innerWidth > 720));

function showLinkError(message) {
  $("link-message").textContent = message || "";
  $("link-banner").hidden = !message;
}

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
    return true;
  } catch {
    $("save-status").textContent = "Draft not saved · use Download";
    return false;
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
  $("evaluate-button").disabled = true;
  runDecorations.clear();
  hoveredEvaluation = null;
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
    overviewDecorations.clear();
    overviewLines.clear();
    checkedRanges = [];
    checkedLines = [];
    checkedDecorations.clear();
    if (model) monaco.editor.setModelMarkers(model, "ccgo", []);
  }
  $("complete-button").disabled = true;
  setGoalNavigation(false);
  if (document.body.dataset.service !== "error")
    status("checking", ready ? "Checking…" : "Starting language service…");
}

function fatal(error) {
  ready = false;
  setGoalNavigation(false);
  checkedRanges = [];
  checkedLines = [];
  checkedDecorations.clear();
  client?.dispose();
  document.body.dataset.service = "error";
  $("evaluate-button").disabled = true;
  if (evaluationJob)
    finishEvaluation({
      error: "The language service stopped. Restart it to evaluate this term.",
    });
  $("error-banner").hidden = false;
  $("error-message").textContent = error.message;
  $("expected-type").textContent = "Unavailable";
  $("selection-status").textContent = "Service stopped";
  $("type-caption").textContent =
    "Your draft is still editable and can be downloaded.";
  inspectorPane.setAttribute("aria-busy", "false");
  status("error", "Language service unavailable");
}

async function startService() {
  project = documentModule(workspace, workspace.active);
  activeFile = project?.filename ?? null;

  // A replaced worker must never update the current editor session.
  const session = ++generation;
  client?.dispose();
  ready = false;
  document.body.dataset.service = "loading";
  $("error-banner").hidden = true;
  pending();
  const lean = model?.getLanguageId() === "lean";
  if (lean) {
    try {
      status("checking", "Preparing Lean 4…");
      if (!await ensureLeanIsolation(persist, () => session === generation)) return;
      if (session !== generation) return;
    } catch (error) { if (session === generation) fatal(error); return; }
  }
  queue = new RevisionQueue((method, { version, text }) => {
    if (method === "textDocument/didOpen")
      client.notify(method, {
        textDocument: {
          uri: uri.toString(),
          languageId: lean ? "lean" : "ccgo",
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
  if (model && !isModuleFile()) queue.update(model.getVersionId(), model.getValue());
  const Client = lean ? LeanClient : LanguageClient;
  client = new Client(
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
      executeEvaluation();
    },
    (error) => {
      if (session === generation) fatal(error);
    },
    message => { if (session === generation) status("checking", message); },
  );
  try {
    await client.start();
    if (session !== generation) return;
    if (activeFile && !isModuleFile()) {
      await client.request("ccgo/setWorkspace", {
        files: project.files,
        rootUri: projectURI(project).toString(),
      });
      if (session !== generation) return;
    }
    ready = true;
    document.body.dataset.service = "ready";
    if (isModuleFile()) { await inspectModule(); return; }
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

async function request(method, position, token, fallback = null, extra = {}) {
  if (!model || !ready || queue.checked !== model.getVersionId())
    return fallback;
  try {
    return await client.request(
      method,
      { ...queryParams(position), ...extra },
      token,
    );
  } catch (error) {
    if (error.code !== -32800 && error.code !== -32801) fatal(error);
    return fallback;
  }
}

async function inspect() {
  if (!model || isModuleFile()) return;
  // Cursor movement can make a result obsolete without changing the source.
  const ticket = ++cursorRequest;
  const version = model.getVersionId();
  const value = await request(
    "ccgo/inspect",
    editor.getPosition(),
    undefined,
    null,
    { range: selectionRange() },
  );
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

function selectionRange(selection = editor.getSelection()) {
  return selection && !selection.isEmpty()
    ? {
        start: {
          line: selection.startLineNumber - 1,
          character: selection.startColumn - 1,
        },
        end: {
          line: selection.endLineNumber - 1,
          character: selection.endColumn - 1,
        },
      }
    : null;
}

function evaluateTerm(
  position = editor.getPosition(),
  selection = editor.getSelection(),
) {
  if (!model || !position) return;
  if (evaluationJob) evaluationView.remove(evaluationJob.key);
  const selected = selectionRange(selection);
  const target = inspection?.evaluationTargets.findLast(
    ({ range }) =>
      range.start.line < position.lineNumber &&
      range.end.line >= position.lineNumber - 1,
  );
  const range = selected ??
    target?.range ?? {
      start: protocolPosition(position),
      end: protocolPosition(position),
    };
  const line =
    range.end.line > range.start.line && range.end.character === 0
      ? range.end.line
      : range.end.line + 1;
  evaluationJob = {
    document: model,
    version: model.getVersionId(),
    generation,
    position: protocolPosition(position),
    selection: selected,
    range,
    key: evaluationView.pending(line),
  };
  if (document.body.dataset.service === "error") {
    finishEvaluation({
      error: "Restart the language service to evaluate this term.",
    });
    return;
  }
  if (ready) queue.flush();
  executeEvaluation();
}

async function executeEvaluation() {
  const job = evaluationJob;
  if (!job || job.sent || !ready || queue.checked !== job.version) return;
  job.sent = true;
  try {
    const result = await client.request("ccgo/evaluate", {
      textDocument: { uri: job.document.uri.toString() },
      version: job.version,
      position: job.position,
      range: job.selection,
    });
    if (
      job !== evaluationJob ||
      model !== job.document ||
      model.getVersionId() !== job.version ||
      generation !== job.generation
    )
      return;
    finishEvaluation(result);
  } catch (error) {
    if (job === evaluationJob) finishEvaluation({ error: error.message });
  }
}

function finishEvaluation(result) {
  const job = evaluationJob;
  if (!job) return;
  evaluationJob = null;
  evaluationView.finish(job.key, {
    range: result.range ?? job.range,
    values: result.values ?? [],
    error: result.error,
    command: result.command,
  });
}

editor.addAction({
  id: "ccgo.evaluate",
  label: "ccgo: Evaluate selected expression or current term",
  keybindings: [monaco.KeyMod.Shift | monaco.KeyCode.Enter],
  run: () => evaluateTerm(),
});
editor.onDidChangeModel(() => {
  evaluationJob = null;
  hoveredEvaluation = null;
  runDecorations.clear();
});
editor.onMouseMove(({ target }) => {
  const line = target.position?.lineNumber;
  const candidate =
    ready &&
    model &&
    queue.checked === model.getVersionId() &&
    !overviewLines.has(line)
      ? inspection?.evaluationTargets.findLast(
          ({ range, evaluable }) =>
            evaluable && range.start.line < line && range.end.line >= line - 1,
        )
      : null;
  if (!candidate) {
    hoveredEvaluation = null;
    runDecorations.clear();
    return;
  }
  hoveredEvaluation = {
    line,
    position: {
      lineNumber: candidate.range.start.line + 1,
      column: candidate.range.start.character + 1,
    },
  };
  runDecorations.set([
    {
      range: new monaco.Range(line, 1, line, 1),
      options: {
        linesDecorationsClassName: "ccgo-run-glyph",
        linesDecorationsTooltip: "Evaluate current term (Shift+Enter)",
      },
    },
  ]);
});
editor.onMouseLeave(() => {
  hoveredEvaluation = null;
  runDecorations.clear();
});
editor.onMouseDown(({ event, target }) => {
  if (
    !event.leftButton ||
    !ready ||
    !model ||
    queue.checked !== model.getVersionId() ||
    target.type !== monaco.editor.MouseTargetType.GUTTER_LINE_DECORATIONS
  )
    return;
  const line = target.position?.lineNumber;
  const goal = overviewLines.get(line)?.goalTarget;
  if (goal) openLocation(goal);
  else if (hoveredEvaluation?.line === line)
    evaluateTerm(hoveredEvaluation.position, null);
});

function empty(text) {
  const node = document.createElement("p");
  node.className = "empty-state";
  node.textContent = text;
  return node;
}

function focusRange(range) {
  if (uri) openLocation({ uri: uri.toString(), range });
}

function setGoalNavigation(enabled) {
  $("previous-goal-button").disabled = !enabled || !goalDestination(-1);
  $("next-goal-button").disabled = !enabled || !goalDestination(1);
}

function goalTargets() {
  if (!inspection) return [];

  // Deduplicate dependency goals already present in the current file.
  const targets = new Map();
  const add = (range, target) => {
    const key = JSON.stringify([
      monaco.Uri.parse(target.uri).toString(),
      target.range,
    ]);
    if (!targets.has(key)) targets.set(key, { range, target });
  };
  for (const goal of inspection.goals)
    add(goal.range, { uri: inspection.uri, range: goal.range });
  for (const diagnostic of diagnostics) {
    if (!incompleteDependency(diagnostic)) continue;
    const origin = diagnostic.relatedInformation.find(
      (related) => related.code === "hole",
    );
    add(diagnostic.range, origin.location);
  }
  return [...targets.values()].sort(
    (a, b) =>
      a.range.start.line - b.range.start.line ||
      a.range.start.character - b.range.start.character,
  );
}

function goalDestination(direction) {
  if (!model || !ready || queue?.checked !== model.getVersionId()) return;
  const targets = goalTargets();
  const offset = model.getOffsetAt(editor.getPosition());
  const position = ({ range }) =>
    model.getOffsetAt({
      lineNumber: range.start.line + 1,
      column: range.start.character + 1,
    });
  return direction < 0
    ? targets.findLast((goal) => position(goal) < offset)
    : targets.find((goal) => position(goal) > offset);
}

function jumpGoal(direction) {
  const destination = goalDestination(direction);
  if (destination) openLocation(destination.target);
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
  evaluationView.outputs(`${generation}:${value.version}`, value.outputs);
  $("evaluate-button").disabled = !value.evaluable;
  displayedInspectionURI = value.uri;
  checkedRanges = value.checkedRanges;
  checkedLines = value.checkedLines;
  renderChecked();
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
    ? value.language === "lean" ? "Replace this Lean placeholder with a proof. Hypotheses are listed below." : "Replace this goal with a term of the expected type."
    : selected
      ? "Inferred in the visible context below."
      : "Select an expression or an open goal to inspect it.";
  $("complete-button").hidden = !selected?.goal || value.language === "lean";
  $("complete-button").disabled = false;
  $("context-count").textContent = value.contextGroups.reduce(
    (sum, group) => sum + group.bindings.length,
    0,
  );
  contextView.render(uri.toString(), value.contextGroups);
  $("proof-state-section").hidden = !value.proofState;
  $("proof-state-heading").textContent = value.language === "lean" ? "Lean 4" : "Lean Go";
  if (value.proofState) {
    const proof = value.proofState;
    $("proof-state-phase").textContent = {
      input: "Before this step", output: "After this step", failed: "Step failed · unchanged", cursor: "At cursor",
    }[proof.phase];
    $("proof-state-list").replaceChildren(
      ...proof.goals.map((goal) => {
        const item = document.createElement("div");
        item.className = "proof-state-goal";
        const label = document.createElement("strong");
        label.textContent = goal.label || "goal";
        const content = document.createElement("pre");
        content.textContent = [...goal.context.filter((b) => b.local).map((b) => `${b.name} : ${b.type}`), `⊢ ${goal.expected}`].join("\n");
        item.append(label, content);
        return item;
      }),
    );
    if (!proof.goals.length) $("proof-state-list").append(empty(value.language === "lean" ? "No tactic goals at this cursor position." : "No remaining goals after this step."));
  }
  $("goal-count").textContent = value.goals.length;
  setGoalNavigation(true);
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
      (value.status === "checked" ? "Checked" : value.language === "lean" && value.warnings ? `${value.warnings} Lean warnings` : "Checking blocked"),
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
  renderOverview();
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
      source: model.getLanguageId() === "lean" ? "Lean 4" : "ccgo",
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

function renderOverview() {
  overviewLines = new Map();
  for (const diagnostic of diagnostics) {
    const error = diagnostic.severity === 1;
    if (
      !error &&
      diagnostic.code !== "hole" &&
      !incompleteDependency(diagnostic)
    )
      continue;
    const target = incompleteDependency(diagnostic)
      ? diagnostic.relatedInformation.find((related) => related.code === "hole")
          .location
      : { uri: uri.toString(), range: diagnostic.range };
    const { start, end } = diagnostic.range;
    const lastLine =
      end.line > start.line && end.character === 0 ? end.line - 1 : end.line;
    for (let line = start.line; line <= lastLine; line++) {
      let entry = overviewLines.get(line + 1);
      if (!entry) {
        entry = {
          kind: error ? "error" : "goal",
          target,
          messages: [],
        };
        overviewLines.set(line + 1, entry);
      }

      // Keep the goal clickable even when another term on its line has an error.
      if (!error) entry.goalTarget ??= target;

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
  overviewDecorations.set(
    [...overviewLines].map(([line, entry]) => ({
      range: new monaco.Range(line, 1, line, 1),
      options: {
        linesDecorationsClassName: entry.goalTarget ? "ccgo-goal-glyph" : undefined,
        linesDecorationsTooltip: entry.goalTarget
          ? `Open ? goal · ${sourceName(entry.goalTarget.uri)}:${entry.goalTarget.range.start.line + 1}`
          : undefined,
        overviewRuler: {
          position: monaco.editor.OverviewRulerLane.Full,
          color: {
            id: `editorOverviewRuler.${entry.kind === "goal" ? "warning" : "error"}Foreground`,
          },
        },
        stickiness:
          monaco.editor.TrackedRangeStickiness.NeverGrowsWhenTypingAtEdges,
      },
    })),
  );
  renderChecked();
}

function renderChecked() {
  if (!model) return checkedDecorations.clear();
  const wholeLines = new Set(
    checkedLines.filter((line) => !overviewLines.has(line + 1)),
  );
  const options = {
    hoverMessage: {
      value:
        "Fully checked in the current context: no open goals or unchecked dependencies in this region.",
    },
    stickiness:
      monaco.editor.TrackedRangeStickiness.NeverGrowsWhenTypingAtEdges,
  };
  const marks = [];

  // Partially checked lines highlight only their completed terms.
  for (const { start, end } of checkedRanges) {
    for (let line = start.line; line <= end.line; line++) {
      if (wholeLines.has(line)) continue;
      const first = line === start.line ? start.character + 1 : 1;
      const last =
        line === end.line
          ? end.character + 1
          : model.getLineMaxColumn(line + 1);
      if (last <= first) continue;
      marks.push({
        range: new monaco.Range(line + 1, first, line + 1, last),
        options: { ...options, inlineClassName: "ccgo-checked" },
      });
    }
  }
  for (const line of wholeLines) {
    marks.push({
      range: new monaco.Range(line + 1, 1, line + 1, 1),
      options: {
        ...options,
        isWholeLine: true,
        className: "ccgo-checked-line",
      },
    });
  }
  checkedDecorations.set(marks);
}

function overviewEntry(event) {
  if (!model) return;
  const ruler = editor.getLayoutInfo().overviewRuler;
  const bounds = editor.getDomNode().getBoundingClientRect();
  const left = bounds.right - ruler.right - ruler.width;
  const { clientX, clientY } = event;
  if (clientX < left || clientX > left + ruler.width) return;
  const y = clientY - bounds.top - ruler.top;
  if (y < 0 || y > ruler.height) return;
  const scale = ruler.height / editor.getScrollHeight();
  const lineHeight = editor.getOption(monaco.editor.EditorOption.lineHeight);
  let nearest = null,
    distance = Infinity;
  for (const [line, entry] of overviewLines) {
    const center = (editor.getTopForLineNumber(line) + lineHeight / 2) * scale;
    const delta = Math.abs(y - center);
    if (delta < distance) {
      distance = delta;
      nearest = entry;
    }
  }
  return distance <= Math.max(6, (lineHeight * scale) / 2) ? nearest : null;
}

// Capture marker clicks before native scrollbar dragging consumes their events.
const editorElement = $("editor");
editorElement.addEventListener(
  "pointermove",
  (event) => {
    const entry = overviewEntry(event);
    if (entry === undefined || !(event.target instanceof HTMLElement)) return;
    event.target.title = entry
      ? entry.messages.join("\n") +
        "\nClick to open this " +
        (entry.kind === "goal" ? "proof goal." : "error.")
      : "";
    event.target.style.cursor = entry ? "pointer" : "";
  },
  true,
);
editorElement.addEventListener(
  "pointerdown",
  (event) => {
    if (event.button !== 0) return;
    const entry = overviewEntry(event);
    if (!entry) return;
    event.preventDefault();
    event.stopPropagation();
    openLocation(entry.target);
  },
  true,
);

for (const language of ["ccgo", "lean"]) monaco.languages.registerHoverProvider(language, {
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
for (const language of ["ccgo", "lean"]) monaco.languages.registerCompletionItemProvider(language, {
  triggerCharacters: language === "lean" ? ["."] : ["?"],
  provideCompletionItems: async (model, position, context, token) => {
    if (model !== editor.getModel()) return { suggestions: [] };
    const items = await request("textDocument/completion", position, token, []);
    const kinds = {
      1: "Text", 2: "Method", 3: "Function", 4: "Constructor", 5: "Field",
      6: "Variable", 7: "Class", 8: "Interface", 9: "Module", 10: "Property",
      11: "Unit", 12: "Value", 13: "Enum", 14: "Keyword", 15: "Snippet",
      16: "Color", 17: "File", 18: "Reference", 19: "Folder", 20: "EnumMember",
      21: "Constant", 22: "Struct", 23: "Event", 24: "Operator", 25: "TypeParameter",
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
for (const language of ["ccgo", "lean"]) monaco.languages.registerDefinitionProvider(language, {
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

editor.addAction({
  id: "ccgo.previousGoal",
  label: "ccgo: Previous open goal",
  run: () => $("previous-goal-button").click(),
});
editor.addAction({
  id: "ccgo.nextGoal",
  label: "ccgo: Next open goal",
  run: () => $("next-goal-button").click(),
});
editor.onDidChangeModelContent(({ changes }) => {
  evaluationJob = null;
  if (!model) return;
  syncSource();
  fileNavigation.updateExampleMarkers(workspace);
  renderExampleNotice();
  clearTimeout(saveTimer);
  saveTimer = setTimeout(persist, 350);
  if (isModuleFile()) {
    clearTimeout(checkTimer);
    checkTimer = setTimeout(inspectModule, 170);
    return;
  }

  // Revoke the enclosing verified region and its suffix, keeping earlier proofs.
  const editLine = changes.reduce(
    (first, change) => Math.min(first, change.range.startLineNumber - 1),
    Infinity,
  );
  const enclosing = checkedRanges.find(
    (range) => range.start.line <= editLine && range.end.line >= editLine,
  );
  const firstLine = enclosing ? enclosing.start.line : editLine;
  checkedRanges = checkedRanges.filter((range) => range.end.line < firstLine);
  checkedLines = checkedLines.filter((line) => line < firstLine);
  renderChecked();
  queue?.update(model.getVersionId(), model.getValue());
  pending();
  clearTimeout(checkTimer);
  checkTimer = setTimeout(() => {
    if (ready) queue.flush();
  }, 170);
});
editor.onDidChangeCursorPosition(({ position }) => {
  updateCursor(position);
  setGoalNavigation(true);
});
editor.onDidChangeCursorSelection(() => {
  $("evaluate-button").disabled = true;
  cursorRequest++;
  clearTimeout(inspectTimer);
  inspectTimer = setTimeout(inspect, 70);

  if (changingDocument || blurredLocation || !navigation) return;
  clearTimeout(cursorTimer);
  cursorTimer = setTimeout(() => {
    showLinkError(null);
    navigation.capture();
  }, 500);
});
let blurredLocation;
editor.onDidBlurEditorText(() => {
  clearTimeout(cursorTimer);
  if (!changingDocument) {
    navigation?.capture();
    blurredLocation = navigationLocation();
    persist();
  }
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
  if (model) {
    workspace.update(model.getValue(), editor.saveViewState());
    if (project && activeFile) project.files[activeFile] = model.getValue();
  }
}

function projectURI(project, name = "") {
  return monaco.Uri.file(`/workspace/${project.path ? project.path + "/" : ""}${name}`);
}

function documentURI(doc) {
  return monaco.Uri.file(`/workspace/${documentNode(workspaceTree(workspace), doc.id).path}`);
}

function documentExample(doc) {
  return doc?.example || workspace.projects[doc?.projectId]?.example || "";
}

function isModuleFile(doc = workspace.document) {
  return doc?.filename.endsWith(".mod") || !!doc && leanConfiguration(doc.filename);
}

async function inspectModule() {
  if (!ready || !model || !isModuleFile()) return;
  const current = model, version = model.getVersionId(), session = generation;
  let message, failed = false;
  try {
    if (leanConfiguration(workspace.document.filename)) {
      message = "Lean project configuration is preserved when downloading this folder. The browser uses its pinned Lean runtime; Lake builds and dependency downloads are not run here.";
    } else {
      const files = { ...project?.files, "ccgo.mod": model.getValue() };
      const config = await client.request("ccgo/setWorkspace", { files, validateOnly: true });
      message = `Module ${config.module}. Its name is the prefix used by imports. Dependencies are not declared here yet.`;
    }
  } catch (error) {
    message = error.message;
    failed = true;
  }
  if (current !== model || version !== model.getVersionId() || session !== generation) return;
  pending();
  diagnostics = [];
  inspectorPane.setAttribute("aria-busy", "false");
  $("expected-type").textContent = leanConfiguration(workspace.document.filename) ? "Lean project configuration" : "Module configuration";
  $("selection-status").textContent = failed ? "Invalid module" : "Module file";
  $("type-caption").textContent = message;
  $("context-list").replaceChildren(empty(leanConfiguration(workspace.document.filename) ? "Configuration files have no local proof context." : "A ccgo.mod file names its containing module."));
  $("context-count").textContent = "0";
  $("goal-count").textContent = "0";
  $("problem-count").textContent = failed ? "1" : "0";
  $("goal-list").replaceChildren(empty("Module files have no proof goals."));
  $("problem-list").replaceChildren(empty(failed ? message : "No module errors."));
  monaco.editor.setModelMarkers(model, "ccgo", failed ? [{
    severity: monaco.MarkerSeverity.Error, message,
    startLineNumber: 1, startColumn: 1, endLineNumber: 1, endColumn: model.getLineMaxColumn(1),
  }] : []);
  status(failed ? "error" : "ready", failed ? "Invalid module" : "Module configuration");
}

function documentModel(doc) {
  if (!models.has(doc.id))
    models.set(
      doc.id,
      monaco.editor.createModel(
        workspace.source(doc.id),
        sourceLanguage(doc.filename),
        documentURI(doc),
      ),
    );
  return models.get(doc.id);
}

function renderFiles() {
  fileNavigation.render(workspace);
  renderExampleNotice();
}

function updateFileActions(item) {
  const folder = !!item.children, path = "/" + item.path;
  $("explorer-selection").textContent = `${folder ? "Folder" : "File"}: ${path}`;
  $("explorer-selection").title = path;
  $("workspace-root-button").setAttribute("aria-pressed", String(item.key === "workspace"));
  $("download-button").title = folder ? `Download folder as ZIP: ${path}` : `Download file: ${path}`;
  const deletable = !folder || (item.key !== "workspace" && !item.children.length);
  $("delete-file-button").disabled = !deletable;
  $("delete-file-button").title = deletable ? `Delete ${folder ? "empty folder" : "file"}: ${path}`
    : item.key === "workspace" ? "The root folder cannot be deleted" : "Only empty folders can be deleted";
  const destination = "/" + fileNavigation.selectedFolder.path;
  $("new-button").title = `New file in ${destination}`;
  $("new-folder-button").title = `New folder in ${destination}`;
}

function renderExampleNotice() {
  const state = workspace.exampleState();
  $("example-banner").hidden = !state?.changed;
  const message = !state?.changed ? "" : state.updated
    ? "This example has a newer original. Your current version is preserved."
    : "This example differs from the current original. Your changes are saved in this browser.";
  if ($("example-message").textContent !== message) $("example-message").textContent = message;
}

function applyExampleUpdate(id, source, keepCopy) {
  syncSource();
  const copy = workspace.applyExample(id, source, keepCopy);
  editor.pushUndoStop();
  editor.executeEdits("ccgo.updateExample", [{ range: model.getFullModelRange(), text: source }]);
  editor.pushUndoStop();
  if (copy) fileNavigation.reveal(workspace, workspace.documents[copy]);
  renderFiles();
  persist();
}

function useModel(doc, selection) {
  clearTimeout(checkTimer);
  clearTimeout(inspectTimer);
  clearTimeout(saveTimer);
  project = documentModule(workspace, doc?.id);
  activeFile = project?.filename ?? null;
  currentExample = documentExample(doc);
  model = doc ? documentModel(doc) : null;
  uri = model?.uri;
  filename = doc?.filename ?? "";
  $("filename").textContent = filename || "No file open";
  $("language-name").textContent = model?.getLanguageId() === "lean" ? "Lean 4" : "ccgo";
  editor.setModel(model);
  editor.updateOptions({
    wordWrap: examples[currentExample]?.wordWrap ?? "off",
    ariaLabel: model?.getLanguageId() === "lean" ? "Lean 4 source editor" : "ccgo source editor",
  });
  if (doc?.view) editor.restoreViewState(doc.view);
  else if (model)
    editor.setPosition(model.getPositionAt(startOffset(model.getValue())));
  if (selection && model) applySelection(selection);
  $("commands-button").disabled = !model;
  $("evaluate-button").disabled = true;
  updateCursor(editor.getPosition());
  fileNavigation.selectDocument(doc?.id);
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
  activateDocument(location.id, location.selection, false);
}

function activateDocument(id, selection, record = true) {
  id = workspace.documentID(id);
  if (id && !workspace.documents[id]) return false;
  clearTimeout(cursorTimer);
  showLinkError(null);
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

function openLocation(location) {
  const targetURI = monaco.Uri.parse(location.uri).toString();
  if (
    model &&
    targetURI === uri.toString() &&
    queue?.checked !== model.getVersionId()
  )
    return false;
  const doc = Object.values(workspace.documents).find(
    (doc) => documentURI(doc).toString() === targetURI,
  );
  if (!doc) return false;
  fileNavigation.reveal(workspace, doc);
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
    fileNavigation.reveal(workspace, doc);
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

async function loadProject(files, ticket, label) {
  if (Object.keys(files).some(name => name.endsWith(".lean"))) {
    if (ticket !== loadRequest) return;
    const added = workspace.addProject(files, label || "Lean project");
    const name = Object.hasOwn(files, "Main.lean") ? "Main.lean" : Object.keys(files).find(name => name.endsWith(".lean") && name !== "lakefile.lean") ?? Object.keys(files)[0];
    activateDocument(workspace.projectDocument(added.id, name));
    return;
  }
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
  if (!config.files?.length) throw new Error("The selected folder has no .ccgo source files.");
  const added = workspace.addProject(files, label || config.module);
  const name = config.files.includes("main.ccgo")
    ? "main.ccgo"
    : config.files[0];
  activateDocument(workspace.projectDocument(added.id, name));
}

$("open-button").onclick = () => $("file-input").click();
$("link-project-button").onclick = () => $("project-button").click();
$("link-dismiss-button").onclick = () => {
  showLinkError(null);
  navigation.capture();
};
let newFileFolders = [], newEntryKind = "file";
function updateNewFilePath() {
  const target = newFileFolders.find(folder => folder.key === $("new-file-folder").value);
  let name = $("new-filename").value.trim();
  if (name && newEntryKind === "file") {
    try { name = sourceFilename(name); } catch {}
  }
  if (name && newEntryKind === "folder") name += "/";
  $("new-file-path").textContent = "/" + (target?.path ? target.path + "/" : "") + name;
}
$("new-file-folder").onchange = updateNewFilePath;
$("new-filename").oninput = updateNewFilePath;
function openNewEntry(kind) {
  loadRequest++;
  newEntryKind = kind;
  const isFolder = kind === "folder", target = fileNavigation.selectedFolder;
  newFileFolders = treeFolders(workspaceTree(workspace));
  $("new-file-folder").replaceChildren(...newFileFolders.map(folder => new Option((folder.path || "/") + (folder.path ? "/" : ""), folder.key)));
  $("new-file-folder").value = target.key;
  const names = Object.fromEntries(target.children.map(item => [item.label, ""]));
  let name = "new-folder";
  for (let i = 2; Object.hasOwn(names, name); i++) name = `new-folder-${i}`;
  const suffix = model?.getLanguageId() === "lean" ? ".lean" : ".ccgo";
  $("new-filename").value = isFolder ? name : suggestFilename(names, suffix);
  $("new-filename").placeholder = isFolder ? "new-folder" : `untitled${suffix}`;
  $("new-file-heading").textContent = isFolder ? "New folder" : "New file";
  $("new-entry-label").textContent = isFolder ? "Folder name" : "Filename";
  $("create-entry-button").textContent = isFolder ? "Create folder" : "Create file";
  $("new-file-error").textContent = "";
  $("new-file-context").textContent = `Choose the parent folder. Use / in the ${isFolder ? "folder name" : "filename"} to create subfolders.${isFolder ? "" : " Use .ccgo or .lean to select the language."}`;
  updateNewFilePath();
  $("new-file-dialog").showModal();
  $("new-filename").select();
}
$("new-button").onclick = () => openNewEntry("file");
$("new-folder-button").onclick = () => openNewEntry("folder");
$("cancel-new-file").onclick = () => $("new-file-dialog").close();
$("new-file-form").onsubmit = event => {
  event.preventDefault();
  try {
    syncSource();
    const folder = newFileFolders.find(folder => folder.key === $("new-file-folder").value);
    const name = $("new-filename").value.trim();
    if (newEntryKind === "folder") {
      const key = createTreeFolder(workspace, folder, name), root = workspaceTree(workspace);
      fileNavigation.revealPath(root, treeFolders(root).find(item => item.key === key).path);
      renderFiles();
      $("new-file-dialog").close();
      fileNavigation.select(key, true);
    } else {
      const id = createTreeFile(workspace, folder, name);
      fileNavigation.reveal(workspace, workspace.documents[id]);
      activateDocument(id, [3, 1, 3, 1]);
      $("new-file-dialog").close();
      editor.focus();
    }
    persist();
  } catch (error) { $("new-file-error").textContent = error.message; }
};

function downloadFolder(folder) {
  try { downloadBlob(zipArchive(folderEntries(workspace, folder)), `${folder.label}.zip`); }
  catch (error) { $("save-status").textContent = error.message; }
}

function deleteFile(item) {
  if (!confirm(`Delete ${item.path}? This removes the file from this browser. Download it first if you need a copy.`)) return;
  syncSource();
  const active = workspace.active === item.id;
  if (active) { editor.setModel(null); model = null; }
  workspace.remove(item.id);
  const oldModel = models.get(item.id);
  models.delete(item.id);
  if (active) {
    activateDocument(workspace.active);
    if (!workspace.active) restartService();
  }
  else { renderFiles(); restartService(); persist(); }
  oldModel?.dispose();
}

$("project-button").onclick = () => $("project-input").click();
$("project-input").onchange = async () => {
  const ticket = ++loadRequest;
  try {
    if ($("project-input").files.length)
      await loadProject(await readProject($("project-input").files), ticket,
        $("project-input").files[0].webkitRelativePath.split("/")[0]);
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
    workspace.tabs = [...new Set([...workspace.tabs, ...ids])];
    activateDocument(ids[0]);
  }
  $("file-input").value = "";
};
$("download-button").onclick = () => {
  syncSource();
  const item = fileNavigation.selectedItem;
  if (item.children) downloadFolder(item);
  else downloadBlob(new Blob([workspace.source(item.id)], { type: "text/plain;charset=utf-8" }), item.label);
};
$("delete-file-button").onclick = () => {
  const item = fileNavigation.selectedItem;
  if (!item.children) deleteFile(item);
  else if (item.key !== "workspace" && !item.children.length && confirm(`Delete empty folder /${item.path}?`)) {
    const parent = treeFolders(fileNavigation.root).find(folder => folder.children.includes(item));
    removeTreeFolder(workspace, item);
    fileNavigation.select(parent.key);
    renderFiles();
    persist();
  }
};
$("workspace-root-button").onclick = () => fileNavigation.selectRoot();
$("theme-button").onclick = () => {
  dark = !dark;
  applyTheme();
};
$("commands-button").onclick = () => {
  editor.focus();
  editor.trigger("ccgo", "editor.action.quickCommand", null);
};
$("evaluate-button").onclick = () => {
  editor.focus();
  evaluateTerm();
};
$("complete-button").onclick = () => {
  editor.focus();
  editor.trigger("ccgo", "editor.action.triggerSuggest", {});
};
$("previous-goal-button").onclick = () => jumpGoal(-1);
$("next-goal-button").onclick = () => jumpGoal(1);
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

// A valid direct link opens an editor ready for immediate keyboard input.
if (requestedLink.location && model) editor.focus();
restartService();
