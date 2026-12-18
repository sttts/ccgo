// Results are view zones, never edits to source. Any edit invalidates cached
// outputs, including results in other files that may depend on the edit.
export class EvaluationView {
  constructor(editor) {
    this.editor = editor;
    this.documents = new Map();
    this.outputRevisions = new Map();
    this.zones = [];
    this.widgets = [];
    this.nextWidget = 0;
    this.dialog = document.getElementById("evaluation-dialog");
    document.getElementById("close-evaluation-dialog").onclick = () =>
      this.dialog.close();
    this.dialog.addEventListener(
      "keydown",
      (event) => {
        if (event.key === "Escape") {
          event.preventDefault();
          this.dialog.close();
        }
      },
      true,
    );
    this.dialog.addEventListener("close", () => {
      this.expandedEditor?.setModel(null);
      this.expandedModel?.dispose();
      this.expandedModel = null;
      this.editor.focus();
    });
    editor.onDidChangeModel(() => {
      if (this.dialog.open) this.dialog.close();
      for (const entries of this.documents.values())
        for (const [key, entry] of entries)
          if (entry.pending) entries.delete(key);
      this.render();
    });
    editor.onDidChangeModelContent(() => this.clear());
    editor.onDidLayoutChange(() => {
      for (const widget of this.widgets) editor.layoutOverlayWidget(widget);
    });
  }

  entries() {
    const uri = this.editor.getModel()?.uri.toString();
    if (!this.documents.has(uri)) this.documents.set(uri, new Map());
    return this.documents.get(uri);
  }

  pending(line) {
    const key = Symbol();
    const entries = this.entries();
    for (const [key, entry] of entries)
      if (entry.line === line) entries.delete(key);
    entries.set(key, { line, pending: true });
    this.render();
    return key;
  }

  finish(key, result) {
    const entries = this.entries();
    if (!entries.delete(key)) return;
    this.store(result);
    this.render();
  }

  store(result) {
    const { start, end } = result.range;
    const line =
      end.line > start.line && end.character === 0 ? end.line : end.line + 1;
    this.entries().set(
      `${start.line}:${start.character}:${end.line}:${end.character}`,
      { line, ...result },
    );
  }

  // Cursor movement retains dismissed results; a new revision refreshes commands.
  outputs(revision, results) {
    const uri = this.editor.getModel()?.uri.toString();
    if (this.outputRevisions.get(uri) === revision) return;
    this.outputRevisions.set(uri, revision);
    const entries = this.entries();
    let removed = false;
    for (const [key, entry] of entries) {
      if (!entry.command) continue;
      entries.delete(key);
      removed = true;
    }
    for (const result of results) this.store(result);
    if (removed || results.length) this.render();
  }

  clear() {
    if (this.dialog.open) this.dialog.close();
    this.documents.clear();
    this.outputRevisions.clear();
    this.render();
  }

  remove(key) {
    this.entries().delete(key);
    this.render();
  }

  expand(entry) {
    const language = this.editor.getModel().getLanguageId();
    const comment = language === "lean" ? "--" : "//";
    const source = entry.values
      .map((value, index) => {
        if (entry.command === "extract") return value.formattedValue ?? value.value;
        const parts = [
          `${comment} ${value.name || `Value ${index + 1}`}`,
          value.formattedValue ?? value.value,
        ];
        if (value.type) parts.push("", `${comment} Type`, value.formattedType ?? value.type);
        return parts.join("\n");
      })
      .join("\n\n");
    this.dialog.showModal();
    this.expandedEditor ??= monaco.editor.create(
      document.getElementById("evaluation-expanded-editor"),
      {
        ariaLabel: "Expanded evaluation result",
        theme: document.body.classList.contains("dark")
          ? "ccgo-dark"
          : "ccgo-light",
        readOnly: true,
        domReadOnly: true,
        editContext: false,
        automaticLayout: true,
        fontFamily: this.editor.getOption(
          monaco.editor.EditorOption.fontFamily,
        ),
        fontSize: 15,
        lineHeight: 25,
        minimap: { enabled: false },
        wordWrap: "on",
        wrappingIndent: "indent",
        lineNumbers: "off",
        scrollBeyondLastLine: false,
        renderLineHighlight: "none",
        stickyScroll: { enabled: false },
        padding: { top: 12, bottom: 12 },
      },
    );
    this.expandedModel = monaco.editor.createModel(source, language);
    this.expandedEditor.setModel(this.expandedModel);
    this.expandedEditor.focus();
  }

  render() {
    this.editor.changeViewZones((accessor) => {
      for (const id of this.zones) accessor.removeZone(id);
      for (const widget of this.widgets)
        this.editor.removeOverlayWidget(widget);
      this.zones = [];
      this.widgets = [];
      if (!this.editor.getModel()) return;
      for (const [key, entry] of this.entries()) {
        const node = document.createElement("div");
        node.className = `evaluation-output${entry.error ? " error" : ""}`;
        node.setAttribute("role", "status");
        node.setAttribute("aria-label", "Evaluation result");
        if (entry.command) node.dataset.outputCommand = entry.command;
        const content = document.createElement("div");
        content.className = "evaluation-content";
        if (entry.pending || entry.error) {
          content.textContent = entry.pending ? "Evaluating…" : entry.error;
        } else {
          for (const value of entry.values) {
            const row = document.createElement("div");
            row.className = "evaluation-value";
            const result = document.createElement("span");
            result.textContent = `${value.name ? `${value.name} = ` : ""}${value.value}`;
            row.append(result);
            if (value.type && entry.command !== "extract") {
              const type = document.createElement("span");
              type.className = "evaluation-type";
              type.textContent = ` : ${value.type}`;
              row.append(type);
            }
            content.append(row);
          }
          if (!entry.values.length)
            content.textContent = "Value discarded by _.";
        }
        const actions = document.createElement("div");
        actions.className = "evaluation-actions";
        if (!entry.pending && !entry.error && entry.values.length) {
          const zoom = document.createElement("button");
          zoom.className = "evaluation-expand";
          zoom.setAttribute("aria-label", "Expand evaluation result");
          zoom.title = "Expand result";
          zoom.textContent = "⤢";
          zoom.onclick = () => this.expand(entry);
          actions.append(zoom);
        }
        const close = document.createElement("button");
        close.className = "evaluation-close";
        close.setAttribute("aria-label", "Dismiss evaluation result");
        close.textContent = "×";
        close.onclick = () => {
          this.entries().delete(key);
          this.render();
          this.editor.focus();
        };
        actions.append(close);
        node.append(content, actions);
        node.onmousedown = (event) => event.stopPropagation();
        let top = -10000;
        const lines = entry.error
          ? entry.error.split("\n").length
          : (entry.values ?? []).reduce(
              (count, value) => count + value.value.split("\n").length,
              0,
            );
        let height = Math.min(240, 18 + Math.max(1, lines) * 25);
        const id = `ccgo.evaluation.${++this.nextWidget}`;

        // Accessible overlays display results; empty view zones reserve their space.
        const widget = {
          getId: () => id,
          getDomNode: () => node,
          getPosition: () => {
            const layout = this.editor.getLayoutInfo();
            node.style.width = `${layout.contentWidth}px`;
            node.style.height = `${height}px`;
            node.style.display =
              height > 0 && top + height > 0 && top < layout.height
                ? "flex"
                : "none";
            return { preference: { top, left: layout.contentLeft } };
          },
        };
        this.editor.addOverlayWidget(widget);
        this.widgets.push(widget);
        this.zones.push(
          accessor.addZone({
            afterLineNumber: Math.min(
              entry.line,
              this.editor.getModel().getLineCount(),
            ),
            heightInPx: height,
            domNode: document.createElement("div"),
            onDomNodeTop: (value) => {
              top = value;
              this.editor.layoutOverlayWidget(widget);
            },
            onComputedHeight: (value) => {
              height = value;
              this.editor.layoutOverlayWidget(widget);
            },
          }),
        );
      }
    });
  }
}
import { monaco } from "./monaco.js";
