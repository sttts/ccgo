import { monaco } from "./monaco.js";
import { mergeText, conflictCount } from "./merge.mjs";

const $ = id => document.getElementById(id);

export class ExampleUpdate {
  constructor(workspace, editor, apply) {
    this.workspace = workspace;
    this.editor = editor;
    this.apply = apply;
    this.dialog = $("example-dialog");
    $("close-example-dialog").onclick = () => this.dialog.close();
    $("example-comparison").onchange = () => this.renderComparison();
    $("merge-example-button").onclick = () => this.prepareMerge();
    $("restore-example-button").onclick = () => this.finish(this.state.original);
    $("apply-example-merge").onclick = () => this.finish(this.models.merge.getValue());
    $("example-keep-copy").onchange = () => this.renderActions();
    this.dialog.addEventListener("keydown", event => {
      if (event.key === "Escape") { event.preventDefault(); this.dialog.close(); }
    }, true);
    this.dialog.addEventListener("close", () => {
      this.diff?.setModel(null);
      for (const model of Object.values(this.models ?? {})) model.dispose();
      this.models = null;
      this.editor.focus();
    });
    editor.onDidChangeModel(() => { if (this.dialog.open) this.dialog.close(); });
  }

  open(id) {
    const state = this.workspace.exampleState(id);
    if (!state) return;
    this.id = id;
    this.state = state;
    this.models = {};
    const language = this.workspace.documents[id].filename.endsWith(".mod") ? "ccgo-module" : "ccgo";
    for (const key of ["source", "original", "base"])
      if (state[key] !== undefined) this.models[key] = monaco.editor.createModel(state[key], language);
    $("example-dialog-title").textContent = `Compare example · ${this.workspace.documents[id].filename}`;
    $("example-dialog-description").textContent = state.base === undefined
      ? "The earlier original for this copy is unavailable. Compare with the current original, or keep a copy and restore it. Other files are unchanged."
      : "Compare your file with the bundled original. A merge uses the previous original as its base. Only this file is updated; copies are saved separately at the workspace root.";
    $("example-keep-copy").checked = true;
    const choices = [["current", "Your version → current original"]];
    if (state.base !== undefined) choices.push(["local", "Previous original → your version"], ["incoming", "Previous original → current original"]);
    $("example-comparison").replaceChildren(...choices.map(([value, label]) => new Option(label, value)));
    $("merge-example-button").hidden = !state.updated;
    $("example-merge-status").textContent = "";
    this.dialog.showModal();
    if (!this.diff) {
      this.diff = monaco.editor.createDiffEditor($("example-diff-editor"), {
        automaticLayout: true, readOnly: true, originalEditable: false,
        autoIndent: "none", formatOnPaste: false,
        minimap: { enabled: false }, renderSideBySide: true,
        useInlineViewWhenSpaceIsLimited: true, scrollBeyondLastLine: false,
      });
      this.diff.getModifiedEditor().onDidChangeModelContent(() => this.renderActions());
      this.diff.onDidUpdateDiff(() => {
        if (this.revealPending && this.dialog.open && this.diff.getLineChanges() !== null) {
          this.revealPending = false;
          this.diff.revealFirstDiff();
        }
      });
    }
    this.renderComparison();
  }

  prepareMerge() {
    const result = mergeText(this.state.base, this.state.source, this.state.original);
    if (!this.models.merge) {
      this.models.merge = monaco.editor.createModel(result.text, this.models.source.getLanguageId());
      $("example-comparison").append(new Option("Your version → editable merge result", "merge"));
    }
    $("example-comparison").value = "merge";
    this.renderComparison();
  }

  renderComparison() {
    const mode = $("example-comparison").value;
    const [original, modified] = { current: ["source", "original"], local: ["base", "source"], incoming: ["base", "original"], merge: ["source", "merge"] }[mode];
    this.diff.updateOptions({ readOnly: mode !== "merge" });
    this.revealPending = true;
    this.diff.setModel({ original: this.models[original], modified: this.models[modified] });
    this.diff.getOriginalEditor().updateOptions({ ariaLabel: "Comparison original" });
    this.diff.getModifiedEditor().updateOptions({ ariaLabel: "Comparison result", autoIndent: "none", formatOnPaste: false, formatOnType: false });
    $("example-compare-labels").textContent = $("example-comparison").selectedOptions[0].textContent;
    this.renderActions();
  }

  renderActions() {
    if (!this.models) return;
    const keep = $("example-keep-copy").checked;
    $("restore-example-button").textContent = keep ? "Keep copy and restore original" : "Restore original without a copy";
    const merge = $("example-comparison").value === "merge" && this.models.merge;
    $("apply-example-merge").hidden = !merge;
    $("apply-example-merge").textContent = keep ? "Keep copy and apply merge" : "Apply merge without a copy";
    const count = merge ? conflictCount(merge.getValue()) : 0;
    $("example-merge-status").textContent = !merge ? "" : count
      ? `${count} conflicting ${count === 1 ? "hunk remains" : "hunks remain"}. Edit the marked sections here, or apply and resolve them in the main editor. The live checker will report unresolved markers.`
      : "No text conflicts remain. Review the result before applying; the live checker checks the resulting program.";
  }

  finish(source) {
    this.apply(this.id, source, $("example-keep-copy").checked);
    this.dialog.close();
  }
}
