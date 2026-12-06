import * as monaco from "monaco-editor/editor/editor.api.js";
import EditorWorker from "monaco-editor/editor/editor.worker.js?worker";
import { conf, language } from "monaco-editor/languages/definitions/go/go.js";
import "monaco-editor/editor/contrib/bracketMatching/browser/bracketMatching.js";
import "monaco-editor/editor/contrib/clipboard/browser/clipboard.js";
import "monaco-editor/editor/contrib/comment/browser/comment.js";
import "monaco-editor/editor/contrib/contextmenu/browser/contextmenu.js";
import "monaco-editor/editor/contrib/cursorUndo/browser/cursorUndo.js";
import "monaco-editor/editor/contrib/find/browser/findController.js";
import "monaco-editor/editor/contrib/folding/browser/folding.js";
import "monaco-editor/editor/contrib/fontZoom/browser/fontZoom.js";
import "monaco-editor/editor/contrib/gotoError/browser/gotoError.js";
import "monaco-editor/editor/contrib/gotoSymbol/browser/goToCommands.js";
import "monaco-editor/editor/contrib/gotoSymbol/browser/link/goToDefinitionAtPosition.js";
import "monaco-editor/editor/contrib/hover/browser/hoverContribution.js";
import "monaco-editor/editor/contrib/indentation/browser/indentation.js";
import "monaco-editor/editor/contrib/linesOperations/browser/linesOperations.js";
import "monaco-editor/editor/contrib/multicursor/browser/multicursor.js";
import "monaco-editor/editor/contrib/snippet/browser/snippetController2.js";
import "monaco-editor/editor/contrib/suggest/browser/suggestController.js";
import "monaco-editor/editor/contrib/wordHighlighter/browser/wordHighlighter.js";
import "monaco-editor/editor/contrib/wordOperations/browser/wordOperations.js";
import "monaco-editor/editor/standalone/browser/quickAccess/standaloneCommandsQuickAccess.js";
import "monaco-editor/editor/standalone/browser/quickAccess/standaloneGotoLineQuickAccess.js";
import "monaco-editor/editor/standalone/browser/quickAccess/standaloneGotoSymbolQuickAccess.js";

globalThis.MonacoEnvironment = { getWorker: () => new EditorWorker() };

monaco.languages.register({ id: "ccgo-module", extensions: [".mod"] });
monaco.languages.setMonarchTokensProvider("ccgo-module", {
  tokenizer: { root: [[/\bmodule\b/, "keyword"], [/[^\s]+/, "string"]] },
});

monaco.languages.register({
  id: "ccgo",
  extensions: [".ccgo"],
  aliases: ["ccgo"],
});
monaco.languages.setLanguageConfiguration("ccgo", {
  ...conf,
  indentationRules: {
    increaseIndentPattern: /^.*\{[^}]*$/,
    decreaseIndentPattern: /^\s*\}/,
  },
});
monaco.languages.setMonarchTokensProvider("ccgo", {
  ...language,
  tokenPostfix: ".ccgo",
  keywords: [...language.keywords, "sum", "rec", "Type", "Prop", "Sort", "theorem", "lemma", "corollary", "by", "tactic", "extern"],
  tokenizer: {
    ...language.tokenizer,
    root: [
      [/^(\s*)(term|eval|extract)(\s+)(?!(?:=|:=|\+\+|--))(?=\S)/, ["", "keyword", ""]],
      [/\?/, "hole"],
      [
        /[a-zA-Z_\u00c0-\uffff][\w\u00c0-\uffff]*/,
        { cases: { "@keywords": "keyword", "@default": "identifier" } },
      ],
      ...language.tokenizer.root,
    ],
  },
});

for (const dark of [false, true]) {
  monaco.editor.defineTheme(dark ? "ccgo-dark" : "ccgo-light", {
    base: dark ? "vs-dark" : "vs",
    inherit: true,
    rules: [
      { token: "keyword", foreground: dark ? "C4A7E7" : "7350A0" },
      { token: "comment", foreground: dark ? "82949B" : "77838D" },
      {
        token: "hole",
        foreground: dark ? "F5BC64" : "A4640B",
        fontStyle: "bold",
      },
      { token: "string", foreground: dark ? "9FC6AA" : "367449" },
    ],
    colors: {
      "editor.background": dark ? "#1c222b" : "#ffffff",
      "editor.foreground": dark ? "#dde4ec" : "#263344",
      "editorLineNumber.foreground": dark ? "#647282" : "#9aa4b2",
      "editorLineNumber.activeForeground": dark ? "#e3e9ef" : "#354354",
      "editor.lineHighlightBackground": dark ? "#242d38" : "#f6f8fb",
      "editor.selectionBackground": dark ? "#385270" : "#dce9fa",
      "editorGutter.background": dark ? "#1c222b" : "#ffffff",
      "editorHint.foreground": dark ? "#f5bc64" : "#b9781b",
      "editorError.foreground": dark ? "#f68d86" : "#d54c43",
      "editorOverviewRuler.errorForeground": dark ? "#f68d86" : "#d54c43",
      "editorOverviewRuler.warningForeground": dark ? "#f5bc64" : "#a26710",
      "editorOverviewRuler.infoForeground": "#00000000",
    },
  });
}

export { monaco };
