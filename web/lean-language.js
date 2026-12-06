import { monaco } from "./monaco.js";

monaco.languages.register({ id: "lean", extensions: [".lean"], aliases: ["Lean 4", "Lean"] });
monaco.languages.setLanguageConfiguration("lean", {
  comments: { lineComment: "--", blockComment: ["/-", "-/"] },
  brackets: [["(", ")"], ["[", "]"], ["{", "}"], ["⟨", "⟩"]],
  autoClosingPairs: [{ open: "(", close: ")" }, { open: "[", close: "]" }, { open: "{", close: "}" }, { open: '"', close: '"', notIn: ["string"] }],
  indentationRules: { increaseIndentPattern: /(:=|=>|\b(?:by|do|where|with|then|else))\s*$/, decreaseIndentPattern: /^\s*end\b/ },
});
monaco.languages.setMonarchTokensProvider("lean", {
  tokenPostfix: ".lean",
  keywords: "import prelude theorem lemma example axiom inductive structure class instance abbrev def partial unsafe noncomputable mutual namespace section end universe universes variable variables open set_option attribute macro macro_rules syntax notation deriving where extends protected private public scoped local do by let fun match with if then else have show suffices calc from return for in Type Prop Sort".split(" "),
  tokenizer: {
    root: [
      [/--.*$/, "comment"], [/\/-/, "comment", "@comment"],
      [/"/, "string", "@string"], [/\b(?:sorry|admit)\b|\?[\w']+/, "hole"],
      [/#[a-zA-Z_]\w*/, "keyword"],
      [/[a-zA-Z_\u00c0-\uffff][\w'\u00c0-\uffff]*/, { cases: { "@keywords": "keyword", "@default": "identifier" } }],
      [/\d+(?:\.\d+)?/, "number"], [/[()[\]{}]/, "@brackets"],
    ],
    comment: [[/\/-/, "comment", "@push"], [/-\//, "comment", "@pop"], [/[^/-]+|[/-]/, "comment"]],
    string: [[/[^\\"]+/, "string"], [/\\./, "string.escape"], [/"/, "string", "@pop"]],
  },
});

// Unicode abbreviations are completions, leaving Monaco's editing intact.
const symbols = { forall: "∀", exists: "∃", to: "→", l: "←", iff: "↔", and: "∧", or: "∨", not: "¬", alpha: "α", beta: "β", lambda: "λ", fun: "λ", Nat: "ℕ", Int: "ℤ", Real: "ℝ", le: "≤", ge: "≥", ne: "≠", in: "∈", langle: "⟨", rangle: "⟩" };
monaco.languages.registerCompletionItemProvider("lean", {
  triggerCharacters: ["\\"],
  provideCompletionItems(model, position) {
    const match = /\\([a-zA-Z]*)$/.exec(model.getLineContent(position.lineNumber).slice(0, position.column - 1));
    if (!match) return { suggestions: [] };
    return { suggestions: Object.entries(symbols).filter(([name]) => name.startsWith(match[1])).map(([name, value]) => ({
      label: `\\${name}  ${value}`, insertText: value,
      kind: monaco.languages.CompletionItemKind.Operator,
      range: new monaco.Range(position.lineNumber, position.column - match[0].length, position.lineNumber, position.column),
    })) };
  },
});
