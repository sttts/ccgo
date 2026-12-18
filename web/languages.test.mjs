import test from "node:test";
import assert from "node:assert/strict";
import { leanCheckedRegions, leanCheckedTrivia, leanCode, leanDependencies, leanDependencyImport, leanHoles, leanImports, leanPosition, leanRange, sourceLanguage } from "./languages.mjs";
import { newSourceFile, readProject } from "./projects.mjs";

test("Lean coordinates round-trip astral Unicode and CRLF without shifting markers", () => {
  const source = "-- 𝒫\r\nexample (𝒫 : Prop) : 𝒫 := sorry\r\n";
  const start = { line: 1, character: source.split("\n")[1].indexOf("sorry") };
  const lean = leanPosition(source, start);
  assert.equal(lean.column, start.character - 2);
  assert.deepEqual(leanRange(source, lean, { ...lean, column: lean.column + 5 }), { start, end: { ...start, character: start.character + 5 } });
});

test("Lean holes ignore nested comments, strings and escaped identifiers", () => {
  const source = '-- sorry\n/- outer /- ?_ -/ sorry -/\n#check "sorry \\" ?_"\n#check «sorry»\nexample : True := by\n  sorry\nexample : True := ?_\n';
  const holes = leanHoles(source);
  assert.equal(leanCode(source).length, source.length);
  assert.deepEqual(holes.map(range => range.start.line), [5, 6]);
  assert.equal(holes[0].end.character - holes[0].start.character, 5);
  assert.equal(holes[1].end.character - holes[1].start.character, 2);
});

test("Lean creation and folder import do not require or fabricate ccgo modules", async () => {
  const created = newSourceFile({}, "Logic/Identity.lean");
  assert.equal(created.name, "Logic/Identity.lean");
  assert.match(created.source, /^-- Lean 4/);
  assert.doesNotMatch(created.source, /package /);
  const files = await readProject([
    { webkitRelativePath: "proof/Main.lean", size: 10, text: async () => "#check Nat" },
    { webkitRelativePath: "proof/lean-toolchain", size: 8, text: async () => "lean-pin" },
    { webkitRelativePath: "proof/.lake/build/Bad.lean", size: 1, text: async () => "bad" },
  ]);
  assert.deepEqual(files, { "Main.lean": "#check Nat", "lean-toolchain": "lean-pin" });
  assert.equal(sourceLanguage("Main.lean"), "lean");
  assert.equal(sourceLanguage("lean-toolchain"), "plaintext");
  assert.equal(sourceLanguage("ccgo.mod"), "ccgo-module");
});

test("Lean import order is transitive, excludes unrelated files and rejects cycles", () => {
  assert.deepEqual(leanImports("module\npublic meta import all Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic.Ring Std"), ["Mathlib.Data.Nat.Basic", "Mathlib.Tactic.Ring", "Std"]);
  const files = {
    "Main.lean": "import Logic.Helper\n#check answer",
    "Logic/Helper.lean": "import Std Base\ndef answer := base",
    "Base.lean": "def base : Nat := 42",
    "Unrelated.lean": "import Does.Not.Exist",
  };
  assert.deepEqual(leanDependencies(files, files["Main.lean"], "Main.lean").map(module => module.filename), ["Base.lean", "Logic/Helper.lean"]);
  assert.throws(() => leanDependencies({ ...files, "Base.lean": "import Main" }, files["Main.lean"], "Main.lean"), /Cyclic Lean import/);
  assert.deepEqual(leanHoles('def sorryName := r#""sorry" ?_"#\ndef sorry\' := "admit"'), []);
  const source = "-- import Base\nimport Unrelated\npublic import Logic.Helper\n";
  const imported = leanDependencyImport(source, { ...files, "Unrelated.lean": "" }, "Main.lean", "Base.lean");
  assert.equal(imported.name, "Logic.Helper");
  assert.deepEqual(imported.range, { start: { line: 2, character: 14 }, end: { line: 2, character: 26 } });
});

test("closed Lean comments and blank lines are checked independently of an open proof", () => {
  const source = "-- introduction\n\nexample : True := by\n  sorry -- exercise\n\n  /- nested /- comment -/ -/  \n";
  const checked = leanCheckedTrivia(source);
  assert.deepEqual(checked.lines, [0, 1, 4, 5, 6]);
  assert.deepEqual(checked.ranges[1], { start: { line: 3, character: 7 }, end: { line: 3, character: 19 } });
  assert(!checked.lines.includes(2));
  assert(!checked.lines.includes(3));
});

test("Lean strings and unterminated comments do not acquire checked trivia", () => {
  const source = '-- valid\r\n#check r#"/- not a comment -/\n\n"#\n/- unfinished\n\n';
  assert.deepEqual(leanCheckedTrivia(source).lines, [0]);
  assert.equal(leanCheckedTrivia(source).ranges.length, 1);
  assert.deepEqual(leanCheckedTrivia('example := \'"\' -- comment\n').ranges[0], {
    start: { line: 0, character: 14 }, end: { line: 0, character: 25 },
  });
});

test("checked Lean types join their binder punctuation without shading an open declaration", () => {
  const source = "example (P : Prop) (h : P) : P := by\n  sorry -- a comment\n\ndef after := 42\n";
  const range = (line, start, end) => ({ start: { line, character: start }, end: { line, character: end } });
  const terms = [range(0, 9, 10), range(0, 13, 17), range(0, 20, 21), range(0, 24, 25), range(0, 29, 30), range(3, 0, 15)];
  const coverage = leanCheckedRegions(source, terms, [range(0, 8, 30)], [range(1, 2, 7)]);
  assert(coverage.ranges.some(r => r.start.line === 0 && r.start.character === 8 && r.end.character === 30));
  assert(!coverage.lines.includes(0));
  assert(!coverage.lines.includes(1));
  assert(coverage.lines.includes(3));
  assert(!coverage.ranges.some(r => r.start.line === 1 && r.start.character < 7));
});

test("hole ranges and errors cannot be filled by a surrounding checked expression", () => {
  const source = "example (n : Nat := _) : Nat := n\n";
  const range = (start, end) => ({ start: { line: 0, character: start }, end: { line: 0, character: end } });
  const coverage = leanCheckedRegions(source, [range(0, source.length - 1), range(9, 10), range(13, 16)], [range(8, 22)], [range(20, 21)]);
  assert(!coverage.lines.includes(0));
  assert(!coverage.ranges.some(r => r.start.character <= 20 && r.end.character >= 21));
});
