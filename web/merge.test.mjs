import test from "node:test";
import assert from "node:assert/strict";
import { mergeText, conflictCount } from "./merge.mjs";

test("three-way merge preserves independent edits, insertions and deletions", () => {
  for (const [base, local, original, expected] of [
    ["a\nb\nc\n", "A\nb\nc\n", "a\nb\nC\n", "A\nb\nC\n"],
    ["a\nb\n", "note\na\nb\n", "A\nb\n", "note\nA\nb\n"],
    ["a\nb\nc\n", "a\nc\n", "A\nb\nc\n", "A\nc\n"],
    ["a\nb\n", "A\nb\n", "a\nB\n", "A\nB\n"],
    ["a\n", "a\n", "b\n", "b\n"],
    ["a\n", "b\n", "b\n", "b\n"],
    ["a\r\nb\r\n", "A\r\nb\r\n", "a\r\nB\r\n", "A\r\nB\r\n"],
    ["α\nβ", "α\nβ\nγ", "Α\nβ", "Α\nβ\nγ"],
  ]) assert.deepEqual(mergeText(base, local, original), { text: expected, conflicts: 0 });
});

test("conflicting hunks retain all three versions and leave other edits merged", () => {
  const merged = mergeText("a\nb\nc\nd\n", "A\nours\nc\nd\n", "a\ntheirs\nc\nD\n");
  assert.equal(merged.conflicts, 1);
  assert.equal(conflictCount(merged.text), 1);
  assert.equal(merged.text, "A\n<<<<<<< Your version\nours\n||||||| Previous original\nb\n=======\ntheirs\n>>>>>>> Current original\nc\nD\n");
  assert.equal(mergeText("", "ours", "theirs").conflicts, 1);
  assert.equal(conflictCount(mergeText("a\r\n", "ours\r\n", "theirs\r\n").text), 1);
  assert.equal(mergeText("a\nb\nc\n", "a\nours\nc\n", "theirs\n").conflicts, 1);
});

test("large ambiguous changes remain recoverable without an unbounded diff allocation", () => {
  const base = Array.from({ length: 1100 }, (_, i) => `base ${i}\n`).join("");
  const merged = mergeText(base, base.replaceAll("base", "ours"), base.replaceAll("base", "theirs"));
  assert.equal(merged.limited, true);
  assert.equal(merged.conflicts, 1);
  for (const side of ["base 1099", "ours 1099", "theirs 1099"]) assert.ok(merged.text.includes(side));
});

test("large unchanged regions survive a merge without argument-count limits", () => {
  const prefix = "// unchanged\n".repeat(150000);
  assert.deepEqual(mergeText(prefix + "a\nb\n", prefix + "A\nb\n", prefix + "a\nB\n"), {
    text: prefix + "A\nB\n", conflicts: 0,
  });
});
