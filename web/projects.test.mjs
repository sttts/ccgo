import test from "node:test";
import assert from "node:assert/strict";
import { newSourceFile, readProject, suggestFilename } from "./projects.mjs";

function file(path, source = "", size = source.length) {
  return { webkitRelativePath: path, size, text: async () => source };
}

test("folder snapshots retain module-relative source paths", async () => {
  const files = await readProject([
    file("demo/ccgo.mod", "module example.com/demo\n"),
    file("demo/main.ccgo", "package demo"),
    file("demo/logic/proof.ccgo", "package logic"),
    file("demo/README.md"),
    file("demo/node_modules/ignore.ccgo"),
    file("demo/.git/ignore.ccgo"),
  ]);
  assert.deepEqual(Object.keys(files), [
    "ccgo.mod",
    "main.ccgo",
    "logic/proof.ccgo",
  ]);
});

test("folder selection requires a root manifest and bounded source files", async () => {
  await assert.rejects(
    readProject([file("demo/nested/ccgo.mod")]),
    /at its root/,
  );
  await assert.rejects(
    readProject([file("demo/ccgo.mod"), file("other/main.ccgo")]),
    /one project folder/,
  );
  await assert.rejects(
    readProject([file("demo/big.ccgo", "", 9 * 1024 * 1024)]),
    /8 MiB/,
  );
  await assert.rejects(
    readProject(
      Array.from({ length: 5 }, (_, i) =>
        file(`demo/${i}.ccgo`, "", 8 * 1024 * 1024),
      ),
    ),
    /32 MiB/,
  );
});

test("new files inherit their directory's package without replacing existing files", () => {
  const files = {
    "ccgo.mod": "module example.com/demo\n",
    "main.ccgo": "package demo\nvar existing = 42\n",
    "logic/proof.ccgo": "// Proofs\npackage proofs\n",
    "untitled.ccgo": "package demo\n",
  };
  assert.deepEqual(newSourceFile(files, "logic/extra"), {
    name: "logic/extra.ccgo",
    source: "package proofs\n\n",
  });
  assert.equal(newSourceFile(files, "another.ccgo").source, "package demo\n\n");
  assert.equal(
    newSourceFile(files, "other/first.ccgo").source,
    "package main\n\n",
  );
  assert.equal(suggestFilename(files), "untitled2.ccgo");
  assert.throws(() => newSourceFile(files, "main"), /already exists/);
  for (const name of [
    "",
    "../escape",
    "/absolute",
    "logic/../escape",
    "a//b",
    "a\\b",
    ".ccgo",
  ]) {
    assert.throws(() => newSourceFile(files, name));
  }
  assert.equal(files["main.ccgo"], "package demo\nvar existing = 42\n");
});
