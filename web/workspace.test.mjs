import test from "node:test";
import assert from "node:assert/strict";
import { Workspace } from "./workspace.mjs";

const tutorial = {
  source: "package tutorial\n",
  filename: "tutorial.ccgo",
  example: "tutorial",
};

test("migrating browser drafts preserves the draft and every project source", () => {
  const legacy = {
    draft: {
      source: "var myDraft = 42",
      filename: "mine.ccgo",
      example: "",
      position: { lineNumber: 1, column: 8 },
    },
    project: {
      files: {
        "ccgo.mod": "module demo\n",
        "main.ccgo": "package main\n",
        "logic/p.ccgo": "package logic\nvar proof int = ?\n",
      },
    },
    activeFile: "logic/p.ccgo",
    position: { lineNumber: 2, column: 17 },
  };
  const workspace = new Workspace(null, legacy, tutorial);
  assert.equal(workspace.document.filename, "logic/p.ccgo");
  assert.equal(workspace.source(), legacy.project.files[legacy.activeFile]);
  assert.deepEqual(workspace.document.position, legacy.position);
  assert.equal(
    workspace.documents[workspace.lastLoose].source,
    legacy.draft.source,
  );
  assert.equal(workspace.tabs.length, 2);
  const restored = new Workspace(
    JSON.parse(JSON.stringify(workspace.snapshot())),
    null,
    tutorial,
  );
  assert.equal(restored.source(), workspace.source());
  assert.deepEqual(restored.project.files, workspace.project.files);
});

test("separate documents and projects keep edits across tab closes and restore", () => {
  const workspace = new Workspace(null, null, tutorial);
  const one = workspace.addProject(
    { "ccgo.mod": "module one", "main.ccgo": "package one\n" },
    "one",
  );
  const two = workspace.addProject(
    { "ccgo.mod": "module two", "main.ccgo": "package two\n" },
    "two",
  );
  const first = workspace.projectDocument(one.id, "main.ccgo");
  const second = workspace.projectDocument(two.id, "main.ccgo");
  assert.notEqual(first, second);
  workspace.open(first);
  workspace.update("package one\nvar edit = 42\n", { cursorState: [] });
  workspace.open(second);
  assert.equal(workspace.source(), "package two\n");
  workspace.close(first);
  workspace.open(first);
  assert.equal(workspace.source(), "package one\nvar edit = 42\n");
  assert.equal(workspace.tabs.filter((id) => id === first).length, 1);
  for (const id of [...workspace.tabs]) workspace.close(id);
  assert.equal(workspace.active, null);
  assert.equal(workspace.documents[first].filename, "main.ccgo");
  workspace.open(first);
  assert.equal(workspace.project.id, one.id);
});
