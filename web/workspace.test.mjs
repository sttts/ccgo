import test from "node:test";
import assert from "node:assert/strict";
import { Workspace } from "./workspace.mjs";
import { locationFragment, resolveFragment } from "./navigation.mjs";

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
  assert.equal(workspace.project, null);
  assert.equal(workspace.documents[first].filename, "main.ccgo");
  workspace.open(first);
  assert.equal(workspace.project.id, one.id);
});

const examples = {
  tutorial,
  identity: { source: "var proof int = ?\n" },
  imports: {
    files: {
      "ccgo.mod": "module example.com/proofs\n",
      "main.ccgo": "package main\n",
      "logic/identity.ccgo": "package logic\nvar proof int = ?\n",
    },
  },
};

test("the Riemann companion opens beside tutorial once without opening support files", () => {
  const riemann = {
    files: {
      "ccgo.mod": "module example.com/riemann\n",
      "riemann.ccgo": "package riemann\nfunc RiemannProof() int { return ? }\n",
      "logic/logic.ccgo": "package logic\n",
    },
    openByDefault: ["riemann.ccgo"],
  };
  const builtins = { ...examples, riemann };
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(builtins);
  const companion = "project:example:riemann:riemann.ccgo";
  assert.deepEqual(workspace.tabs, ["example:tutorial", companion]);
  assert.equal(workspace.active, "example:tutorial");
  assert.equal(workspace.project, null);
  workspace.close(companion);
  const restored = new Workspace(workspace.snapshot(), null, tutorial);
  restored.addExamples(builtins);
  assert.deepEqual(restored.tabs, ["example:tutorial"]);
  assert.equal(restored.source(companion), riemann.files["riemann.ccgo"]);
});

test("introducing Riemann retains an existing active document and its edits", () => {
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(examples);
  workspace.open("example:identity");
  workspace.update("var proof int = 42\n");
  workspace.addExamples({
    ...examples,
    riemann: { files: { "riemann.ccgo": "package riemann\n" }, openByDefault: ["riemann.ccgo"] },
  });
  assert.equal(workspace.active, "example:identity");
  assert.equal(workspace.source(), "var proof int = 42\n");
  assert.equal(workspace.tabs[1], "project:example:riemann:riemann.ccgo");
});

test("all examples are documents from the start and reopening retains edits", () => {
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(examples);
  assert.equal(workspace.tabs.length, 1);
  assert.equal(workspace.currentProject, null);
  assert.equal(Object.keys(workspace.documents).length, 5);
  workspace.open("example:identity");
  workspace.update("var proof int = 42\n");
  workspace.addExamples(examples);
  assert.equal(workspace.source(), "var proof int = 42\n");
  const restored = new Workspace(workspace.snapshot(), null, tutorial);
  restored.addExamples(examples);
  assert.equal(Object.keys(restored.documents).length, 5);
  assert.equal(Object.keys(restored.projects).length, 1);
  assert.equal(restored.source(), "var proof int = 42\n");
});

test("identical old demo projects merge without losing active locations or divergent edits", () => {
  const workspace = new Workspace(null, null, tutorial);
  const projects = Array.from({ length: 3 }, () =>
    workspace.addProject({ ...examples.imports.files }, "example.com/proofs"),
  );
  const first = workspace.projectDocument(
    projects[0].id,
    "logic/identity.ccgo",
  );
  const duplicate = workspace.projectDocument(
    projects[1].id,
    "logic/identity.ccgo",
  );
  const changed = workspace.projectDocument(
    projects[2].id,
    "logic/identity.ccgo",
  );
  workspace.open(changed);
  workspace.update("package logic\nvar proof int = 42\n");
  workspace.open(first);
  workspace.open(duplicate);
  workspace.update(workspace.source(), { cursorState: [4] });
  workspace.addExamples(examples);
  assert.equal(workspace.active, first);
  assert.equal(workspace.documentID(duplicate), first);
  assert.deepEqual(workspace.document.view, { cursorState: [4] });
  assert.equal(workspace.tabs.filter((id) => id === first).length, 1);
  assert.equal(Object.keys(workspace.projects).length, 2);
  assert.equal(
    workspace.source(changed),
    "package logic\nvar proof int = 42\n",
  );
  const restored = new Workspace(workspace.snapshot(), null, tutorial);
  restored.addExamples(examples);
  assert.equal(restored.documentID(duplicate), first);
  assert.equal(Object.keys(restored.projects).length, 2);
  restored.open(duplicate);
  assert.equal(restored.active, first);
});

test("reopening an identical uploaded file reuses its document but keeps different sources", () => {
  const workspace = new Workspace(null, null, tutorial);
  const first = workspace.addLoose("proof.ccgo", "var proof = 42");
  assert.equal(workspace.addLoose("proof.ccgo", "var proof = 42"), first);
  assert.notEqual(workspace.addLoose("proof.ccgo", "var proof = ?"), first);
});

test("new example versions update original sources and preserve completed proofs", async () => {
  const old = { ...tutorial, source: "var proof int = ?\n" };
  const updated = { ...tutorial, source: "var proof int = ?\nvar next int = 42\n" };
  const workspace = new Workspace(null, null, old);
  workspace.addExamples({ tutorial: old });
  await workspace.updateExamples({ tutorial: updated });
  assert.equal(workspace.source(), updated.source);
  workspace.update("var proof int = 42\n");
  const restored = new Workspace(workspace.snapshot(), null, updated);
  await restored.updateExamples({ tutorial });
  assert.equal(restored.source(), "var proof int = 42\n");
  assert.equal(restored.document.exampleSource, updated.source);
});

test("legacy examples update only when the complete source matches a known version", async () => {
  const old = { ...tutorial, source: "var proof int = ?\n" };
  const digest = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(old.source));
  const previousVersions = [Buffer.from(digest).toString("hex")];
  const updated = { ...tutorial, previousVersions };
  const original = new Workspace(null, null, old);
  await original.updateExamples({ tutorial: updated });
  assert.equal(original.source(), tutorial.source);
  const edited = new Workspace(null, null, old);
  edited.update("var proof int = 42\n");
  await edited.updateExamples({ tutorial: updated });
  assert.equal(edited.source(), "var proof int = 42\n");
  edited.addExamples({ tutorial: updated });
  assert.equal(edited.exampleState().base, undefined);
});

test("edited examples retain their previous original across updates and reloads", async () => {
  const old = { ...tutorial, source: "const answer = 1\n" };
  const current = { ...tutorial, source: "const answer = 2\n" };
  const workspace = new Workspace(null, null, old);
  workspace.addExamples({ tutorial: old });
  workspace.update(old.source + "// my notes\n");
  await workspace.updateExamples({ tutorial: current });
  workspace.addExamples({ tutorial: current });
  assert.deepEqual(workspace.exampleState(), {
    base: old.source, source: old.source + "// my notes\n", original: current.source, changed: true, updated: true,
  });
  const restored = new Workspace(JSON.parse(JSON.stringify(workspace.snapshot())), null, current);
  restored.addExamples({ tutorial: current });
  assert.deepEqual(restored.exampleState(), workspace.exampleState());
  const copy = restored.applyExample(restored.active, current.source, true);
  assert.equal(restored.source(copy), old.source + "// my notes\n");
  assert.equal(restored.source(), current.source);
  assert.equal(restored.exampleState().changed, false);
  assert.ok(restored.tabs.includes(copy));
  assert.equal(restored.documents[copy].example, "");
});

test("updated lessons gain companion files and keep exercise answers on reload", () => {
  const old = { files: { "day-2.ccgo": "package advent\nconst answer int = ?\n" } };
  const current = {
    files: {
      "day-2.ccgo": "package advent\nconst half int = ?\n",
      "parity/parity.ccgo": "package parity\n",
    },
  };
  const answer = "package advent\nconst answer int = 42\n";

  for (const edit of [undefined, answer]) {
    const workspace = new Workspace(null, null, tutorial);
    workspace.addExamples({ advent: old });
    workspace.open(workspace.projectDocument("example:advent", "day-2.ccgo"));
    if (edit) workspace.update(edit);
    const restored = new Workspace(workspace.snapshot(), null, tutorial);
    restored.addExamples({ advent: current });
    assert.equal(restored.source(), edit ?? current.files["day-2.ccgo"]);
    assert.equal(restored.exampleState().updated, Boolean(edit));
    assert.equal(restored.project.files["parity/parity.ccgo"], current.files["parity/parity.ccgo"]);
  }
});

test("dated lesson links work for new and saved workspaces", () => {
  const before = "day-2.ccgo", after = "dec-1.ccgo";
  const old = { advent: { files: { [before]: "// original" } } };
  const current = { advent: { files: { [after]: "// updated" }, renamedFiles: { [before]: after } } };
  const oldLink = "#file=advent/day-2.ccgo", newLink = "#file=advent/dec-1.ccgo";
  const fresh = new Workspace(null, null, tutorial);
  fresh.addExamples(current);
  assert.deepEqual(resolveFragment(fresh, oldLink), resolveFragment(fresh, newLink));
  assert.equal(fresh.source(resolveFragment(fresh, newLink).location.id), "// updated");

  for (const edit of [undefined, "// my proof"]) {
    const saved = new Workspace(null, null, tutorial);
    saved.addExamples(old);
    saved.open(resolveFragment(saved, oldLink).location.id);
    if (edit) saved.update(edit);

    const restored = new Workspace(saved.snapshot(), null, tutorial);
    restored.addExamples(current);
    assert.equal(restored.source(), edit ?? "// updated");
    assert.equal(restored.document.filename, after);
    assert.equal(restored.active, resolveFragment(restored, oldLink).location.id);
    assert.equal(locationFragment(restored, { id: restored.active }), newLink);
    assert.equal(restored.tabs.includes(restored.active), true);
    assert.equal(Object.hasOwn(restored.project.files, before), false);
  }

  const removed = new Workspace(null, null, tutorial);
  removed.addExamples(old);
  removed.remove(resolveFragment(removed, oldLink).location.id);
  removed.addExamples(current);
  assert.ok(resolveFragment(removed, newLink).error);
});

test("restoring a project example affects one file and saves copies outside its package", () => {
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(examples);
  const project = workspace.projects["example:imports"];
  const id = workspace.projectDocument(project.id, "logic/identity.ccgo");
  workspace.open(id);
  workspace.update("package logic\nconst mine = 42\n");
  const other = project.files["main.ccgo"];
  const copy = workspace.applyExample(id, examples.imports.files["logic/identity.ccgo"], true);
  assert.equal(project.files["main.ccgo"], other);
  assert.equal(project.files["logic/identity.ccgo"], examples.imports.files["logic/identity.ccgo"]);
  assert.equal(workspace.documents[copy].projectId, undefined);
  assert.equal(workspace.source(copy), "package logic\nconst mine = 42\n");
  assert.equal(workspace.active, id);
  workspace.update("package logic\nconst mine = 43\n");
  const second = workspace.applyExample(id, examples.imports.files["logic/identity.ccgo"], true);
  assert.notEqual(workspace.documents[copy].filename, workspace.documents[second].filename);
  assert.equal(workspace.source(copy), "package logic\nconst mine = 42\n");
  assert.equal(workspace.source(second), "package logic\nconst mine = 43\n");
  assert.throws(() => workspace.applyExample(copy, "", false), /not a bundled example/);
  assert.equal(workspace.source(copy), "package logic\nconst mine = 42\n");
});

test("old example identities remain restorable without inventing a previous original", () => {
  const workspace = new Workspace({
    documents: { "example:tutorial": { id: "example:tutorial", filename: "tutorial.ccgo", source: "// old tutorial\n" } },
    tabs: ["example:tutorial"], active: "example:tutorial",
  }, null, tutorial);
  workspace.addExamples({ tutorial });
  assert.equal(workspace.document.example, "tutorial");
  assert.equal(workspace.exampleState().changed, true);
  assert.equal(workspace.exampleState().base, undefined);
  workspace.update(tutorial.source);
  assert.equal(workspace.exampleState().base, tutorial.source);
  assert.equal(workspace.exampleState().changed, false);
});

test("restoring a module file keeps its copy's configuration extension", () => {
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(examples);
  const id = workspace.projectDocument("example:imports", "ccgo.mod");
  workspace.open(id);
  workspace.update("module personal\n");
  const copy = workspace.applyExample(id, examples.imports.files["ccgo.mod"], true);
  assert.equal(workspace.documents[copy].filename, "ccgo-copy.mod");
  assert.equal(workspace.source(copy), "module personal\n");
  assert.equal(workspace.source(), examples.imports.files["ccgo.mod"]);
});

test("retiring an untouched example removes it and returns to the tutorial", async () => {
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(examples);
  workspace.open("example:identity");
  await workspace.updateExamples({ tutorial }, { identity: [] });
  workspace.addExamples({ tutorial });
  assert.equal(workspace.documents["example:identity"], undefined);
  assert.deepEqual(workspace.tabs, ["example:tutorial"]);
  assert.equal(workspace.active, "example:tutorial");
  assert.equal(workspace.lastLoose, "example:tutorial");
});

test("retiring another example does not recreate a deleted tutorial", async () => {
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(examples);
  workspace.remove("example:tutorial");
  workspace.open("example:identity");
  await workspace.updateExamples({ tutorial }, { identity: [] });
  workspace.addExamples({ tutorial });
  assert.equal(workspace.documents["example:tutorial"], undefined);
  assert.equal(workspace.active, null);
});

test("retired examples with completed proofs become personal documents", async () => {
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(examples);
  workspace.open("example:identity");
  workspace.update("var proof int = 42\n", { cursorState: [7] });
  await workspace.updateExamples({ tutorial }, { identity: [] });
  assert.equal(workspace.active, "example:identity");
  assert.equal(workspace.source(), "var proof int = 42\n");
  assert.equal(workspace.document.example, "");
  assert.deepEqual(workspace.document.view, { cursorState: [7] });
  const restored = new Workspace(workspace.snapshot(), null, tutorial);
  await restored.updateExamples({ tutorial }, { identity: [] });
  assert.equal(restored.active, "example:identity");
  assert.equal(restored.source(), "var proof int = 42\n");
});

test("retirement recognizes old originals by hash and preserves unknown versions", async () => {
  const old = "var proof int = ?\n";
  const digest = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(old));
  const retired = { identity: [Buffer.from(digest).toString("hex")] };
  const original = new Workspace(null, { source: old, example: "identity", filename: "identity.ccgo" }, tutorial);
  await original.updateExamples({ tutorial }, retired);
  original.addExamples({ tutorial });
  assert.equal(original.active, "example:tutorial");
  assert.equal(original.documents["example:identity"], undefined);
  const edited = new Workspace(null, { source: old + "// My notes\n", example: "identity", filename: "identity.ccgo" }, tutorial);
  await edited.updateExamples({ tutorial }, retired);
  assert.equal(edited.source(), old + "// My notes\n");
  assert.equal(edited.document.example, "");
});
