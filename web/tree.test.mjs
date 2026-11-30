import test from "node:test";
import assert from "node:assert/strict";
import { Workspace } from "./workspace.mjs";
import { workspaceTree, treeFolders, documentNode, documentModule, folderEntries, createTreeFile, createTreeFolder, removeTreeFolder } from "./tree.mjs";

const tutorial = { filename: "tutorial.ccgo", example: "tutorial", source: "package tutorial\n" };
const examples = { tutorial, riemann: { files: {
  "ccgo.mod": "module example.com/riemann\n", "main.ccgo": "package riemann\n",
  "logic/p.ccgo": "package logic\nconst proof int = ?\n",
} } };
function setup() {
  const workspace = new Workspace(null, null, tutorial);
  workspace.addExamples(examples);
  return workspace;
}
const findFolder = (workspace, path) => treeFolders(workspaceTree(workspace)).find(folder => folder.path === path);

test("one tree contains ordinary directories, loose files and visible module files", () => {
  const workspace = setup(), personal = workspace.addLoose("notes.ccgo", "// mine\n");
  const tree = workspaceTree(workspace);
  assert.equal(tree.label, "workspace");
  assert.deepEqual(tree.children.map(node => node.label), ["examples", "notes.ccgo"]);
  assert.equal(documentNode(tree, personal).path, "notes.ccgo");
  assert.equal(documentNode(tree, "example:tutorial").path, "examples/tutorial.ccgo");
  assert.equal(documentNode(tree, "project:example:riemann:ccgo.mod").path, "examples/riemann/ccgo.mod");
});

test("creation uses the chosen folder and preserves personal additions to examples", () => {
  const workspace = setup();
  workspace.open("project:example:riemann:main.ccgo");
  workspace.open("example:tutorial");
  const standalone = createTreeFile(workspace, findFolder(workspace, ""), "test");
  assert.equal(workspace.documents[standalone].projectId, undefined);
  assert.equal(workspace.documents[standalone].filename, "test.ccgo");
  const personal = createTreeFile(workspace, findFolder(workspace, "examples"), "my-example");
  assert.equal(workspace.documents[personal].example, "");
  const extra = createTreeFile(workspace, findFolder(workspace, "examples/riemann/logic"), "extra");
  assert.equal(workspace.documents[extra].filename, "logic/extra.ccgo");
  assert.equal(workspace.source(extra), "package logic\n\n");
  const nested = createTreeFile(workspace, findFolder(workspace, ""), "examples/riemann/logic/nested");
  assert.equal(workspace.documents[nested].projectId, "example:riemann");
  assert.equal(documentNode(workspaceTree(workspace), nested).path, "examples/riemann/logic/nested.ccgo");
  assert.throws(() => createTreeFile(workspace, findFolder(workspace, ""), "test.ccgo/no"), /is a file/);
  assert.throws(() => createTreeFile(workspace, findFolder(workspace, "examples/riemann"), "logic/extra"), /already exists/);
  assert.throws(() => createTreeFile(workspace, findFolder(workspace, "examples/riemann"), "../escape"), /relative filename/);
  const restored = new Workspace(JSON.parse(JSON.stringify(workspace.snapshot())), null, tutorial);
  restored.addExamples(examples);
  assert.equal(documentNode(workspaceTree(restored), personal).path, "examples/my-example.ccgo");
  assert.equal(restored.source(extra), "package logic\n\n");
});

test("folder exports contain the current text, subdirectories, manifests and every same-name file", () => {
  const workspace = setup();
  workspace.open("project:example:riemann:logic/p.ccgo");
  workspace.update("package logic\nconst proof int = 42\n");
  workspace.addLoose("notes.ccgo", "// α\r\n");
  workspace.addLoose("notes.ccgo", "// β\n");
  const entries = folderEntries(workspace, workspaceTree(workspace));
  const files = Object.fromEntries(entries.map(entry => [entry.name, entry.source]));
  assert.equal(entries.length, Object.keys(files).length);
  assert.equal(files["workspace/examples/riemann/ccgo.mod"], examples.riemann.files["ccgo.mod"]);
  assert.equal(files["workspace/examples/riemann/logic/p.ccgo"], "package logic\nconst proof int = 42\n");
  assert.equal(files["workspace/notes.ccgo"], "// α\r\n");
  assert.equal(files["workspace/notes (2).ccgo"], "// β\n");
  assert.deepEqual(folderEntries(workspace, findFolder(workspace, "examples/riemann/logic")), [
    { name: "logic/", source: "" }, { name: "logic/p.ccgo", source: "package logic\nconst proof int = 42\n" },
  ]);
});

test("empty folders can be created inside any selected folder, restored, exported and deleted", () => {
  const workspace = setup();
  const key = createTreeFolder(workspace, findFolder(workspace, "examples/riemann"), "practice/empty");
  createTreeFolder(workspace, findFolder(workspace, ""), "notes");
  assert.throws(() => createTreeFolder(workspace, findFolder(workspace, ""), "notes"), /already exists/);
  assert.throws(() => createTreeFolder(workspace, findFolder(workspace, "examples/riemann"), "main.ccgo/nested"), /is a file/);
  assert.throws(() => createTreeFolder(workspace, findFolder(workspace, ""), "../escape"), /relative filename/);
  const restored = new Workspace(JSON.parse(JSON.stringify(workspace.snapshot())), null, tutorial);
  restored.addExamples(examples);
  const empty = findFolder(restored, "examples/riemann/practice/empty");
  assert.equal(empty.key, key);
  assert.deepEqual(folderEntries(restored, empty), [{ name: "empty/", source: "" }]);
  assert.deepEqual(findFolder(restored, "notes").children, []);
  assert.throws(() => removeTreeFolder(restored, findFolder(restored, "examples/riemann/practice")), /not empty/);
  assert.throws(() => removeTreeFolder(restored, workspaceTree(restored)), /root cannot/);
  removeTreeFolder(restored, empty);
  const again = new Workspace(JSON.parse(JSON.stringify(restored.snapshot())), null, tutorial);
  again.addExamples(examples);
  assert.equal(findFolder(again, "examples/riemann/practice/empty"), undefined);
  assert.deepEqual(findFolder(again, "examples/riemann/practice").children, []);
});

test("deleting the last file leaves an empty folder; deleting bundled folders persists", () => {
  const workspace = setup();
  const file = createTreeFile(workspace, findFolder(workspace, ""), "own/nested/file");
  workspaceTree(workspace);
  workspace.remove(file);
  assert.deepEqual(findFolder(workspace, "own/nested").children, []);
  removeTreeFolder(workspace, findFolder(workspace, "own/nested"));
  assert.deepEqual(findFolder(workspace, "own").children, []);
  const project = workspace.projects["example:riemann"];
  for (const name of Object.keys(project.files)) workspace.remove(workspace.projectDocument(project.id, name));
  removeTreeFolder(workspace, findFolder(workspace, "examples/riemann/logic"));
  removeTreeFolder(workspace, findFolder(workspace, "examples/riemann"));
  const restored = new Workspace(JSON.parse(JSON.stringify(workspace.snapshot())), null, tutorial);
  restored.addExamples(examples);
  assert.equal(findFolder(restored, "examples/riemann"), undefined);
  assert.deepEqual(findFolder(restored, "own").children, []);
  restored.remove("example:tutorial");
  removeTreeFolder(restored, findFolder(restored, "examples"));
  const again = new Workspace(JSON.parse(JSON.stringify(restored.snapshot())), null, tutorial);
  again.addExamples(examples);
  assert.equal(findFolder(again, "examples"), undefined);
  createTreeFolder(again, workspaceTree(again), "examples/custom");
  assert.deepEqual(findFolder(again, "examples").children.map(node => node.label), ["custom"]);
});

test("deleted originals, manifests and custom files stay deleted after reload and can be recreated", () => {
  const workspace = setup(), id = "project:example:riemann:logic/p.ccgo";
  const personal = createTreeFile(workspace, findFolder(workspace, "examples/riemann"), "own");
  workspace.open(id);
  for (const file of [id, "project:example:riemann:ccgo.mod", "example:tutorial", personal]) workspace.remove(file);
  const restored = new Workspace(JSON.parse(JSON.stringify(workspace.snapshot())), null, tutorial);
  restored.addExamples(examples);
  for (const file of [id, "project:example:riemann:ccgo.mod", "example:tutorial", personal])
    assert.equal(restored.documents[file], undefined);
  const fresh = createTreeFile(restored, findFolder(restored, "examples/riemann"), "ccgo.mod");
  assert.equal(restored.documents[fresh].filename, "ccgo.mod");
  assert.equal(restored.source(fresh), "module playground\n");
  assert.equal(restored.deleted[fresh], undefined);
  const again = new Workspace(JSON.parse(JSON.stringify(restored.snapshot())), null, tutorial);
  again.addExamples(examples);
  assert.equal(again.source(fresh), "module playground\n");
});

test("module membership follows the nearest manifest, including ordinary root files", () => {
  const workspace = setup();
  const main = workspace.addLoose("main.ccgo", "package main\n");
  assert.equal(documentModule(workspace, main), null);
  const manifest = createTreeFile(workspace, findFolder(workspace, ""), "ccgo.mod");
  const dependency = workspace.addLoose("logic/p.ccgo", "package logic\n");
  let module = documentModule(workspace, main);
  assert.equal(module.path, "");
  assert.equal(module.filename, "main.ccgo");
  assert.equal(module.files["logic/p.ccgo"], "package logic\n");
  assert.equal(module.files["examples/riemann/main.ccgo"], undefined);
  assert.equal(documentModule(workspace, "project:example:riemann:main.ccgo").path, "examples/riemann");
  workspace.remove(dependency);
  assert.equal(documentModule(workspace, main).files["logic/p.ccgo"], undefined);
  workspace.remove(manifest);
  assert.equal(documentModule(workspace, main), null);
});

test("display paths stay stable when another same-name file is deleted or a folder is added", () => {
  const workspace = setup();
  const first = workspace.addLoose("proof.ccgo", "package main\nconst a = 1\n");
  const second = workspace.addLoose("proof.ccgo", "package main\nconst b = 2\n");
  assert.equal(documentNode(workspaceTree(workspace), second).path, "proof (2).ccgo");
  workspace.remove(first);
  workspace.addProject({ "ccgo.mod": "module other\n", "main.ccgo": "package main\n" }, "proof (2).ccgo");
  assert.equal(documentNode(workspaceTree(workspace), second).path, "proof (2).ccgo");
  const restored = new Workspace(JSON.parse(JSON.stringify(workspace.snapshot())), null, tutorial);
  restored.addExamples(examples);
  assert.equal(documentNode(workspaceTree(restored), second).path, "proof (2).ccgo");
});

test("tutorial modules preserve edited legacy documents, IDs and independent module boundaries", async () => {
  const bundled = { ...tutorial, module: "example.com/tutorial" };
  const workspace = new Workspace(null, null, tutorial);
  workspace.update("package tutorial\n// my notes\n");
  workspace.addExamples({ tutorial: bundled });
  assert.equal(workspace.active, "example:tutorial");
  assert.equal(workspace.source(), "package tutorial\n// my notes\n");
  assert.equal(documentNode(workspaceTree(workspace), workspace.active).path, "examples/tutorial/tutorial.ccgo");
  const rootManifest = createTreeFile(workspace, findFolder(workspace, ""), "ccgo.mod");
  assert.equal(documentModule(workspace, workspace.active).path, "examples/tutorial");
  const restored = new Workspace(JSON.parse(JSON.stringify(workspace.snapshot())), null, tutorial);
  await restored.updateExamples({ tutorial: bundled });
  restored.addExamples({ tutorial: bundled });
  assert.equal(restored.source(), "package tutorial\n// my notes\n");
  restored.remove(rootManifest);
  assert.equal(restored.source(), "package tutorial\n// my notes\n");
  const fresh = new Workspace(null, null, tutorial);
  fresh.addExamples({ tutorial: bundled });
  const updated = { ...bundled, source: "package tutorial\nconst next = 42\n" };
  await fresh.updateExamples({ tutorial: updated });
  fresh.addExamples({ tutorial: updated });
  assert.equal(fresh.source(), updated.source);
  const renamed = new Workspace({ documents: {
    "example:tutorial": { id: "example:tutorial", filename: "my-proof.ccgo", example: "tutorial", source: "package tutorial\n// keep this\n" },
  }, tabs: ["example:tutorial"], active: "example:tutorial" }, null, tutorial);
  renamed.addExamples({ tutorial: bundled });
  assert.equal(renamed.source(), "package tutorial\n// keep this\n");
  assert.equal(documentNode(workspaceTree(renamed), renamed.active).path, "examples/tutorial/my-proof.ccgo");
});

test("keeping an example copy does not add its declarations to a workspace-root module", () => {
  const workspace = setup();
  createTreeFile(workspace, findFolder(workspace, ""), "ccgo.mod");
  const main = workspace.addLoose("main.ccgo", "package main\n");
  workspace.open("example:tutorial");
  const copy = workspace.applyExample("example:tutorial", tutorial.source, true);
  assert.ok(workspace.documents[copy].projectId);
  assert.equal(documentModule(workspace, main).files["tutorial-copy.ccgo"], undefined);
  assert.equal(workspace.source(copy), tutorial.source);
});
