import test from "node:test";
import assert from "node:assert/strict";
import { documentPath, locationFragment, resolveFragment } from "./navigation.mjs";
import { Workspace } from "./workspace.mjs";

function workspace() {
  const tutorial = { source: "package tutorial", filename: "tutorial.ccgo", example: "tutorial" };
  const result = new Workspace(null, null, tutorial);
  result.addExamples({
    tutorial,
    riemann: { files: { "riemann.ccgo": "package riemann", "real/real.ccgo": "package real" } },
    imports: { files: { "main.ccgo": "package demo" } },
  });
  return result;
}

test("built-in links use stable paths and one-based cursor positions", () => {
  const files = workspace();
  const location = { id: "project:example:riemann:riemann.ccgo", selection: [40, 12, 40, 12] };
  const fragment = locationFragment(files, location);
  assert.equal(fragment, "#file=riemann/riemann.ccgo&line=40&column=12");
  assert.deepEqual(resolveFragment(files, fragment), { location });
  assert.deepEqual(resolveFragment(files, "#file=riemann.ccgo&line=40&column=12"), { location });
  assert.equal(locationFragment(files, { id: null, selection: null }), "#");
});

test("dependencies and backward selections survive link round trips", () => {
  const files = workspace();
  const location = { id: "project:example:riemann:real/real.ccgo", selection: [12, 20, 10, 3] };
  const fragment = locationFragment(files, location);
  assert.equal(fragment, "#file=riemann/real/real.ccgo&line=10&column=3&anchorLine=12&anchorColumn=20");
  assert.deepEqual(resolveFragment(files, fragment), { location });
  assert.deepEqual(resolveFragment(files, "#file=riemann/real/real.ccgo&line=5").location.selection, [5, 1, 5, 1]);
});

test("old ID links resolve while new links distinguish personal files and projects", () => {
  const files = workspace();
  const old = "project:example:riemann:riemann.ccgo";
  assert.equal(resolveFragment(files, `#file=${encodeURIComponent(old)}`).location.id, old);
  const project = files.addProject({ "main.ccgo": "package mine" }, "mine");
  const id = files.projectDocument(project.id, "main.ccgo");
  assert.equal(documentPath(files, files.documents[id]), `projects/${project.id}/main.ccgo`);
  assert.equal(resolveFragment(files, locationFragment(files, { id })).location.id, id);
  const loose = files.addLoose("Überblick + Beweis.ccgo", "package notes", "", "my-notes");
  assert.equal(resolveFragment(files, locationFragment(files, { id: loose })).location.id, loose);
  assert.match(resolveFragment(files, "#file=main.ccgo").error, /ambiguous/);
});

test("missing files and invalid positions are reported without choosing an unrelated file", () => {
  const files = workspace();
  assert.match(resolveFragment(files, "#file=missing.ccgo").error, /not in this workspace/);
  for (const coordinate of ["line=0", "line=-2", "column=2.5", "line=abc", "line=99999999999999999999"])
    assert.match(resolveFragment(files, `#file=tutorial.ccgo&${coordinate}`).error, /positive/);
  assert.deepEqual(resolveFragment(files, ""), {});
});
