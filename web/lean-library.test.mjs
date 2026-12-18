import test from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { gzipSync } from "node:zlib";
import { LeanLibrary, leanLibraryPlan } from "./lean-library.mjs";

test("library planning resolves shared dependencies and preserves unrelated modules", () => {
  const manifest = { modules: { Init: { core: true, imports: [] }, Base: { imports: ["Init"] }, Left: { imports: ["Base"] }, Right: { imports: ["Base"] }, Unrelated: { imports: ["Missing"] } } };
  assert.deepEqual(leanLibraryPlan(manifest, ["Left", "Right"]).map(module => module.name), ["Base", "Left", "Right"]);
  assert.deepEqual(leanLibraryPlan(manifest, ["Right"], name => name === "Base").map(module => module.name), ["Right"]);
  assert.deepEqual(leanLibraryPlan(manifest, ["Left"], name => name === "Left").map(module => module.name), ["Base"]);
  assert.throws(() => leanLibraryPlan(manifest, ["Missing"]), /does not contain Missing/);
  manifest.modules.Base.imports.push("Left");
  assert.throws(() => leanLibraryPlan(manifest, ["Left"]), /Cyclic library import/);
});

test("the library loader checks compiler identity and integrity before installing artifacts", async () => {
  const bytes = Buffer.from("a compiled module and its IR"), compressed = gzipSync(bytes);
  const hash = createHash("sha256").update(compressed).digest("hex");
  const module = { imports: [], file: hash + ".pack", sha256: hash, bytes: bytes.length, compressedBytes: compressed.length,
    files: [{ path: "Mathlib/Example.olean", offset: 0, bytes: bytes.length }] };
  const manifest = { format: 1, leanCommit: "compiler", fullMathlib: true, modules: { "Mathlib.Example": module, "Mathlib.Other": module } };
  const requests = [], writes = [];
  let corrupt = true;
  const loader = new LeanLibrary({ base: "https://example.test/", leanCommit: "compiler", available: () => false, progress: () => {},
    fetchBytes: async url => { requests.push(url); return url.endsWith("manifest.json") ? Buffer.from(JSON.stringify(manifest)) : corrupt ? Buffer.from("corrupt") : compressed; },
    writeFile: (name, data) => writes.push({ name, data: Buffer.from(data) }),
  });
  await assert.rejects(loader.load(["Mathlib.Example"]), /Checksum mismatch/);
  assert.equal(writes.length, 0);
  corrupt = false;
  await loader.load(["Mathlib.Example"]);
  await loader.load(["Mathlib.Example"]);
  assert.deepEqual(writes, [{ name: "Mathlib/Example.olean", data: bytes }]);
  assert.equal(requests.length, 3);
  loader.leanCommit = "another compiler";
  loader.manifest = null;
  await assert.rejects(loader.load(["Mathlib.Other"]), /does not match this compiler/);
});
