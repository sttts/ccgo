import test from "node:test";
import assert from "node:assert/strict";
import { mkdtemp, mkdir, writeFile, readFile, rm, stat } from "node:fs/promises";
import { spawnSync } from "node:child_process";
import os from "node:os";
import path from "node:path";
import { pathToFileURL, fileURLToPath } from "node:url";
import { libraryVersion, libraryInputs } from "../scripts/lean/library-version.mjs";
import { downloadLibrary } from "../scripts/lean/library-assets.mjs";
import { leanAssetVersion } from "./lean-library.mjs";
import { alignCore } from "../scripts/lean/align-core.mjs";

async function temporary(t) {
  const directory = await mkdtemp(path.join(os.tmpdir(), "ccgo-lean-build-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  return directory;
}

test("the pinned SDK checks public payloads, replaces interpreted code and preserves native proof bodies", async t => {
  const directory = await temporary(t);
  const native = path.join(directory, "native"), browser = path.join(directory, "browser");
  await Promise.all([mkdir(native), mkdir(browser)]);
  const runtime = JSON.parse(await readFile(new URL("lean-runtime.json", import.meta.url)));
  const canonical = Buffer.alloc(100);
  canonical.write("olean"); canonical[5] = 2; canonical.write(runtime.leanCommit, 40);
  const bootstrap = Buffer.from(canonical);
  bootstrap.write("a".repeat(40), 40);
  for (const name of ["Std.olean", "Lean.olean"]) {
    await writeFile(path.join(browser, name), canonical);
    await writeFile(path.join(native, name), bootstrap);
  }
  await writeFile(path.join(browser, "Std.olean"), bootstrap);
  await assert.rejects(alignCore(native, browser), /does not match the pinned compiler/);
  assert.deepEqual(await readFile(path.join(native, "Lean.olean")), bootstrap);
  await writeFile(path.join(browser, "Std.olean"), canonical);
  const changed = Buffer.from(bootstrap); changed[84] = 1;
  await writeFile(path.join(native, "Std.olean"), changed);
  await assert.rejects(alignCore(native, browser), /declaration payloads differ/);
  assert.deepEqual(await readFile(path.join(native, "Lean.olean")), bootstrap);
  await writeFile(path.join(native, "Std.olean"), bootstrap);
  await writeFile(path.join(browser, "Lean.ir"), canonical);
  await writeFile(path.join(native, "Lean.ir"), changed);
  await writeFile(path.join(native, "Lean.olean.private"), bootstrap);
  await writeFile(path.join(native, "Lean.olean.server"), bootstrap);
  await alignCore(native, browser);
  assert.deepEqual(await readFile(path.join(native, "Lean.olean")), canonical);
  assert.deepEqual(await readFile(path.join(native, "Lean.ir")), canonical);
  assert.deepEqual(await readFile(path.join(native, "Lean.olean.private")), bootstrap);
  assert.deepEqual(await readFile(path.join(native, "Lean.olean.server")), bootstrap);
});

test("library identity ignores editor changes but versions dependency and import-parser changes", async t => {
  const directory = await temporary(t);
  for (const name of libraryInputs) {
    await mkdir(path.dirname(path.join(directory, name)), { recursive: true });
    await writeFile(path.join(directory, name), name);
  }
  const root = pathToFileURL(directory + "/");
  const original = await libraryVersion(root);
  for (const name of ["web/index.js", "web/languages.mjs", "web/lean-check.lean", "scripts/lean/build-editor.mjs"])
    await writeFile(path.join(directory, name), "changed editor");
  assert.equal((await libraryVersion(root)).id, original.id);
  await writeFile(path.join(directory, "scripts/lean/mathlib.patch"), "corrected proofs");
  const patched = await libraryVersion(root);
  assert.notEqual(patched.id, original.id);
  assert.notEqual(leanAssetVersion("runtime", original.id), leanAssetVersion("runtime", patched.id));
  await writeFile(path.join(directory, "web/lean-syntax.mjs"), "changed import syntax");
  assert.notEqual((await libraryVersion(root)).id, patched.id);
});

async function fakeLake(t, mode) {
  const directory = await temporary(t);
  const bin = path.join(directory, "bin");
  await mkdir(bin);
  const damaged = path.join(directory, ".lake/build/lib/lean/Bad.olean");
  await mkdir(path.dirname(damaged), { recursive: true });
  if (mode === "wrap") {
    const bytes = Buffer.alloc(0x20000);
    bytes.write("olean"); bytes[5] = 2; bytes.writeUInt32LE(0xffff0000, 80);
    await writeFile(damaged, bytes);
  } else await writeFile(damaged, "interrupted write");
  await writeFile(path.join(bin, "lake"), `#!${process.execPath}
import fs from "node:fs";
fs.appendFileSync("calls", JSON.stringify(process.argv.slice(2)) + "\\n");
console.log("[DEBUG:N] hidden frontend debug");
if (process.env.CCGO_FAKE_LAKE_MODE === "proof") { console.log("error: unsolved proof goal"); process.exit(1); }
if (process.argv[2] === "env" && process.argv[3] === "leanchecker") {
  if (process.env.CCGO_FAKE_LAKE_MODE === "kernel") { console.log("kernel replay failed"); process.exit(1); }
  process.exit(0);
}
if (process.argv[2] === "env") {
  const bytes = fs.readFileSync(".lake/build/lib/lean/Bad.olean");
  bytes.writeUInt32LE(0x10000000, 80); fs.writeFileSync(".lake/build/lib/lean/Bad.olean", bytes); process.exit(0);
}
if (fs.existsSync(".lake/build/lib/lean/Bad.olean")) {
  if (process.env.CCGO_FAKE_LAKE_MODE === "wrap" && fs.readFileSync(".lake/build/lib/lean/Bad.olean").readUInt32LE(80) === 0x10000000) process.exit(0);
  console.log("failed to read '" + process.cwd() + "/.lake/build/lib/lean/Bad.olean': invalid cached output"); process.exit(1);
}
`, { mode: 0o755 });
  const result = spawnSync(process.execPath, [fileURLToPath(new URL("../scripts/lean/run-lake.mjs", import.meta.url)), directory], {
    encoding: "utf8", env: { ...process.env, PATH: bin + path.delimiter + process.env.PATH, CCGO_FAKE_LAKE_MODE: mode },
  });
  const calls = (await readFile(path.join(directory, "calls"), "utf8")).trim().split("\n").map(JSON.parse);
  return { directory, damaged, result, calls };
}

test("Lake repairs an unreadable cached output once and still builds the entire library", async t => {
  const { damaged, result, calls } = await fakeLake(t, "damaged");
  assert.equal(result.status, 0, result.stderr);
  assert.equal(calls.length, 5);
  assert.deepEqual(calls.at(-3), ["build", "+MathlibTest.Simproc.Divisors"]);
  assert.deepEqual(calls.at(-2), ["build", "Mathlib"]);
  assert.deepEqual(calls.at(-1), ["env", "leanchecker", "--fresh", "Mathlib"]);
  await assert.rejects(stat(damaged), { code: "ENOENT" });
  assert(!result.stdout.includes("hidden frontend debug"));
});

test("wrapped 32-bit module addresses use checked reserialization instead of deleting the module", async t => {
  const { damaged, result, calls } = await fakeLake(t, "wrap");
  assert.equal(result.status, 0, result.stderr);
  assert(calls.some(args => args[0] === "env" && args[1] === "lean" && args[2].endsWith(".lean")));
  assert((await stat(damaged)).isFile());
  assert.deepEqual(calls.at(-2), ["build", "Mathlib"]);
  assert.deepEqual(calls.at(-1), ["env", "leanchecker", "--fresh", "Mathlib"]);
});

test("a failed fresh kernel replay blocks publication even after all Lake targets succeed", async t => {
  const { result, calls } = await fakeLake(t, "kernel");
  assert.equal(result.status, 1);
  assert.deepEqual(calls.at(-2), ["build", "Mathlib"]);
  assert.deepEqual(calls.at(-1), ["env", "leanchecker", "--fresh", "Mathlib"]);
  assert(result.stdout.includes("kernel replay failed"));
  assert(!result.stdout.includes("Fresh Mathlib kernel replay passed"));
});

test("a failed proof stops the preflight with failure and is never hidden by a cache retry", async t => {
  const { damaged, result, calls } = await fakeLake(t, "proof");
  assert.equal(result.status, 1);
  assert.equal(calls.length, 1);
  assert(result.stdout.includes("unsolved proof goal"));
  assert((await stat(damaged)).isFile());
});

test("a matching full library cache needs no release fetch; incompatible provenance is rejected", async t => {
  const directory = await temporary(t);
  const id = (await libraryVersion()).id;
  const runtime = JSON.parse(await readFile(new URL("lean-runtime.json", import.meta.url)));
  const mathlib = JSON.parse(await readFile(new URL("lean-mathlib.json", import.meta.url)));
  await mkdir(path.join(directory, "modules"));
  await writeFile(path.join(directory, "runtime.json"), JSON.stringify({ libraryID: id, leanCommit: runtime.leanCommit, mathlibCommit: mathlib.commit, moduleCatalog: true }));
  const manifest = { leanCommit: runtime.leanCommit, mathlibCommit: mathlib.commit, fullMathlib: true };
  await writeFile(path.join(directory, "modules/manifest.json"), JSON.stringify(manifest));
  const original = globalThis.fetch;
  t.after(() => { globalThis.fetch = original; });
  globalThis.fetch = () => { throw new Error("Unexpected download"); };
  await downloadLibrary("browser", directory);
  await writeFile(path.join(directory, "modules/manifest.json"), JSON.stringify({ ...manifest, leanCommit: "wrong compiler" }));
  globalThis.fetch = async () => new Response(JSON.stringify({ id: "wrong source revision" }));
  await assert.rejects(downloadLibrary("browser", directory), /does not match these pinned sources/);
});
