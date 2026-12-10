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
import { checkCoreABI, isCoreArtifact } from "../scripts/lean/core-abi.mjs";

async function temporary(t) {
  const directory = await mkdtemp(path.join(os.tmpdir(), "ccgo-lean-build-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  return directory;
}

function moduleHeader(commit = "a".repeat(40)) {
  const bytes = Buffer.alloc(100);
  bytes.write("olean"); bytes[5] = 2; bytes.write(commit, 40);
  return bytes;
}

test("core ABI checks ignore descriptive commits but reject changed payloads and Shell formats", async t => {
  const directory = await temporary(t);
  const native = path.join(directory, "native"), sdk = path.join(directory, "sdk");
  await Promise.all([mkdir(path.join(native, "Lean"), { recursive: true }), mkdir(path.join(sdk, "Lean"), { recursive: true })]);
  const original = moduleHeader();
  const browser = Buffer.from(original); browser.write("b".repeat(40), 40);
  await writeFile(path.join(native, "Std.olean"), original);
  await writeFile(path.join(sdk, "Std.olean"), browser);
  await writeFile(path.join(sdk, "Leanc.olean"), "not a published library module");
  assert(!isCoreArtifact("Leanc"));
  assert(isCoreArtifact("Lean.Compiler.IR"));
  await checkCoreABI(native, sdk);
  const changed = Buffer.from(browser); changed[84] = 1;
  await writeFile(path.join(sdk, "Std.olean"), changed);
  await assert.rejects(checkCoreABI(native, sdk), /public core ABI differs/);
  await writeFile(path.join(sdk, "Std.olean"), browser);
  await writeFile(path.join(native, "Lean/Shell.olean"), original);
  await writeFile(path.join(sdk, "Lean/Shell.olean"), changed);
  await checkCoreABI(native, sdk);
  changed[6] = 1;
  await writeFile(path.join(sdk, "Lean/Shell.olean"), changed);
  await assert.rejects(checkCoreABI(native, sdk), /serialization differs/);
});

test("the packager rejects unverified compiler executables instead of publishing them", async t => {
  const directory = await temporary(t);
  const workspace = path.join(directory, "workspace"), toolchain = path.join(directory, "toolchain");
  const sdk = path.join(directory, "sdk");
  await Promise.all([mkdir(workspace), mkdir(path.join(toolchain, "source/src/lake"), { recursive: true }), mkdir(sdk)]);
  await writeFile(path.join(workspace, "lake-manifest.json"), JSON.stringify({ packages: [] }));
  await writeFile(path.join(workspace, "Mathlib.lean"), "module\nimport Leanc\n");
  await writeFile(path.join(toolchain, "source/src/Leanc.lean"), "module\nimport Init\n");
  await writeFile(path.join(sdk, "Init.olean"), moduleHeader());
  const result = spawnSync(process.execPath, [fileURLToPath(new URL("../scripts/lean/package-mathlib.mjs", import.meta.url)), workspace, toolchain, sdk, path.join(directory, "output")], { encoding: "utf8" });
  assert.notEqual(result.status, 0);
  assert(result.stderr.includes("Compiler executable is outside the checked browser library: Leanc"), result.stderr);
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
  await writeFile(path.join(directory, "lake-manifest.json"), JSON.stringify({ packages: [{ name: "batteries" }, { name: "unused" }] }));
  const packageOutput = path.join(directory, ".lake/packages/batteries/.lake/build/lib/lean");
  await mkdir(packageOutput, { recursive: true });
  await writeFile(path.join(packageOutput, "Batteries.olean"), "compiled package");
  const core = moduleHeader();
  for (const name of ["Init", "Std", "Lean", "Lake"]) await writeFile(path.join(directory, name + ".olean"), core);
  await writeFile(path.join(directory, "Batteries.olean"), "upstream package that must not shadow our build");
  const damaged = path.join(directory, ".lake/build/lib/lean/Bad.olean");
  await mkdir(path.dirname(damaged), { recursive: true });
  await writeFile(path.join(path.dirname(damaged), "Mathlib.olean"), "compiled Mathlib root");
  if (mode === "many") for (let i = 0; i < 205; i++)
    await writeFile(path.join(path.dirname(damaged), `Extra${String(i).padStart(3, "0")}.olean`), "compiled module");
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
if (process.argv[2] === "env") {
  const helper = fs.readFileSync(process.argv[4], "utf8");
  if (helper.includes("runSDKChecks")) {
    const args = [...helper.matchAll(/r#"(.*?)"#/g)].map(match => match[1]);
    fs.appendFileSync("audits", JSON.stringify(args.slice(1)) + "\\n");
    if (process.env.CCGO_FAKE_LAKE_MODE === "kernel") { console.log("kernel replay failed"); process.exit(1); }
    if (process.env.CCGO_FAKE_LAKE_MODE === "compatibility") { console.log("SDK proof-body replay failed"); process.exit(1); }
    process.exit(0);
  }
  const bytes = fs.readFileSync(".lake/build/lib/lean/Bad.olean");
  bytes.writeUInt32LE(0x10000000, 80); fs.writeFileSync(".lake/build/lib/lean/Bad.olean", bytes); process.exit(0);
}
if (fs.existsSync(".lake/build/lib/lean/Bad.olean")) {
  if (process.env.CCGO_FAKE_LAKE_MODE === "wrap" && fs.readFileSync(".lake/build/lib/lean/Bad.olean").readUInt32LE(80) === 0x10000000) process.exit(0);
  console.log("failed to read '" + process.cwd() + "/.lake/build/lib/lean/Bad.olean': invalid cached output"); process.exit(1);
}
`, { mode: 0o755 });
  const result = spawnSync(process.execPath, [fileURLToPath(new URL("../scripts/lean/run-lake.mjs", import.meta.url)), directory, directory, directory, path.join(directory, "Reference.olean")], {
    encoding: "utf8", env: { ...process.env, PATH: bin + path.delimiter + process.env.PATH, CCGO_FAKE_LAKE_MODE: mode },
  });
  const calls = (await readFile(path.join(directory, "calls"), "utf8")).trim().split("\n").map(JSON.parse);
  return { directory, damaged, result, calls };
}

test("Lake repairs an unreadable cached output once and still builds the entire library", async t => {
  const { directory, damaged, result, calls } = await fakeLake(t, "damaged");
  assert.equal(result.status, 0, result.stderr);
  assert.equal(calls.length, 5);
  assert.deepEqual(calls.at(-3), ["build", "+MathlibTest.Simproc.Divisors"]);
  assert.deepEqual(calls.at(-2), ["build", "Mathlib"]);
  assert.deepEqual(calls.at(-1).slice(0, 2), ["env", "lean"]);
  await assert.rejects(stat(damaged), { code: "ENOENT" });
  assert(!result.stdout.includes("hidden frontend debug"));
  assert.deepEqual(JSON.parse((await readFile(path.join(directory, "audits"), "utf8")).trim()), ["Batteries", "Mathlib"]);
});

test("wrapped 32-bit module addresses use checked reserialization instead of deleting the module", async t => {
  const { damaged, result, calls } = await fakeLake(t, "wrap");
  assert.equal(result.status, 0, result.stderr);
  assert(calls.some(args => args[0] === "env" && args[1] === "lean" && args[2].endsWith(".lean")));
  assert((await stat(damaged)).isFile());
  assert.deepEqual(calls.at(-2), ["build", "Mathlib"]);
});

test("parallel SDK batches audit every compiled module exactly once, including the final short batch", async t => {
  const { directory, result } = await fakeLake(t, "many");
  assert.equal(result.status, 0, result.stderr);
  const modules = (await readFile(path.join(directory, "audits"), "utf8")).trim().split("\n").flatMap(JSON.parse);
  const expected = ["Batteries", "Mathlib", ...Array.from({ length: 205 }, (_, i) => `Extra${String(i).padStart(3, "0")}`)];
  assert.deepEqual(modules.sort(), expected.sort());
});

test("SDK proof-body incompatibility blocks publication after a successful library build", async t => {
  const { result, calls } = await fakeLake(t, "compatibility");
  assert.equal(result.status, 1);
  assert.deepEqual(calls.at(-2), ["build", "Mathlib"]);
  assert.deepEqual(calls.at(-1).slice(0, 2), ["env", "lean"]);
  assert(result.stdout.includes("SDK proof-body replay failed"));
});

test("a failed fresh kernel replay blocks publication even after all Lake targets succeed", async t => {
  const { result, calls } = await fakeLake(t, "kernel");
  assert.equal(result.status, 1);
  assert.deepEqual(calls.at(-2), ["build", "Mathlib"]);
  assert.deepEqual(calls.at(-1).slice(0, 2), ["env", "lean"]);
  assert(result.stdout.includes("kernel replay failed"));
  assert(!result.stdout.includes("modules passed"));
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
