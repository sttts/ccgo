import { createHash } from "node:crypto";
import { readdir, readFile, mkdir, writeFile, rm } from "node:fs/promises";
import path from "node:path";
import { gzipSync } from "node:zlib";
import { leanImports, leanCode } from "../../web/lean-syntax.mjs";
import { isCoreArtifact } from "./core-abi.mjs";
import runtime from "../../web/lean-runtime.json" with { type: "json" };
import mathlib from "../../web/lean-mathlib.json" with { type: "json" };

const [workspace, toolchain, core, output] = process.argv.slice(2, 6).map(value => path.resolve(value));
const targets = process.argv.slice(6);
const fullMathlib = targets.length === 0;
if (!output) throw new Error("Expected workspace, toolchain directory, browser core directory, output directory.");

async function walk(directory, relative = "") {
  const files = [];
  for (const entry of await readdir(path.join(directory, relative), { withFileTypes: true })) {
    if (entry.name.startsWith(".") || entry.name === "node_modules") continue;
    const name = path.join(relative, entry.name);
    if (entry.isDirectory()) files.push(...await walk(directory, name));
    else if (entry.isFile() && name.endsWith(".lean")) files.push(name);
  }
  return files;
}

// Every packaged module must have the browser compiler's exact serialization ABI.
function identity(bytes) {
  const header = bytes.subarray(0, 96);
  if (header.subarray(0, 5).toString() !== "olean") throw new Error("Invalid .olean file.");
  const version = header.subarray(7, header.indexOf(0, 7)).toString();
  const commit = header.toString("latin1").match(/[0-9a-f]{40}/)?.[0];
  if (!commit) throw new Error("Missing compiler identity in .olean file.");
  return [header.subarray(5, 7).toString("hex"), version, commit].join(":");
}
const expected = identity(await readFile(path.join(core, "Init.olean")));
const packages = JSON.parse(await readFile(path.join(workspace, "lake-manifest.json"), "utf8")).packages;
const roots = [
  { source: workspace, library: path.join(workspace, ".lake/build/lib/lean") },
  { source: path.join(toolchain, "source/src"), library: core },
  { source: path.join(toolchain, "source/src/lake"), library: core },
  ...packages.map(pkg => ({ source: path.join(workspace, ".lake/packages", pkg.name, pkg.subDir ?? ""), library: path.join(workspace, ".lake/packages", pkg.name, pkg.subDir ?? "", ".lake/build/lib/lean") })),
];
const sources = new Map();
for (const root of roots) for (const filename of await walk(root.source)) {
  const name = filename.slice(0, -5).split(path.sep).join(".");
  if (!sources.has(name)) sources.set(name, { source: path.join(root.source, filename), artifact: path.join(root.library, filename.slice(0, -5)), core: root.library === core });
}
const modules = {}, visiting = new Set();
let compressedBytes = 0;
await mkdir(output, { recursive: true });

async function visit(name) {
  if (Object.hasOwn(modules, name)) return;
  if (/^Init(?:\.|$)/.test(name)) { modules[name] = { core: true, imports: [] }; return; }
  if (visiting.has(name)) throw new Error(`Cyclic library import: ${name}`);
  const entry = sources.get(name);
  if (!entry) throw new Error(`Missing module source: ${name}`);
  if (entry.core && !isCoreArtifact(name)) throw new Error(`Compiler executable is outside the checked browser library: ${name}`);
  visiting.add(name);
  const source = await readFile(entry.source, "utf8");
  const imports = leanImports(source);
  if (!/^\s*(?:module\s+)?prelude\b/m.test(leanCode(source))) imports.unshift("Init");
  for (const imported of imports) await visit(imported);
  const parts = [], files = [];
  let offset = 0;
  for (const suffix of [".olean", ".ir", ".ir.sig"]) {
    let bytes;
    try { bytes = await readFile(entry.artifact + suffix); }
    catch (error) { if (suffix === ".olean" || error.code !== "ENOENT") throw error; else continue; }
    if (suffix === ".olean") {
      const actual = identity(bytes);
      if (actual !== expected) throw new Error(`Incompatible .olean: ${name}; expected ${expected}, got ${actual} (${entry.artifact + suffix}).`);
    }
    files.push({ path: name.replaceAll(".", "/") + suffix, offset, bytes: bytes.length });
    parts.push(bytes);
    offset += bytes.length;
  }
  const compressed = gzipSync(Buffer.concat(parts), { level: 9 });
  const hash = createHash("sha256").update(compressed).digest("hex");
  const file = `${hash}.pack`;
  await writeFile(path.join(output, file), compressed);
  modules[name] = { imports: [...new Set(imports)], file, sha256: hash, bytes: offset, compressedBytes: compressed.length, files };
  compressedBytes += compressed.length;
  visiting.delete(name);
}

// Mathlib's root imports the entire library; verify no Mathlib source was omitted.
for (const name of fullMathlib ? ["Mathlib", "Std", "Lean", "Lake"] : targets) await visit(name);
if (fullMathlib) for (const name of sources.keys()) if (name.startsWith("Mathlib.") && !Object.hasOwn(modules, name)) await visit(name);
await writeFile(path.join(output, "manifest.json"), JSON.stringify({
  format: 1, leanCommit: runtime.leanCommit, mathlibCommit: mathlib.commit,
  fullMathlib, packages: packages.map(({ name, url, rev }) => ({ name, url, rev })), modules,
}));
const licenses = [];
for (const [name, directory] of [["Mathlib", workspace], ...packages.map(pkg => [pkg.name, path.join(workspace, ".lake/packages", pkg.name, pkg.subDir ?? "")])])
  licenses.push(`${name}\n${await readFile(path.join(directory, "LICENSE"), "utf8")}`);
await writeFile(path.join(output, "LICENSES.txt"), licenses.join("\n\n"));

// Published catalogs already include Std and Lean; avoid shipping them twice.
if (path.basename(output) === "modules") {
  const parent = path.dirname(output);
  const marker = JSON.parse(await readFile(path.join(parent, "runtime.json"), "utf8"));
  if (marker.leanCommit !== runtime.leanCommit || marker.mathlibCommit !== mathlib.commit) throw new Error("Runtime and library pins differ.");
  await writeFile(path.join(parent, "runtime.json"), JSON.stringify({ ...marker, moduleCatalog: true }));
  for (const name of ["Std", "Lean"]) await rm(path.join(parent, name + ".tar.gz"), { force: true });
}
console.log(`Packaged ${Object.keys(modules).length} modules (${Math.round(compressedBytes / 1024 / 1024)} MiB compressed).`);
