import { realpath, unlink, readFile, readdir, mkdtemp, symlink, rm } from "node:fs/promises";
import path from "node:path";
import os from "node:os";
import { serializeModule, runLeanCommand, runLeanProcess } from "./serialize-module.mjs";

const workspace = await realpath(process.argv[2]);
const preflight = [
  "@batteries/+Batteries.Data.Fin.Fold", "@batteries/+Batteries.Data.ByteArray",
  "+Mathlib.Tactic.Simproc.Divisors", "+Mathlib.GroupTheory.PushoutI",
  "+Mathlib.RingTheory.Ideal.Quotient.Index", "+Mathlib.Algebra.Module.FinitePresentation",
  "+Mathlib.RingTheory.Extension.Presentation.Submersive",
  "+Mathlib.CategoryTheory.Limits.Preserves.SigmaConst", "+Mathlib.Topology.Homotopy.Lifting",
  "+Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic",
  "+Mathlib.AlgebraicTopology.SimplicialSet.Skeleton",
  "+Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex",
  "+Mathlib.Analysis.Convex.Intrinsic", "+Mathlib.Topology.MetricSpace.GromovHausdorff",
];

async function runLake(args) {
  const damaged = new Set();
  const status = await runLeanProcess("lake", args, workspace, line => {
    const match = /failed to read '([^']+\.olean)'/.exec(line);
    if (match) damaged.add(path.resolve(match[1]));
  });
  return { status, damaged };
}

async function checkedBuild(targets) {
  let result = await runLake(["build", ...targets]);

  // An interrupted earlier run can leave a cached output that cannot be read.
  if (result.status && result.damaged.size) {
    for (const entry of result.damaged) {
      const file = await realpath(entry);
      const relative = path.relative(workspace, file);
      if (!/^\.lake\/(?:build\/lib\/lean\/|packages\/[^/]+\/\.lake\/build\/lib\/lean\/)/.test(relative))
        throw new Error(`Refusing to remove an artifact outside this Lake build: ${file}`);
      let wraps = false;
      for (const suffix of ["", ".server", ".private"]) {
        try {
          const bytes = await readFile(file + suffix);
          if (bytes.length >= 84 && bytes.subarray(0, 5).toString() === "olean" && bytes[5] === 2) {
            const base = bytes.readUInt32LE(80), size = bytes.length;
            console.log(`Serialization address: ${relative + suffix}, base=${base}, size=${size}`);
            wraps ||= base + size >= 0x100000000;
          }
        } catch (error) { if (error.code !== "ENOENT") throw error; }
      }
      if (wraps) {
        console.log(`Rechecking and serializing ${relative} below the 32-bit boundary.`);
        const [project, module] = file.split("/.lake/build/lib/lean/");
        const status = await serializeModule(path.join(project, module.replace(/\.olean$/, ".lean")), file,
          path.join(project, ".lake/build/ir", module.replace(/\.olean$/, ".setup.json")), workspace);
        if (status) process.exit(status);
      } else {
        console.log(`Rebuilding unreadable cached artifact: ${relative}`);
        await unlink(file);
      }
    }
    result = await runLake(["build", ...targets]);
  }
  if (result.status) process.exit(result.status);
}

await checkedBuild(preflight);
const simprocs = await runLake(["build", "+MathlibTest.Simproc.Divisors"]);
if (simprocs.status) process.exit(simprocs.status);
await checkedBuild(["Mathlib"]);

// Every compiled dependency is audited; each invocation releases module data as it proceeds.
const packages = JSON.parse(await readFile(path.join(workspace, "lake-manifest.json"), "utf8")).packages;
const projects = [workspace, ...packages.map(pkg => path.join(workspace, ".lake/packages", pkg.name, pkg.subDir ?? ""))];
const modules = new Set();
for (const project of projects) {
  const directory = path.join(project, ".lake/build/lib/lean");
  let files;
  try { files = await readdir(directory, { recursive: true }); }
  catch (error) { if (project !== workspace && error.code === "ENOENT") continue; else throw error; }
  for (const file of files)
    if (file.endsWith(".olean")) modules.add(file.slice(0, -6).split(path.sep).join("."));
}
if (!modules.has("Mathlib")) throw new Error("The full Mathlib output is missing from the kernel audit.");
const sdk = path.resolve(process.argv[3]);
const core = await mkdtemp(path.join(os.tmpdir(), "ccgo-sdk-core-"));
try {
  // The upstream SDK also bundles Batteries; package dependencies must use our checked versions.
  const files = await readdir(sdk);
  for (const name of ["Init", "Std", "Lean", "Lake"])
    if (!files.includes(name + ".olean")) throw new Error(`Missing pinned SDK core: ${name}`);
  for (const name of files)
    if (/^(Init|Std|Lean|Lake|LeanIR|Leanc|LeanChecker)(?:\.|$)/.test(name))
      await symlink(path.join(sdk, name), path.join(core, name));
  const selected = [...modules].sort();
  console.log(`Checking all ${selected.length} compiled modules against the pinned browser SDK.`);
  let next = 0, passed = 0, failure = 0;
  await Promise.all(Array.from({ length: Math.min(2, os.availableParallelism()) }, async () => {
    while (!failure && next < selected.length) {
      const offset = next;
      next += 100;
      const batch = selected.slice(offset, offset + 100);
      const status = await runLeanCommand(new URL("./replay-sdk.lean", import.meta.url), [core, ...batch], workspace, "runSDKChecks");
      if (status) { failure = status; return; }
      passed += batch.length;
      console.log(`SDK kernel audit: ${passed}/${selected.length} modules passed.`);
    }
  }));
  process.exitCode = failure;
} finally { await rm(core, { recursive: true, force: true }); }
