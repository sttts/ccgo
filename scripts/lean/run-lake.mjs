import { spawn } from "node:child_process";
import { createInterface } from "node:readline";
import { realpath, unlink, readFile } from "node:fs/promises";
import path from "node:path";
import { serializeModule } from "./serialize-module.mjs";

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
  const child = spawn("lake", args, { cwd: workspace, stdio: ["ignore", "pipe", "pipe"] });
  for (const stream of [child.stdout, child.stderr]) {
    createInterface({ input: stream }).on("line", line => {
      if (!/^\s*\[DEBUG:/.test(line)) console.log(line);
      const match = /failed to read '([^']+\.olean)'/.exec(line);
      if (match) damaged.add(path.resolve(match[1]));
    });
  }
  const status = await new Promise((resolve, reject) => {
    child.on("error", reject);
    child.on("close", code => resolve(code ?? 1));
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

// Recheck all declarations in a fresh kernel environment against the exact browser SDK.
console.log("Replaying the complete Mathlib import closure in a fresh Lean kernel environment.");
const replay = await runLake(["env", "leanchecker", "--fresh", "Mathlib"]);
if (replay.status) process.exit(replay.status);
console.log("Fresh Mathlib kernel replay passed.");
