import { spawn } from "node:child_process";
import { createInterface } from "node:readline";
import { realpath, unlink } from "node:fs/promises";
import path from "node:path";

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

async function build(targets) {
  const damaged = new Set();
  const child = spawn("lake", ["build", ...targets], { cwd: workspace, stdio: ["ignore", "pipe", "pipe"] });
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
  let result = await build(targets);

  // An interrupted earlier run can leave a cached output that cannot be read.
  if (result.status && result.damaged.size) {
    for (const entry of result.damaged) {
      const file = await realpath(entry);
      const relative = path.relative(workspace, file);
      if (!/^\.lake\/(?:build\/lib\/lean\/|packages\/[^/]+\/\.lake\/build\/lib\/lean\/)/.test(relative))
        throw new Error(`Refusing to remove an artifact outside this Lake build: ${file}`);
      console.log(`Rebuilding unreadable cached artifact: ${relative}`);
      await unlink(file);
    }
    result = await build(targets);
  }
  if (result.status) process.exit(result.status);
}

await checkedBuild(preflight);
await checkedBuild(["Mathlib"]);
