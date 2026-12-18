import { execFileSync } from "node:child_process";
import { mkdir, writeFile } from "node:fs/promises";
import path from "node:path";
import runtime from "../../web/lean-runtime.json" with { type: "json" };

const [compiler, directory] = process.argv.slice(2).map(value => path.resolve(value));
const root = path.join(directory, "src");
const source = path.join(root, "Lean/Shell.lean");
const output = path.join(directory, "lib/lean/Lean/Shell.olean");
const response = await fetch(`https://raw.githubusercontent.com/cauli/lean4/${runtime.leanCommit}/src/Lean/Shell.lean`);
if (!response.ok) throw new Error(`Cannot fetch pinned Shell source: ${response.status}`);
await mkdir(path.dirname(source), { recursive: true });
await mkdir(path.dirname(output), { recursive: true });
await writeFile(source, await response.text());

// Rebuild reference metadata in isolation; keep the compiler's own library unchanged.
execFileSync(compiler, ["--root=" + root, "-D", "Elab.async=false", "-o", output, source], { stdio: "inherit" });
