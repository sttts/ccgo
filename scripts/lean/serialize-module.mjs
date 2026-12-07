import { spawn } from "node:child_process";
import { mkdtemp, readFile, writeFile, rm } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const leanString = text => {
  let hashes = "#";
  while (text.includes('"' + hashes)) hashes += "#";
  return `r${hashes}"${text}"${hashes}`;
};

export async function serializeModule(source, output, setup, cwd = process.cwd()) {
  const directory = await mkdtemp(path.join(os.tmpdir(), "ccgo-serialize-command-"));
  try {
    const helper = await readFile(new URL("./serialize-module.lean", import.meta.url), "utf8");
    const file = path.join(directory, "Serialize.lean");
    await writeFile(file, helper + `\nrun_cmd liftM <| main [${[source, output, setup].map(leanString).join(", ")}]\n`);
    const child = spawn("lake", ["env", "lean", file], { cwd, stdio: "inherit" });
    return await new Promise((resolve, reject) => {
      child.on("error", reject);
      child.on("close", code => resolve(code ?? 1));
    });
  } finally { await rm(directory, { recursive: true, force: true }); }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  if (args.length !== 3) throw new Error("Expected source, output and Lake setup paths.");
  process.exitCode = await serializeModule(...args);
}
