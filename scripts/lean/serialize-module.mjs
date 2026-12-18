import { spawn } from "node:child_process";
import { createInterface } from "node:readline";
import { mkdtemp, readFile, writeFile, rm } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const leanString = text => {
  let hashes = "#";
  while (text.includes('"' + hashes)) hashes += "#";
  return `r${hashes}"${text}"${hashes}`;
};

export async function runLeanProcess(command, args, cwd, onLine = () => {}) {
  const child = spawn(command, args, { cwd, stdio: ["ignore", "pipe", "pipe"] });
  for (const stream of [child.stdout, child.stderr]) {
    createInterface({ input: stream }).on("line", line => {
      if (!/^\s*\[DEBUG:/.test(line)) console.log(line);
      onLine(line);
    });
  }
  return new Promise((resolve, reject) => {
    child.on("error", reject);
    child.on("close", code => resolve(code ?? 1));
  });
}

export async function runLeanCommand(helperURL, args, cwd = process.cwd(), entrypoint = "main") {
  const directory = await mkdtemp(path.join(os.tmpdir(), "ccgo-serialize-command-"));
  try {
    const helper = await readFile(helperURL, "utf8");
    const file = path.join(directory, "Serialize.lean");
    await writeFile(file, helper + `\nrun_cmd liftM <| ${entrypoint} [${args.map(leanString).join(", ")}]\n`);
    return await runLeanProcess("lake", ["env", "lean", file], cwd);
  } finally { await rm(directory, { recursive: true, force: true }); }
}

export async function serializeModule(source, output, setup, cwd) {
  return runLeanCommand(new URL("./serialize-module.lean", import.meta.url), [source, output, setup], cwd);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  if (args.length !== 3) throw new Error("Expected source, output and Lake setup paths.");
  process.exitCode = await serializeModule(...args);
}
