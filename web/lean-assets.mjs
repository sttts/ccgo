import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { createReadStream, createWriteStream } from "node:fs";
import { copyFile, mkdir, readFile, rename, rm, writeFile } from "node:fs/promises";
import path from "node:path";
import { pipeline } from "node:stream/promises";
import { createGzip } from "node:zlib";
import { fileURLToPath } from "node:url";

const root = path.dirname(fileURLToPath(import.meta.url));
export const runtime = JSON.parse(await readFile(path.join(root, "lean-runtime.json"), "utf8"));
const mathlib = JSON.parse(await readFile(path.join(root, "lean-mathlib.json"), "utf8"));

async function digest(file) {
  const hash = createHash("sha256");
  for await (const chunk of createReadStream(file)) hash.update(chunk);
  return hash.digest("hex");
}

async function archiveFile(directory, name, pin, supplied) {
  const file = supplied ?? path.join(directory, name + ".tar.gz");
  try { if (await digest(file) === pin.sha256) return file; }
  catch (error) { if (error.code !== "ENOENT") throw error; }
  if (supplied) throw new Error(`Lean ${name}: checksum mismatch.`);
  console.log(`Downloading the pinned Lean ${name}…`);
  const response = await fetch(pin.url);
  if (!response.ok) throw new Error(`Lean ${name} download: HTTP ${response.status}`);
  await pipeline(response.body, createWriteStream(file + ".download"));
  if (await digest(file + ".download") !== pin.sha256) throw new Error(`Lean ${name}: download checksum mismatch.`);
  await rename(file + ".download", file);
  return file;
}

// Match the compiler, its baked environment and its library before publishing.
export async function prepareLeanAssets() {
  const generated = path.join(root, "generated/lean");
  const output = path.join(root, "generated/lean-assets");
  const marker = path.join(output, "runtime.json");
  try {
    const saved = JSON.parse(await readFile(marker, "utf8"));
    if (saved.version === runtime.version && saved.mathlibCommit === mathlib.commit && saved.format === 4) return output;
  } catch (error) {
    if (error.code !== "ENOENT") throw error;
  }
  await mkdir(generated, { recursive: true });
  const archive = await archiveFile(generated, "fixture", runtime.fixture, process.env.CCGO_LEAN_FIXTURE);
  const libraries = await archiveFile(generated, "libraries", runtime.libraries, process.env.CCGO_LEAN_LIBRARIES);
  execFileSync("tar", ["-xzf", archive, "-C", generated, "runtime", "lib/lean"]);
  execFileSync("tar", ["-xzf", libraries, "-C", generated, "./lean-lib"]);
  await rm(output, { recursive: true, force: true });
  await mkdir(path.join(output, "snapshots"), { recursive: true });
  for (const [name, expected] of Object.entries(runtime.files)) {
    const source = path.join(generated, "runtime", name);
    if (await digest(source) !== expected) throw new Error(`Lean ${name}: checksum mismatch.`);
    if (name.endsWith(".snap"))
      await pipeline(createReadStream(source), createGzip(), createWriteStream(path.join(output, name + ".gz")));
    else await copyFile(source, path.join(output, name));
  }
  execFileSync("tar", ["-czf", path.join(output, "library.tar.gz"), "-C", path.join(generated, "lib/lean"), "."]);
  for (const name of ["Std", "Lean"])
    execFileSync("tar", ["-czf", path.join(output, name + ".tar.gz"), "-C", path.join(generated, "lean-lib"), name, name + ".olean", name + ".ir", name + ".ir.sig"]);
  await writeFile(marker, JSON.stringify({ version: runtime.version, leanCommit: runtime.leanCommit, mathlibCommit: mathlib.commit, format: 4 }));
  return output;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url))
  await prepareLeanAssets();
