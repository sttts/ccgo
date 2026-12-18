import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { createReadStream, createWriteStream } from "node:fs";
import { mkdir, readFile, rename, rm } from "node:fs/promises";
import { pipeline } from "node:stream/promises";
import path from "node:path";
import { libraryVersion } from "./library-version.mjs";

const root = new URL("../../", import.meta.url);
const runtime = JSON.parse(await readFile(new URL("web/lean-runtime.json", root)));
const mathlib = JSON.parse(await readFile(new URL("web/lean-mathlib.json", root)));

export async function fileHash(file) {
  const hash = createHash("sha256");
  for await (const chunk of createReadStream(file)) hash.update(chunk);
  return hash.digest("hex");
}

async function matchingBrowserLibrary(directory, id) {
  try {
    const marker = JSON.parse(await readFile(path.join(directory, "runtime.json")));
    const manifest = JSON.parse(await readFile(path.join(directory, "modules/manifest.json")));
    return marker.libraryID === id && marker.leanCommit === runtime.leanCommit && marker.mathlibCommit === mathlib.commit && marker.moduleCatalog &&
      manifest.fullMathlib && manifest.leanCommit === runtime.leanCommit && manifest.mathlibCommit === mathlib.commit;
  } catch (error) {
    if (error.code === "ENOENT" || error instanceof SyntaxError) return false;
    throw error;
  }
}

export async function downloadLibrary(kind, directory) {
  const version = await libraryVersion();
  if (kind === "browser" && await matchingBrowserLibrary(directory, version.id)) {
    console.log(`Using checked Lean library ${version.id.slice(0, 12)}.`);
    return;
  }
  const base = `https://github.com/sttts/ccgo/releases/download/lean-library-${version.id}/`;
  const response = await fetch(base + "provenance.json");
  if (!response.ok) throw new Error(`Lean library ${version.id.slice(0, 12)} is not published. Run the Build Lean browser libraries workflow first (HTTP ${response.status}).`);
  const provenance = await response.json();
  if (provenance.id !== version.id || provenance.leanCommit !== runtime.leanCommit || provenance.mathlibCommit !== mathlib.commit || !provenance.fullMathlib)
    throw new Error("Published Lean library does not match these pinned sources.");
  const name = kind === "compiler" ? "lean-native-i386.tar.gz" : "lean-browser-library.tar.gz";
  const expected = provenance.files[name];
  if (!/^[0-9a-f]{64}$/.test(expected ?? "")) throw new Error("Missing Lean library checksum.");
  const cache = path.resolve(".cache/lean-downloads", version.id);
  await mkdir(cache, { recursive: true });
  const archive = path.join(cache, name);
  let valid = false;
  try { valid = await fileHash(archive) === expected; }
  catch (error) { if (error.code !== "ENOENT") throw error; }
  if (!valid) {
    console.log(`Downloading ${name} (${version.id.slice(0, 12)})…`);
    const download = await fetch(base + name);
    if (!download.ok) throw new Error(`Lean library download: HTTP ${download.status}`);
    await pipeline(download.body, createWriteStream(archive + ".download"));
    if (await fileHash(archive + ".download") !== expected) throw new Error("Lean library checksum mismatch.");
    await rename(archive + ".download", archive);
  }
  await rm(directory, { recursive: true, force: true });
  await mkdir(directory, { recursive: true });
  execFileSync("tar", ["-xzf", archive, "-C", directory]);
  if (kind !== "compiler" && !await matchingBrowserLibrary(directory, version.id))
    throw new Error("Published Lean library is incomplete or incompatible.");
  console.log(`Installed ${kind} from checked Lean library ${version.id.slice(0, 12)}.`);
}

if (process.argv[1]?.endsWith("/library-assets.mjs")) {
  const [kind, directory] = process.argv.slice(2);
  if (!["compiler", "browser"].includes(kind) || !directory) throw new Error("Expected compiler|browser and output directory.");
  await downloadLibrary(kind, directory);
}
