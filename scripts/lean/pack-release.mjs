import { execFileSync } from "node:child_process";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import path from "node:path";
import { fileHash } from "./library-assets.mjs";
import { libraryVersion } from "./library-version.mjs";

const [assets, compiler, output] = process.argv.slice(2).map(p => path.resolve(p));
const version = await libraryVersion();
const runtime = JSON.parse(await readFile("web/lean-runtime.json"));
const mathlib = JSON.parse(await readFile("web/lean-mathlib.json"));
const manifest = JSON.parse(await readFile(path.join(assets, "modules/manifest.json")));
if (!manifest.fullMathlib || manifest.leanCommit !== runtime.leanCommit || manifest.mathlibCommit !== mathlib.commit)
  throw new Error("Only a complete, matching Mathlib build can be published.");
await mkdir(output, { recursive: true });
const marker = path.join(assets, "runtime.json");
await writeFile(marker, JSON.stringify({ ...JSON.parse(await readFile(marker)), libraryID: version.id }));
execFileSync("tar", ["--exclude=editor.json", "-czf", path.join(output, "lean-browser-library.tar.gz"), "-C", assets, "."]);
execFileSync("tar", ["-czf", path.join(output, "lean-native-i386.tar.gz"), "-C", compiler, "bin", "lib/lean"]);
const files = {};
for (const name of ["lean-browser-library.tar.gz", "lean-native-i386.tar.gz"]) files[name] = await fileHash(path.join(output, name));
await writeFile(path.join(output, "provenance.json"), JSON.stringify({ ...version, leanCommit: runtime.leanCommit, mathlibCommit: mathlib.commit,
  fullMathlib: true, moduleCount: Object.keys(manifest.modules).length, sourceCommit: process.env.GITHUB_SHA, files }, null, 2) + "\n");
await writeFile(path.join(output, "SHA256SUMS"), Object.entries(files).map(([name, hash]) => `${hash}  ${name}\n`).join(""));
