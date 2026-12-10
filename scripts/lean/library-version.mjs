import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";

const root = new URL("../../", import.meta.url);
export const libraryInputs = [
  "web/lean-runtime.json", "web/lean-mathlib.json", "web/lean-syntax.mjs",
  "web/lean-assets.mjs", "scripts/lean/build-toolchain.sh", "scripts/lean/build-mathlib.sh", "scripts/lean/replay-sdk.lean", "scripts/lean/core-abi.mjs", "scripts/lean/reference-shell.mjs",
  "scripts/lean/run-lake.mjs", "scripts/lean/serialize-module.lean", "scripts/lean/serialize-module.mjs", "scripts/lean/check-serialization.sh", "scripts/lean/check-replay.sh",
  "scripts/lean/mathlib.patch", "scripts/lean/batteries.patch",
  "scripts/lean/prepare-mathlib.mjs", "scripts/lean/package-mathlib.mjs", "scripts/lean/pack-release.mjs",
];

export async function libraryVersion(sourceRoot = root) {
  const hash = createHash("sha256").update("ccgo-lean-library-v1\n");
  const inputs = {};
  for (const name of libraryInputs) {
    const data = await readFile(new URL(name, sourceRoot));
    inputs[name] = createHash("sha256").update(data).digest("hex");
    hash.update(name + "\0" + inputs[name] + "\n");
  }
  return { id: hash.digest("hex"), inputs };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) console.log((await libraryVersion()).id);
