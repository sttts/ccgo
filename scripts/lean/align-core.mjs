import { readdir, readFile, copyFile, mkdir, rm } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";
import runtime from "../../web/lean-runtime.json" with { type: "json" };

export async function alignCore(nativeDirectory, browserDirectory) {
  const replacements = [];
  async function visit(relative = "") {
    for (const entry of await readdir(path.join(browserDirectory, relative), { withFileTypes: true })) {
      const name = path.join(relative, entry.name);
      if (!/^(Init|Std|Lean|Lake)(?:[/.]|$)/.test(name)) continue;
      if (entry.isDirectory()) { await visit(name); continue; }
      if (!/\.(olean|ir|ir\.sig)$/.test(name)) continue;
      const browserFile = path.join(browserDirectory, name), nativeFile = path.join(nativeDirectory, name);
      const browser = await readFile(browserFile);
      if (browser.length < 84 || browser.subarray(0, 5).toString() !== "olean" || browser[5] !== 2 || browser[6] !== 0 ||
          browser.subarray(40, 80).toString() !== runtime.leanCommit)
        throw new Error(`Browser core does not match the pinned compiler: ${name}`);
      replacements.push({ browserFile, nativeFile });
    }
  }
  await visit();

  if (!replacements.length) throw new Error("The pinned browser SDK contains no core artifacts.");

  // Compile against the runtime's original SDK, including its interpreted code and visibility.
  for (const { browserFile, nativeFile } of replacements) {
    await mkdir(path.dirname(nativeFile), { recursive: true });
    if (nativeFile.endsWith(".olean")) for (const suffix of [".server", ".private"])
      await rm(nativeFile + suffix, { force: true });
    await copyFile(browserFile, nativeFile);
  }
  console.log(`Installed ${replacements.length} original pinned SDK artifacts. Mathlib must use an SDK-specific Lake cache and pass fresh kernel replay before publication.`);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.length !== 4) throw new Error("Expected native and pinned browser core directories.");
  await alignCore(...process.argv.slice(2));
}
