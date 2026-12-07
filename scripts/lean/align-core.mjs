import { readdir, readFile, copyFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";
import runtime from "../../web/lean-runtime.json" with { type: "json" };

export function sameSerializedPayload(native, browser) {
  return native.length === browser.length && native.length >= 84 &&
    native.subarray(0, 40).equals(browser.subarray(0, 40)) && native.subarray(80).equals(browser.subarray(80));
}

export async function alignCore(nativeDirectory, browserDirectory) {
  const replacements = [];
  async function visit(relative = "") {
    for (const entry of await readdir(path.join(browserDirectory, relative), { withFileTypes: true })) {
      const name = path.join(relative, entry.name);
      if (!/^(Init|Std|Lean|Lake)(?:[/.]|$)/.test(name)) continue;
      if (entry.isDirectory()) { await visit(name); continue; }
      if (!/\.(olean|ir|ir\.sig)$/.test(name)) continue;
      const browserFile = path.join(browserDirectory, name), nativeFile = path.join(nativeDirectory, name);
      const [browser, native] = await Promise.all([readFile(browserFile), readFile(nativeFile)]);
      if (browser.subarray(0, 5).toString() !== "olean" || browser.subarray(40, 80).toString() !== runtime.leanCommit)
        throw new Error(`Browser core does not match the pinned compiler: ${name}`);
      if (!sameSerializedPayload(native, browser))
        throw new Error(`Bootstrap and browser core payloads differ: ${name}. A matching core rebuild is required.`);
      if (!native.equals(browser)) replacements.push({ browserFile, nativeFile });
    }
  }
  await visit();

  // Use upstream files only after verifying every payload; never rewrite a compiler header.
  for (const { browserFile, nativeFile } of replacements) await copyFile(browserFile, nativeFile);
  console.log(`Aligned ${replacements.length} bootstrap-tagged core artifacts with byte-identical pinned browser payloads.`);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.length !== 4) throw new Error("Expected native and pinned browser core directories.");
  await alignCore(...process.argv.slice(2));
}
