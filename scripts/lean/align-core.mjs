import { readdir, readFile, copyFile, mkdir, writeFile } from "node:fs/promises";
import { execFileSync } from "node:child_process";
import path from "node:path";
import { fileURLToPath } from "node:url";
import runtime from "../../web/lean-runtime.json" with { type: "json" };

export function sameSerializedPayload(native, browser) {
  return native.length === browser.length && native.length >= 84 &&
    native.subarray(0, 40).equals(browser.subarray(0, 40)) && native.subarray(80).equals(browser.subarray(80));
}

export async function alignCore(nativeDirectory, browserDirectory, sourceDirectory) {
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
      if (name.endsWith(".olean") && !sameSerializedPayload(await readFile(nativeFile), browser)) {
        if (name !== "Lean/Shell.olean" || !sourceDirectory)
          throw new Error(`Bootstrap and browser declaration payloads differ: ${name}. A matching core rebuild is required.`);

        // The later recipe adds browser entry points; rebuild its metadata from the SDK's source.
        const response = await fetch(`https://raw.githubusercontent.com/cauli/lean4/${runtime.leanCommit}/src/Lean/Shell.lean`);
        if (!response.ok) throw new Error(`Cannot fetch the pinned Shell source: ${response.status}`);
        const source = path.join(sourceDirectory, "Lean/Shell.lean");
        await writeFile(source, await response.text());
        execFileSync(path.resolve(nativeDirectory, "../../bin/lean"), ["--root=" + path.resolve(sourceDirectory), "-D", "Elab.async=false", "-o", path.resolve(nativeFile), path.resolve(source)], { stdio: "inherit" });
        if (!sameSerializedPayload(await readFile(nativeFile), browser))
          throw new Error("Rebuilt Shell metadata does not match the pinned browser declaration payload.");
      }
      replacements.push({ browserFile, nativeFile });
    }
  }
  await visit();

  if (!replacements.length) throw new Error("The pinned browser SDK contains no core artifacts.");

  // Keep native proof bodies and private APIs; public data and IR come from the original SDK.
  for (const { browserFile, nativeFile } of replacements) {
    await mkdir(path.dirname(nativeFile), { recursive: true });
    await copyFile(browserFile, nativeFile);
  }
  console.log(`Installed ${replacements.length} original pinned SDK artifacts after checking public declaration equality. Native proof bodies remain available for fresh kernel replay.`);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.length !== 5) throw new Error("Expected native core, pinned browser core and native source directories.");
  await alignCore(...process.argv.slice(2));
}
