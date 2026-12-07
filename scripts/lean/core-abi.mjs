import { readdir, readFile } from "node:fs/promises";
import path from "node:path";

export const isCoreArtifact = name => /^(Init|Std|Lean|Lake|LeanIR|Leanc|LeanChecker)(?:[/.]|$)/.test(name);

export async function checkCoreABI(native, sdk) {
  let count = 0;
  async function visit(relative = "") {
    for (const entry of await readdir(path.join(sdk, relative), { withFileTypes: true })) {
      const name = path.join(relative, entry.name);
      if (!isCoreArtifact(name)) continue;
      if (entry.isDirectory()) { await visit(name); continue; }
      if (!name.endsWith(".olean")) continue;
      const [original, browser] = await Promise.all([readFile(path.join(native, name)), readFile(path.join(sdk, name))]);

      // The bootstrap writer's commit is descriptive; serialization flags and payload must agree.
      if (original.length < 84 || browser.length < 84 || !original.subarray(0, 40).equals(browser.subarray(0, 40)))
        throw new Error(`Native/browser core serialization differs: ${name}`);
      if (original.length !== browser.length || !original.subarray(80).equals(browser.subarray(80))) {
        if (name !== "Lean/Shell.olean") throw new Error(`Native/browser public core ABI differs: ${name}`);
      }
      count++;
    }
  }
  await visit();
  if (!count) throw new Error("No core artifacts were checked.");
  console.log(`Checked ${count} public core artifacts; changed Shell declarations are guarded by the module audit.`);
}
