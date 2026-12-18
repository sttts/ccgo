import { createHash } from "node:crypto";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdtemp, mkdir, readFile, writeFile, readdir } from "node:fs/promises";
import path from "node:path";
import os from "node:os";
import runtime from "../../web/lean-runtime.json" with { type: "json" };

const [compiler, output] = process.argv.slice(2);
if (!compiler || !output) throw new Error("Expected Lean executable and output JSON path.");
if (!execFileSync("file", [compiler], { encoding: "utf8" }).includes("ELF 32-bit")) throw new Error("The editor module requires the matching i386 compiler.");
const identity = spawnSync(compiler, ["--githash"], { encoding: "utf8" });
if (identity.error) throw identity.error;
if (identity.stdout?.trim() !== runtime.leanCommit) throw new Error("Editor compiler does not match the browser runtime.");
const source = await readFile(new URL("../../web/lean-check.lean", import.meta.url), "utf8");
const hash = createHash("sha256").update(source).digest("hex");
const module = "_CCGoEditor_" + hash;
const directory = await mkdtemp(path.join(os.tmpdir(), "ccgo-editor-"));
await writeFile(path.join(directory, module + ".lean"), source.replaceAll("CCGo.Editor", module));
execFileSync(compiler, ["--root=" + directory, "-D", "Elab.async=false", "-o", path.join(directory, module + ".olean"), path.join(directory, module + ".lean")], { stdio: "inherit" });
const files = [];
for (const name of await readdir(directory)) {
  if (!name.startsWith(module + ".") || ![".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"].some(suffix => name === module + suffix)) continue;
  const data = await readFile(path.join(directory, name));
  files.push({ path: "/workspace/" + name, data: data.toString("base64"), sha256: createHash("sha256").update(data).digest("hex") });
}
if (!files.some(file => file.path.endsWith(".olean"))) throw new Error("Lean did not produce the editor module.");
await mkdir(path.dirname(output), { recursive: true });
await writeFile(output, JSON.stringify({ leanCommit: runtime.leanCommit, sourceHash: hash, module, files }));
