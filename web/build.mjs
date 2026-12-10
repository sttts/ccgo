import { execFileSync } from "node:child_process";
import { copyFile, cp, mkdir, readFile, writeFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "vite";
import { prepareLeanAssets, runtime } from "./lean-assets.mjs";
import { libraryVersion } from "../scripts/lean/library-version.mjs";
import { leanAssetVersion } from "./lean-library.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const generated = path.join(root, "web/generated");
const library = await libraryVersion();
await mkdir(generated, { recursive: true });
const goroot = execFileSync("go", ["env", "GOROOT"], {
  encoding: "utf8",
}).trim();
execFileSync(
  "go",
  [
    "build",
    "-trimpath",
    "-o",
    path.join(generated, "ccgo.wasm"),
    "./cmd/ccgo-wasm",
  ],
  {
    cwd: root,
    env: { ...process.env, GOOS: "js", GOARCH: "wasm" },
    stdio: "inherit",
  },
);
// The Go runtime adapter must match the compiler that produced the WASM.
await copyFile(
  path.join(goroot, "lib/wasm/wasm_exec.js"),
  path.join(generated, "wasm_exec.js"),
);
await build({
  root: path.join(root, "web"),
  base: "./",
  define: { __CCGO_LEAN_LIBRARY_ID__: JSON.stringify(library.id) },
  build: {
    outDir: path.join(root, "dist"),
    emptyOutDir: true,
    assetsInlineLimit: 0,
  },
  worker: { format: "es" },
});
await writeFile(path.join(root, "dist/.nojekyll"), "");
const leanAssets = await prepareLeanAssets();
await cp(leanAssets, path.join(root, "dist/lean", leanAssetVersion(runtime.version, library.id)), { recursive: true });
for (const name of ["lean.worker.js", "lean-library.mjs", "lean-isolation.js"])
  await copyFile(path.join(root, "web", name), path.join(root, "dist", name));
let goLicense;
for (const directory of [goroot, path.dirname(goroot)]) {
  try {
    goLicense = await readFile(path.join(directory, "LICENSE"), "utf8");
    break;
  } catch (error) {
    if (error.code !== "ENOENT") throw error;
  }
}
if (!goLicense) throw new Error("Cannot locate the Go distribution license.");
const notices = [];
for (const [name, file] of [
  ["Monaco Editor", "monaco-editor/LICENSE"],
  ["DOMPurify", "dompurify/LICENSE"],
  ["marked", "marked/LICENSE.md"],
  ["VS Code diff", "@vscode/diff/LICENSE"],
]) {
  notices.push(
    `${name}\n${await readFile(path.join(root, "node_modules", file), "utf8")}`,
  );
}
notices.push(`Go WebAssembly runtime\n${goLicense}`);
notices.push(`Lean 4 and its WASM bridge\nhttps://github.com/leanprover/lean4\nhttps://github.com/cauli/lean4-wasm-in-browser\n${await readFile(path.join(root, "web/LEAN-LICENSE.txt"), "utf8")}`);
await writeFile(
  path.join(root, "dist/THIRD_PARTY_NOTICES.txt"),
  notices.join("\n\n"),
);
