import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtemp, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { zipArchive } from "./zip.mjs";

test("folder ZIPs extract byte for byte with an independent standard-library reader", async () => {
  const entries = [
    { name: "demo/", source: "" },
    { name: "demo/ccgo.mod", source: "module example.com/demo\n" },
    { name: "demo/λ/∀.ccgo", source: "// α\r\nconst proof = 42\r\n" },
    { name: "demo/empty/", source: "" },
    { name: "demo/large.ccgo", source: "// long line\n".repeat(10000) },
  ];
  const directory = await mkdtemp(path.join(tmpdir(), "ccgo-zip-"));
  try {
    const filename = path.join(directory, "demo.zip");
    await writeFile(filename, new Uint8Array(await zipArchive(entries).arrayBuffer()));
    const decoded = JSON.parse(execFileSync("python3", ["-c", "import zipfile,json,sys; z=zipfile.ZipFile(sys.argv[1]); assert z.testzip() is None; print(json.dumps({n:z.read(n).decode('utf-8') for n in z.namelist()}))", filename], { encoding: "utf8" }));
    assert.deepEqual(decoded, Object.fromEntries(entries.map(entry => [entry.name, entry.source])));
  } finally { await rm(directory, { recursive: true }); }
});

test("ZIP export rejects unsafe, duplicate or unsupported paths instead of losing files", () => {
  for (const name of ["../escape", "/absolute", "C:/absolute", "a/../escape", "a\\b", "a//b", "", "a\0b", "a".repeat(65536)])
    assert.throws(() => zipArchive([{ name, source: "value" }]), /archive path|too large/);
  assert.throws(() => zipArchive([{ name: "same", source: "one" }, { name: "same", source: "two" }]), /duplicate/);
  assert.throws(() => zipArchive(Array(65536).fill({ name: "a", source: "" })), /too many/);
});
