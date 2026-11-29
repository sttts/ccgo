import { test, expect } from "@playwright/test";
import { tutorialStatus } from "./fixtures.mjs";
import { readFile } from "node:fs/promises";

async function openSource(page, source) {
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.locator("#file-input").setInputFiles({
    name: "data.ccgo",
    mimeType: "text/plain",
    buffer: Buffer.from(source),
  });
}

test("WASM checks recursive data, indexed patterns and symbolic universes", async ({ page }) => {
  await openSource(page, `package data
  type Unit struct{}
  type Nat sum { Zero Unit; Succ Nat }
  var zero Nat = Nat{Zero: Unit{}}
  var one Nat = Nat{Succ: zero}
  type Vec(T Type; n Nat) sum {
    Nil Unit -> Vec(T, zero)
    Cons struct { N Nat; Head T; Tail Vec(T, N) } -> Vec(T, Nat{Succ: N})
  }
  func Head(T Type, n Nat, v Vec(T, Nat{Succ: n})) T {
    switch v { case Vec(T, Nat{Succ: n}){Cons: {Head: x}}: return x }
  }
  var empty Vec(int, zero) = Vec(int, zero){Nil: {}}
  var vector Vec(int, one) = Vec(int, one){Cons: {N: zero, Head: 42, Tail: empty}}
  var reduced [Head(int, zero, vector) - 42]int = [0]int{}
  func Identity(T Type(u), x T) T { return x }
  var universe Type(1) = Identity(Type(0))
  func Add(n Nat, m Nat) Nat {
    switch n { case Nat{Zero: _}: return m; case Nat{Succ: k}: return Nat{Succ: Add(k, m)} }
  }
  var induction Nat = Nat.Rec(func(Nat) Type { return Nat }, zero,
    func(k Nat, ih Nat) Nat { return Nat{Succ: ih} }, Add(one, one))
  `);
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#problem-count")).toHaveText("0");
});

test("WASM rejects non-decreasing recursion and computational proof extraction", async ({ page }) => {
  await openSource(page, `package data
  type Nat sum { Zero struct{}; Succ Nat }
  func Loop(n Nat) Nat { return Loop(n) }
  type Hidden = Prop struct { Witness bool }
  func Extract(proof Hidden) bool { return proof.Witness }
  var later int = 42
  `);
  await expect(page.locator("#problem-list")).toContainText("non-structural-recursion");
  await expect(page.locator("#problem-list")).toContainText("prop-elimination");
  await expect(page.locator("#check-status")).toHaveText("2 errors");
});

for (const edited of [false, true]) {
  test(`tutorial updates ${edited ? "preserve edited proofs" : "refresh unchanged saved examples"}`, async ({ page }) => {
    const source = await readFile(new URL("../tutorial.ccgo", import.meta.url), "utf8");
    const old = source + "\n// an older saved tutorial\n";
    const saved = old + (edited ? "// my own proof notes\n" : "");
    await page.addInitScript(({ old, saved }) => {
      localStorage.setItem("ccgo.workspace.v2", JSON.stringify({
        documents: { "example:tutorial": {
          id: "example:tutorial", filename: "tutorial.ccgo", example: "tutorial",
          source: saved, exampleSource: old,
        } },
        tabs: ["example:tutorial"], active: "example:tutorial",
      }));
    }, { old, saved });
    await page.goto("./");
    await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
    const downloadPromise = page.waitForEvent("download");
    await page.getByRole("button", { name: "Download", exact: true }).click();
    const download = await downloadPromise;
    expect(await readFile(await download.path(), "utf8")).toBe(edited ? saved : source);
  });
}
