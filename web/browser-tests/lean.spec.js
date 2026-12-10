import { test, expect } from "@playwright/test";
import { tutorialStatus } from "./fixtures.mjs";

const primary = process.platform === "darwin" ? "Meta" : "Control";

const exercise = `theorem identity (P : Prop) (h : P) : P := h

example (P Q : Prop) (h : P) (f : P → Q) : Q := by
  sorry

#eval (fun x : Nat => x + 1) 41
`;

const checkedLines = page => page.locator("#editor").evaluate(editor => {
  const backgrounds = [...editor.querySelectorAll(".ccgo-checked-line")].map(node => node.getBoundingClientRect());
  return [...editor.querySelectorAll(".line-numbers")].filter(node => backgrounds.some(rect => Math.abs(rect.top - node.getBoundingClientRect().top) < 1)).map(node => Number(node.textContent.trim()));
});

test("closed Lean comments and blank lines are green around an unfinished proof", async ({ page }, testInfo) => {
  test.setTimeout(120000);
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  const source = "-- A closed comment needs no proof.\n\nexample (P : Prop) (h : P) : P := by\n  sorry -- Complete this proof.\n\n/- A nested /- comment -/ is also closed. -/\n";
  await page.locator("#file-input").setInputFiles({ name: "Comments.lean", mimeType: "text/plain", buffer: Buffer.from(source) });
  await expect(page.locator("#check-status")).toHaveText("1 open goal", { timeout: 90000 });
  await cursor(page, 4, 5);
  await expect(page.locator("#expected-type")).toHaveText("P");
  await expect.poll(() => checkedLines(page)).toEqual([1, 2, 5, 6, 7]);
  await page.screenshot({ path: testInfo.outputPath("lean-checked-comments.png") });
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText(source + "/- unfinished\n\n");
  await expect(page.locator("#check-status")).toContainText("error");
  await expect.poll(() => checkedLines(page)).toEqual([1, 2, 5, 6]);
});

test("Lean shades checked imports, commands and signatures around open and failed terms", async ({ page }, testInfo) => {
  test.setTimeout(120000);
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  const source = "-- Every green part is checked by Lean.\nimport Init\n\ndef answer : Nat := 42\n#check answer\n\nexample (P : Prop) (h : P) : P := by\n  sorry -- Complete the proof with exact h.\n\ntheorem afterHole (P : Prop) (h : P) : P := h\n";
  await page.locator("#file-input").setInputFiles({ name: "Checked.lean", mimeType: "text/plain", buffer: Buffer.from(source) });
  await expect(page.locator("#check-status")).toHaveText("1 open goal", { timeout: 90000 });
  await cursor(page, 8, 5);
  await expect(page.locator("#expected-type")).toHaveText("P");
  await expect.poll(() => checkedLines(page)).toEqual([1, 2, 3, 4, 5, 6, 9, 10, 11]);
  const green = async line => (await page.locator(".view-lines .view-line").nth(line - 1).locator(".ccgo-checked").allTextContents()).join("").replaceAll("\u00a0", " ");
  expect(await green(7)).toBe("(P : Prop) (h : P) : P");
  expect(await green(8)).toBe(" -- Complete the proof with exact h.");
  await page.screenshot({ path: testInfo.outputPath("lean-checked-regions.png") });
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText(source.replace("sorry", "exact h"));
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect.poll(() => checkedLines(page)).toEqual(Array.from({ length: 11 }, (_, i) => i + 1));
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText(source.replace("sorry", "exact True.intro"));
  await expect(page.locator("#check-status")).toHaveText("1 error");
  await expect.poll(() => checkedLines(page)).toEqual([1, 2, 3, 4, 5, 6, 9, 10, 11]);
  expect(await green(7)).toBe("(P : Prop) (h : P) : P");
  expect(await green(8)).toBe(" -- Complete the proof with exact h.");
});

async function cursor(page, line, column) {
  await page.getByRole("textbox", { name: "Lean 4 source editor", exact: true }).focus();
  await page.keyboard.press("Control+g");
  await page.locator(".quick-input-widget input").fill(`:${line}:${column}`);
  await page.keyboard.press("Enter");
  await expect(page.locator(".quick-input-widget")).toBeHidden();
  await expect(page.locator("#cursor-position")).toHaveText(`Ln ${line}, Col ${column}`);
  await page.getByRole("textbox", { name: "Lean 4 source editor", exact: true }).focus();
}

test("real Lean checks, shows hypotheses, closes a proof and retains its file", async ({ page }, testInfo) => {
  test.setTimeout(120000);
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.locator("#file-input").setInputFiles({ name: "Exercise.lean", mimeType: "text/plain", buffer: Buffer.from(exercise) });
  await expect(page.locator("#filename")).toHaveText("Exercise.lean");
  await expect(page.locator("#check-status")).toHaveText("1 open goal", { timeout: 90000 });
  await cursor(page, 4, 5);
  await expect(page.locator("#expected-type")).toHaveText("Q");
  const local = page.locator('[data-context-kind="local"]');
  await expect(local.locator(".binding-name")).toHaveText(["P", "Q", "h", "f"]);
  await expect(local.locator(".binding-type")).toHaveText(["Prop", "Prop", "P", "P → Q"]);
  await expect(page.locator(".evaluation-output")).toContainText("42");
  await expect(page.locator(".ccgo-goal-glyph")).not.toHaveCount(0);
  await page.screenshot({ path: testInfo.outputPath("lean-local-context.png") });

  // Use editor input so a stale checked revision cannot satisfy the assertion.
  await page.locator("#editor").click();
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText(exercise.replace("sorry", "exact f h"));
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#goal-count")).toHaveText("0");
  await expect(page.locator(".ccgo-goal-glyph")).toHaveCount(0);
  await page.getByRole("tab", { name: "tutorial.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.getByRole("tab", { name: "Exercise.lean", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await page.reload();
  await expect(page.locator("#filename")).toHaveText("Exercise.lean");
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 90000 });
});

test("new Lean files retain their extension and use Lean starter text", async ({ page }) => {
  test.setTimeout(120000);
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.getByRole("button", { name: "Select root folder" }).click();
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.locator("#new-filename").fill("Proof.lean");
  await expect(page.locator("#new-file-path")).toHaveText("/Proof.lean");
  await page.getByRole("button", { name: "Create file", exact: true }).click();
  await expect(page.locator("#filename")).toHaveText("Proof.lean");
  await expect(page.locator("#check-status")).toHaveText("1 open goal", { timeout: 90000 });
});

test("Lean loads Std on demand and keeps diagnostics and Unicode markers on the current revision", async ({ page }) => {
  test.setTimeout(180000);
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.locator("#file-input").setInputFiles({ name: "Standard.lean", mimeType: "text/plain", buffer: Buffer.from("import Std\n#check Std.HashMap\n#eval 40 + 2\n") });
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 120000 });
  await expect(page.locator(".evaluation-output")).toHaveCount(2);
  await expect(page.locator(".evaluation-output").first()).toContainText("Std.HashMap");
  await expect(page.locator(".evaluation-output").last()).toContainText("42");
  await page.locator("#editor").click();
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("example (𝒫 : Prop) (h : 𝒫) : 𝒫 := by\n  sorry\n");
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await cursor(page, 2, 5);
  await expect(page.locator('[data-context-kind="local"] .binding-name')).toHaveText(["𝒫", "h"]);
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("example : Nat := True\n");
  await expect(page.locator("#check-status")).toHaveText("1 error");
  await expect(page.locator("#problem-list")).toContainText(/type mismatch/i);
  await expect(page.locator("#context-count")).toHaveText("0");
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("example : True := by\n  exact\n");
  await expect(page.locator("#check-status")).toHaveText("1 error");
  await expect(page.locator("#problem-list")).toContainText("unexpected end of input");
  await expect(page.locator("#context-count")).toHaveText("0");
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("example : True := by\n  exact True.intro\n");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("import Lean\n#check Lean.Expr\n");
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 90000 });
  await expect(page.locator(".evaluation-output")).toContainText("Lean.Expr");
});

test("Lean hover, symbol completions and Unicode input use the published Monaco APIs", async ({ page }) => {
  test.setTimeout(120000);
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.locator("#file-input").setInputFiles({ name: "Completions.lean", mimeType: "text/plain", buffer: Buffer.from("#check Nat.suc\n") });
  await expect(page.locator("#check-status")).toHaveText("1 error", { timeout: 90000 });
  await cursor(page, 1, 15);
  await page.keyboard.press("Control+Space");
  await expect(page.locator(".suggest-widget.visible")).toBeVisible();
  await expect(page.locator(".suggest-widget.visible")).toContainText("succ");
  await page.keyboard.press("Enter");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator(".evaluation-output")).toContainText("Nat.succ");
  await cursor(page, 1, 13);
  await page.keyboard.press(`${primary}+k`);
  await page.keyboard.press(`${primary}+i`);
  await expect(page.locator(".monaco-hover:not(.hidden)")).toContainText("Nat.succ");
  await page.keyboard.press("Escape");
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("#check \\forall");
  await page.keyboard.press("Control+Space");
  await expect(page.locator(".suggest-widget.visible")).toContainText("∀");
  await page.keyboard.press("Tab");
  await expect(page.locator("#editor")).toContainText("∀");
});

test("enabling Lean does not reload and lose an unsaved file when storage is full", async ({ page }) => {
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.evaluate(() => {
    const original = Storage.prototype.setItem;
    Storage.prototype.setItem = function(key, value) {
      if (key === "ccgo.workspace.v2") throw new DOMException("Storage full", "QuotaExceededError");
      return original.call(this, key, value);
    };
  });
  await page.locator("#file-input").setInputFiles({ name: "Unsaved.lean", mimeType: "text/plain", buffer: Buffer.from(exercise) });
  await expect(page.locator("#error-banner")).toBeVisible();
  await expect(page.locator("#error-message")).toContainText("Save or download your files");
  await expect(page.locator("#filename")).toHaveText("Unsaved.lean");
  const download = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download", exact: true }).click();
  expect((await download).suggestedFilename()).toBe("Unsaved.lean");
});

test("local Lean imports are compiled by Lean and edits replace cached modules", async ({ page }) => {
  test.setTimeout(240000);
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.locator("#file-input").setInputFiles([
    { name: "Main.lean", mimeType: "text/plain", buffer: Buffer.from("import Helper\n#eval answer\n") },
    { name: "Helper.lean", mimeType: "text/plain", buffer: Buffer.from("import Std\ndef answer : Nat := 42\n") },
  ]);
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 180000 });
  await expect(page.locator(".evaluation-output")).toContainText("42");
  await cursor(page, 1, 10);
  await page.keyboard.press("F12");
  await expect(page.locator("#filename")).toHaveText("Helper.lean");
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 90000 });
  await page.locator("#editor").click();
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("import Std\ndef answer : Nat := 43\n");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await page.getByRole("tab", { name: "Main.lean", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 180000 });
  await expect(page.locator(".evaluation-output")).toContainText("43");
  await page.locator("#editor").click();
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("import Helper\n#check answer\n");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await page.getByRole("tab", { name: "Helper.lean", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 90000 });
  await page.locator("#editor").click();
  await page.keyboard.press(`${primary}+a`);
  await page.keyboard.insertText("def answer : Nat := by\n  sorry\n");
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await page.getByRole("tab", { name: "Main.lean", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("1 incomplete dependency", { timeout: 90000 });
  await expect(page.locator("#problem-list")).toContainText("contains an unfinished Lean proof");
  await page.getByRole("button", { name: /Open \? goal.*Helper.lean/ }).click();
  await expect(page.locator("#filename")).toHaveText("Helper.lean");
  await expect(page.locator("#expected-type")).toHaveText("Nat");
});

test("Mathlib imports load their actual dependency closure and reuse cached artifacts", async ({ page }, testInfo) => {
  test.setTimeout(300000);
  const downloads = [];
  page.on("request", request => { if (request.url().endsWith(".pack")) downloads.push(request.url()); });
  await page.goto("./#file=mathlib.lean&line=14&column=5");
  await expect(page.locator("#filename")).toHaveText("mathlib.lean");
  await expect(page.locator("#check-status")).toHaveText("1 open goal", { timeout: 180000 });
  await expect(page.locator(".evaluation-output").first()).toContainText("Nat.Prime");
  await expect(page.locator(".evaluation-output").last()).toContainText("49");
  await expect(page.locator('[data-context-kind="local"] .binding-name')).toHaveText(["x"]);
  await page.screenshot({ path: testInfo.outputPath("mathlib-imports.png") });
  expect(downloads.length).toBeGreaterThan(0);
  const count = downloads.length;
  await cursor(page, 14, 8);
  await page.keyboard.press("Home");
  await page.keyboard.press("Shift+End");
  await page.keyboard.insertText("  ring");
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 90000 });
  expect(downloads.length).toBe(count);
  downloads.length = 0;
  await page.reload();
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 120000 });
  expect(downloads).toEqual([]);
});

test("local modules can use Mathlib tactics in the native module compiler", async ({ page }) => {
  test.setTimeout(300000);
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.locator("#file-input").setInputFiles([
    { name: "UsePolynomial.lean", mimeType: "text/plain", buffer: Buffer.from("import Polynomial\n#check expand\n") },
    { name: "Polynomial.lean", mimeType: "text/plain", buffer: Buffer.from("import Mathlib.Tactic.Ring\ntheorem expand (x : Int) : (x + 1)^2 = x^2 + 2*x + 1 := by ring\n") },
  ]);
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 240000 });
  await expect(page.locator(".evaluation-output")).toContainText("expand");
  await cursor(page, 1, 10);
  await page.keyboard.press("F12");
  await expect(page.locator("#filename")).toHaveText("Polynomial.lean");
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 90000 });
});

test("a damaged cached Mathlib module is rejected and retry fetches a fresh artifact", async ({ page }) => {
  test.setTimeout(240000);
  await page.goto("./#file=mathlib.lean");
  await expect(page.locator("#check-status")).toHaveText("1 open goal", { timeout: 120000 });
  const damaged = await page.evaluate(async () => {
    const cache = await caches.open("ccgo-lean-runtime-v1");
    const key = (await cache.keys()).find(request => /\/modules\/[a-f0-9]+\.pack$/.test(request.url));
    if (!key) throw new Error("No cached Mathlib artifact was found.");
    await cache.put(key, new Response("damaged artifact"));
    return key.url;
  });
  const downloads = [];
  page.on("request", request => { if (request.url() === damaged) downloads.push(request.url()); });
  await page.reload();
  await expect(page.locator("#check-status")).toHaveText("1 error", { timeout: 120000 });
  await expect(page.locator("#problem-list")).toContainText("Checksum mismatch");
  await page.getByRole("textbox", { name: "Lean 4 source editor", exact: true }).focus();
  await page.keyboard.press(`${primary}+End`);
  await page.keyboard.insertText("\n");
  await expect(page.locator("#check-status")).toHaveText("1 open goal", { timeout: 120000 });
  await expect(page.locator(".evaluation-output").last()).toContainText("49");
  expect(downloads).toEqual([damaged]);
});
