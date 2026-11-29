import { test, expect } from "@playwright/test";
import { readFile } from "node:fs/promises";
import { tutorialStatus } from "./fixtures.mjs";

const input = page => page.getByRole("textbox", { name: "ccgo source editor", exact: true });
const tutorial = () => readFile(new URL("../tutorial.ccgo", import.meta.url), "utf8");

async function download(page) {
  const pending = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download", exact: true }).click();
  return readFile(await (await pending).path(), "utf8");
}

async function seed(page, source, base) {
  await page.addInitScript(({ source, base }) => {
    if (sessionStorage.getItem("example-seeded")) return;
    sessionStorage.setItem("example-seeded", "true");
    localStorage.setItem("ccgo.workspace.v2", JSON.stringify({
      documents: { "example:tutorial": { id: "example:tutorial", filename: "tutorial.ccgo", example: "tutorial", source, exampleSource: base } },
      tabs: ["example:tutorial"], active: "example:tutorial",
    }));
  }, { source, base });
}

test("edited examples show a tree dot and notice, then restore with an exact copy", async ({ page }, testInfo) => {
  const original = await tutorial();
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await expect(page.locator("#example-banner")).toBeHidden();
  const file = page.getByRole("treeitem", { name: "tutorial.ccgo", exact: true });
  await input(page).press("ControlOrMeta+End");
  await page.keyboard.insertText("\n// my proof notes\n");
  await expect(file.locator(".example-modified-indicator")).toBeVisible();
  await expect(page.locator("#example-banner")).toBeVisible();
  const edited = await download(page);
  await page.getByRole("button", { name: "Compare / update", exact: true }).click();
  await expect(page.locator(".monaco-diff-editor")).toBeVisible();
  await expect(page.locator("#example-compare-labels")).toHaveText("Your version → current original");
  await page.screenshot({ path: testInfo.outputPath("compare-example.png") });
  await page.getByRole("button", { name: "Keep copy and restore original", exact: true }).click();
  await expect(page.locator("#example-dialog")).toBeHidden();
  await expect(page.locator("#example-banner")).toBeHidden();
  await expect(file.locator(".example-modified-indicator")).toBeHidden();
  expect(await download(page)).toBe(original);
  await page.getByRole("tab", { name: "tutorial-copy.ccgo", exact: true }).click();
  expect(await download(page)).toBe(edited);
  await expect(page.locator("#example-banner")).toBeHidden();
  await page.reload();
  await expect(page.locator("#filename")).toHaveText("tutorial-copy.ccgo");
  expect(await download(page)).toBe(edited);
});

test("old copies without a previous original can be compared and kept before restoring", async ({ page }) => {
  const old = "package tutorial\nconst mine = 42\n// 17. THE REST OF THE LANGUAGE DESIGN (NOT IMPLEMENTED BY THIS CHECKER YET)\n";
  await seed(page, old);
  await page.goto("./");
  await expect(page.locator("#example-banner")).toBeVisible();
  await page.getByRole("button", { name: "Compare / update", exact: true }).click();
  await expect(page.locator("#example-dialog-description")).toContainText("earlier original");
  await expect(page.getByRole("button", { name: "Prepare three-way merge", exact: true })).toBeHidden();
  await page.getByRole("button", { name: "Keep copy and restore original", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.getByRole("tab", { name: "tutorial-copy.ccgo", exact: true }).click();
  expect(await download(page)).toBe(old);
});

test("the example comparison fits a mobile viewport", async ({ page }, testInfo) => {
  const original = await tutorial();
  await page.setViewportSize({ width: 390, height: 844 });
  await seed(page, original + "\n// mobile notes\n", original);
  await page.goto("./");
  await page.getByRole("button", { name: "Compare / update", exact: true }).click();
  await expect(page.locator(".monaco-diff-editor")).toBeVisible();
  const bounds = await page.locator("#example-dialog").boundingBox();
  expect(bounds.width).toBeLessThanOrEqual(390);
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  await expect(page.getByRole("button", { name: "Keep copy and restore original", exact: true })).toBeInViewport();
  await page.screenshot({ path: testInfo.outputPath("compare-example-mobile.png") });
  await page.getByRole("button", { name: "Close", exact: true }).click();
  await expect(page.locator("#example-banner")).toBeVisible();
});

test("three-way merge combines independent example updates and keeps a backup", async ({ page }) => {
  const current = await tutorial();
  const base = current.replace("const answer int = 42", "const answer int = 40");
  const local = base + "\n// my own proof notes\n";
  await seed(page, local, base);
  await page.goto("./");
  await expect(page.locator("#example-message")).toContainText("newer original");
  await page.getByRole("button", { name: "Compare / update", exact: true }).click();
  await page.getByRole("button", { name: "Prepare three-way merge", exact: true }).click();
  await expect(page.locator("#example-merge-status")).toContainText("No text conflicts");
  await page.getByRole("button", { name: "Keep copy and apply merge", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  expect(await download(page)).toBe(current + "\n// my own proof notes\n");
  await page.getByRole("button", { name: "Compare / update", exact: true }).click();
  await expect(page.getByRole("button", { name: "Prepare three-way merge", exact: true })).toBeHidden();
  await page.getByRole("button", { name: "Close", exact: true }).click();
  await page.getByRole("tab", { name: "tutorial-copy.ccgo", exact: true }).click();
  expect(await download(page)).toBe(local);
});

for (const resolve of [false, true]) {
  test(`three-way conflicts ${resolve ? "can be resolved in the editable preview" : "remain as hunks for manual resolution"}`, async ({ page }) => {
    const current = await tutorial();
    const base = current.replace("const answer int = 42", "const answer int = 40");
    const local = base.replace("const answer int = 40", "const answer int = 41");
    await seed(page, local, base);
    await page.goto("./");
    await page.getByRole("button", { name: "Compare / update", exact: true }).click();
    await page.getByRole("button", { name: "Prepare three-way merge", exact: true }).click();
    await expect(page.locator("#example-merge-status")).toContainText("1 conflicting hunk remains");
    if (resolve) {
      const result = page.getByRole("textbox", { name: "Comparison result", exact: true });
      const line = current.split("\n").findIndex(line => line === "const answer int = 42") + 1;
      await result.press("Control+g");
      await page.locator(".quick-input-widget input").fill(`:${line}:1`);
      await page.locator(".quick-input-widget input").press("Enter");
      for (let i = 0; i < 7; i++) await result.press("Shift+ArrowDown");
      await page.keyboard.insertText("const answer int = 42\n");
      await expect(page.locator("#example-merge-status")).toContainText("No text conflicts");
    }
    await page.getByRole("button", { name: "Keep copy and apply merge", exact: true }).click();
    const merged = await download(page);
    if (resolve) {
      expect(merged === current, "The resolved source must be preserved byte for byte").toBe(true);
      await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
    } else {
      for (const marker of ["<<<<<<< Your version", "||||||| Previous original", ">>>>>>> Current original"])
        expect(merged).toContain(marker);
      await expect(page.locator("#problem-count")).not.toHaveText("0");
    }
    await page.getByRole("tab", { name: "tutorial-copy.ccgo", exact: true }).click();
    expect(await download(page)).toBe(local);
  });
}

test("restoring a dependency preserves its other files and stores the copy outside its package", async ({ page }) => {
  await page.goto("./#file=imports/logic/identity.ccgo&line=4&column=12");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await page.getByRole("button", { name: "Complete from context" }).click();
  await page.locator(".suggest-widget .monaco-list-row").filter({ hasText: /^x/ }).first().dblclick();
  await expect(page.locator("#check-status")).toHaveText("Checked");
  const edited = await download(page);
  await page.getByRole("button", { name: "Compare / update", exact: true }).click();
  await page.getByRole("button", { name: "Keep copy and restore original", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await page.getByRole("tab", { name: "identity-copy.ccgo", exact: true }).click();
  expect(await download(page)).toBe(edited);
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await page.goto("./#file=imports/main.ccgo&line=7&column=26");
  await expect(page.locator("#check-status")).toHaveText("1 incomplete dependency");
  await expect(page.locator("#example-banner")).toBeHidden();
});
