import { test, expect } from "@playwright/test";
import { tutorialStatus } from "./fixtures.mjs";
import { readFile } from "node:fs/promises";

test("Riemann opens beside tutorial with exactly one proof goal and checked imports", async ({ page }) => {
  await page.goto("./");
  const tabs = page.locator("#editor-tabs").getByRole("tab");
  await expect(tabs).toHaveText(["tutorial.ccgo", "riemann.ccgo"]);
  await expect(tabs.nth(0)).toHaveAttribute("aria-selected", "true");
  await expect(tabs.nth(1)).toHaveAttribute("aria-selected", "false");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await tabs.nth(1).click();
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 1, Col 1");
  await page.getByRole("button", { name: "Next goal" }).click();
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await expect(page.locator("#expected-type")).toContainText("Zeta(s)");
  const local = page.locator('[data-context-kind="local"]');
  for (const name of ["R", "realLaws", "A", "elementaryLaws", "Zeta", "zetaLaws"])
    await expect(local).toContainText(name);

  // Follow an actual import to a supporting definition, then navigate back.
  const source = await readFile(new URL("../riemann/riemann.ccgo", import.meta.url), "utf8");
  const line = source.split("\n").findIndex((text) => text === 'import "example.com/riemann/real"') + 1;
  const input = page.getByRole("textbox", { name: "ccgo source editor", exact: true });
  await input.press("Control+g");
  await page.locator(".quick-input-widget input").fill(`:${line}:16`);
  await page.locator(".quick-input-widget input").press("Enter");
  await input.press("F12");
  await expect(page.locator("#filename")).toHaveText("real/real.ccgo");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(tabs).toHaveCount(3);
  await page.goBack();
  await expect(page.locator("#filename")).toHaveText("riemann.ccgo");
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
});

test("closing Riemann retains its edits and does not reopen it after reload", async ({ page }) => {
  await page.goto("./");
  await page.getByRole("tab", { name: "riemann.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  const input = page.getByRole("textbox", { name: "ccgo source editor", exact: true });
  await input.press("ControlOrMeta+End");
  await page.keyboard.insertText("\n// My Riemann proof notes.\n");
  await page.getByRole("button", { name: "Close riemann.ccgo", exact: true }).click();
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  await page.reload();
  await expect(page.locator("#editor-tabs").getByRole("tab")).toHaveText(["tutorial.ccgo"]);
  await page.getByRole("treeitem", { name: "riemann.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  const downloadPromise = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download", exact: true }).click();
  const download = await downloadPromise;
  expect(await readFile(await download.path(), "utf8")).toContain("// My Riemann proof notes.");
});
