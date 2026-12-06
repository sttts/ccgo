import { test, expect } from "@playwright/test";
import { readFile } from "node:fs/promises";
import { tutorialStatus } from "./fixtures.mjs";

const editor = page => page.getByRole("textbox", { name: "ccgo source editor", exact: true });
const outputs = page => page.locator(".evaluation-output[data-output-command]");
const source = `package examples

func F(x int) int { return 1 + 2 }

term F
eval F
eval F(42)
`;

async function open(page, text = source) {
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.locator("#file-input").setInputFiles({ name: "outputs.ccgo", mimeType: "text/plain", buffer: Buffer.from(text) });
}

test("term and eval automatically show different function representations and survive reload", async ({ page }, testInfo) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await open(page);
  await expect(outputs(page)).toHaveCount(3);
  await expect(outputs(page).nth(0)).toContainText("return (1 + 2)");
  await expect(outputs(page).nth(1)).toContainText("return 3");
  await expect(outputs(page).nth(2)).toContainText("3 : int");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await editor(page).press("Control+g");
  const field = page.locator(".quick-input-widget input");
  await field.fill(":5:1");
  await field.press("Enter");
  await expect(field).not.toBeVisible();
  await editor(page).press("Shift+Enter");
  await expect(outputs(page)).toHaveCount(3);
  await expect(page.locator('[data-output-command="term"]')).toContainText("return (1 + 2)");
  await page.screenshot({ path: testInfo.outputPath("term-and-eval.png") });
  await page.locator('[data-output-command="term"]').getByRole("button", { name: "Expand evaluation result" }).click();
  await expect(page.locator("#evaluation-dialog")).toContainText("1 + 2");
  await page.keyboard.press("Escape");
  const download = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download", exact: true }).click();
  expect(await readFile(await (await download).path(), "utf8")).toBe(source);
  await page.reload();
  await expect(outputs(page)).toHaveCount(3);
  await expect(outputs(page).nth(0)).toContainText("return (1 + 2)");
  await expect(outputs(page).nth(1)).toContainText("return 3");
});

test("editing recomputes commands and removing them removes their output", async ({ page }) => {
  await open(page);
  await expect(outputs(page)).toHaveCount(3);
  await editor(page).press("ControlOrMeta+A");
  await page.keyboard.insertText(source.replace("1 + 2", "2 + 2"));
  await expect(outputs(page)).toHaveCount(3);
  await expect(outputs(page).nth(0)).toContainText("2 + 2");
  await expect(outputs(page).nth(1)).toContainText("return 4");
  await expect(outputs(page).nth(2)).toContainText("4 : int");
  await outputs(page).nth(0).getByRole("button", { name: "Dismiss evaluation result" }).click();
  await expect(outputs(page)).toHaveCount(2);
  await editor(page).press("ArrowUp");
  await expect(page.locator("#expected-type")).toBeVisible();
  await expect(outputs(page)).toHaveCount(2);
  await editor(page).press("ControlOrMeta+A");
  await page.keyboard.insertText("package examples\nconst answer = 42\n");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(outputs(page)).toHaveCount(0);
});

test("commands use local versions and show blocked queries beside independent results", async ({ page }) => {
  await open(page, `package examples
func Local(x int) int {
    var count = 1
    count++
    eval count
    term x
    return count
}
const unfinished int = ?
eval unfinished
eval 42
`);
  await expect(outputs(page)).toHaveCount(4);
  await expect(outputs(page).nth(0)).toContainText("2 : int");
  await expect(outputs(page).nth(1)).toContainText("x : int");
  await expect(outputs(page).nth(2)).toHaveClass(/error/);
  await expect(outputs(page).nth(2)).toContainText("incomplete");
  await expect(outputs(page).nth(3)).toContainText("42 : int");
});

test("extract displays named proof-erased code without reducing the runtime body", async ({ page }, testInfo) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await open(page, `package examples
type Truth = Prop struct {}
type Certified struct { Value int; Proof Truth }
func Double(n int, proof Truth) Certified {
    return Certified{Value: n+n, Proof: proof}
}
extract DoubleCode = Double
extract Proof = Truth{}
`);
  await expect(outputs(page)).toHaveCount(2);
  const code = page.locator('[data-output-command="extract"]').filter({ hasText: "DoubleCode" });
  await expect(code).toContainText("func DoubleCode(n int) struct {Value int}");
  await expect(code).toContainText("(n + n)");
  await expect(code).not.toContainText("Truth");
  await expect(outputs(page).nth(1)).toContainText("erased (no runtime code)");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await editor(page).press("Control+g");
  const field = page.locator(".quick-input-widget input");
  await field.fill(":7:1");
  await field.press("Enter");
  await expect(field).not.toBeVisible();
  await editor(page).press("Shift+Enter");
  await expect(outputs(page)).toHaveCount(2);
  await page.screenshot({ path: testInfo.outputPath("extract.png") });
  await code.getByRole("button", { name: "Expand evaluation result" }).click();
  await expect(page.locator("#evaluation-dialog")).toContainText("DoubleCode");
  await page.keyboard.press("Escape");
});
