import { test, expect } from "@playwright/test";
import { readFile } from "node:fs/promises";
import { execFileSync } from "node:child_process";
import { tutorialStatus } from "./fixtures.mjs";

const input = page => page.getByRole("textbox", { name: "ccgo source editor", exact: true });
const moduleFolder = (page, name) => page.getByRole("treeitem", { name, exact: true }).locator("..");

async function create(page, folder, filename) {
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.getByLabel("Folder", { exact: true }).selectOption({ label: folder });
  await page.getByLabel("Filename", { exact: true }).fill(filename);
  await page.getByRole("button", { name: "Create file", exact: true }).click();
}

async function download(page, name = "Download") {
  const event = page.waitForEvent("download");
  await page.getByRole("button", { name, exact: true }).click();
  return event;
}

async function selectPath(page, path) {
  if (path === "/") return page.getByRole("button", { name: "Select root folder", exact: true }).click();
  const parts = path.split("/");
  for (let i = 1; i < parts.length; i++) {
    const folder = page.locator(`#file-tree [data-tree-path=${JSON.stringify(parts.slice(0, i).join("/"))}]`);
    if (await folder.getAttribute("aria-expanded") !== "true") await folder.click();
  }
  await page.locator(`#file-tree [data-tree-path=${JSON.stringify(path)}]`).click();
}

async function archive(page, folder) {
  await selectPath(page, folder);
  const file = await download(page);
  const entries = JSON.parse(execFileSync("python3", ["-c", "import zipfile,json,sys; z=zipfile.ZipFile(sys.argv[1]); assert z.testzip() is None; print(json.dumps({n:z.read(n).decode('utf-8') for n in z.namelist()}))", await file.path()], { encoding: "utf8" }));
  return { file, entries };
}

test("one tree exposes editable module files and validates their configuration", async ({ page }, testInfo) => {
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await expect(page.getByRole("treeitem", { name: "workspace", exact: true })).toHaveCount(0);
  await expect(page.locator('#file-tree button:not([role="treeitem"])')).toHaveCount(0);
  await expect(page.getByRole("treeitem", { name: /^(Files|Examples)$/ })).toHaveCount(0);
  const imports = moduleFolder(page, "imports");
  await imports.getByRole("treeitem", { name: "ccgo.mod", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Module configuration");
  await expect(page.locator("#type-caption")).toContainText("Module example.com/proofs");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await input(page).press("ControlOrMeta+A");
  await page.keyboard.insertText("broken module\n");
  await expect(page.locator("#check-status")).toHaveText("Invalid module");
  await expect(page.locator("#error-banner")).toBeHidden();
  await input(page).press("ControlOrMeta+A");
  await page.keyboard.insertText("module example.com/proofs\n");
  await expect(page.locator("#check-status")).toHaveText("Module configuration");
  await input(page).press("ControlOrMeta+A");
  await page.keyboard.insertText("module example.com/personal\n");
  await expect(page.locator("#check-status")).toHaveText("Module configuration");
  await page.getByRole("button", { name: "Compare / update", exact: true }).click();
  await page.getByRole("button", { name: "Keep copy and restore original", exact: true }).click();
  await expect(page.locator("#type-caption")).toContainText("Module example.com/proofs");
  await page.getByRole("tab", { name: "ccgo-copy.mod", exact: true }).click();
  await expect(page.locator("#type-caption")).toContainText("Module example.com/personal");
  await imports.getByRole("treeitem", { name: "ccgo.mod", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Module configuration");
  await page.screenshot({ path: testInfo.outputPath("workspace-module.png") });
  await imports.getByRole("treeitem", { name: "main.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("1 incomplete dependency");
});

test("one selection drives toolbar actions without an extra root level or inline buttons", async ({ page }, testInfo) => {
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  const selected = page.locator('#file-tree [aria-selected="true"]');
  await expect(selected).toHaveCount(1);
  const imports = page.locator('#file-tree [data-tree-path="examples/imports"]');
  await selectPath(page, "examples/imports");
  await expect(selected).toHaveCount(1);
  await expect(selected).toHaveAttribute("data-tree-path", "examples/imports");
  await expect(page.getByRole("button", { name: "Delete", exact: true })).toBeDisabled();
  await imports.press("ArrowRight");
  await imports.press("ArrowRight");
  await expect(selected).toHaveAttribute("data-tree-path", "examples/imports/logic");
  await page.locator(":focus").press("ArrowLeft");
  await page.locator(":focus").press("ArrowDown");
  await expect(selected).toHaveCount(1);
  await expect(selected).toHaveAttribute("data-tree-path", "examples/imports/ccgo.mod");
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  await expect(page.getByRole("button", { name: "Delete", exact: true })).toBeEnabled();
  const file = await download(page);
  expect(await readFile(await file.path(), "utf8")).toBe("module example.com/proofs\n");
  const tree = await page.locator("#file-tree").boundingBox();
  const top = await page.locator('#file-tree > details > summary').first().boundingBox();
  expect(top.x - tree.x).toBeLessThan(12);
  await page.screenshot({ path: testInfo.outputPath("explorer-selection.png") });
});

test("new files show their exact folder and can extend examples or live at the root", async ({ page }, testInfo) => {
  await page.goto("./#file=riemann/riemann.ccgo");
  await page.getByRole("tab", { name: "tutorial.ccgo", exact: true }).click();
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.getByLabel("Folder", { exact: true }).selectOption({ label: "/" });
  await page.getByLabel("Filename", { exact: true }).fill("test");
  await expect(page.locator("#new-file-path")).toHaveText("/test.ccgo");
  await page.getByRole("button", { name: "Create file", exact: true }).click();
  await expect(page.locator("#filename")).toHaveText("test.ccgo");
  await page.keyboard.insertText("const answer = 42\n");
  await expect(page.locator('#file-tree > .explorer-file').filter({ hasText: /^test\.ccgo$/ })).toBeVisible();
  await page.getByRole("treeitem", { name: "riemann", exact: true }).click();
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await expect(page.getByLabel("Folder", { exact: true })).toHaveValue("example:riemann");
  await page.getByLabel("Filename", { exact: true }).fill("extra");
  await expect(page.locator("#new-file-path")).toHaveText("/examples/riemann/extra.ccgo");
  await page.screenshot({ path: testInfo.outputPath("new-file-location.png") });
  await page.getByRole("button", { name: "Create file", exact: true }).click();
  await expect(page.locator(".view-lines")).toContainText("package riemann");
  await page.reload();
  await expect(moduleFolder(page, "riemann").getByRole("treeitem", { name: "extra.ccgo", exact: true })).toBeVisible();
  await expect(page.getByRole("treeitem", { name: "test.ccgo", exact: true })).toBeVisible();
});

test("new folders use the selection, survive empty reloads and can be deleted when empty", async ({ page }) => {
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await selectPath(page, "examples/imports/logic");
  await page.getByRole("button", { name: "New folder", exact: true }).click();
  await expect(page.getByLabel("Folder", { exact: true })).toHaveValue("example:imports:logic");
  await page.getByLabel("Folder name", { exact: true }).fill("practice/empty");
  await expect(page.locator("#new-file-path")).toHaveText("/examples/imports/logic/practice/empty/");
  await page.getByRole("button", { name: "Create folder", exact: true }).click();
  await expect(page.locator('#file-tree [aria-selected="true"]')).toHaveAttribute("data-tree-path", "examples/imports/logic/practice/empty");
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  await page.getByRole("button", { name: "New folder", exact: true }).click();
  await expect(page.getByLabel("Folder", { exact: true })).toHaveValue("example:imports:logic/practice/empty");
  await page.getByLabel("Folder name", { exact: true }).fill("child");
  await page.getByRole("button", { name: "Create folder", exact: true }).click();
  await page.reload();
  const zip = await archive(page, "examples/imports/logic/practice");
  expect(zip.entries).toEqual({ "practice/": "", "practice/empty/": "", "practice/empty/child/": "" });
  await selectPath(page, "examples/imports/logic/practice/empty");
  const remove = page.getByRole("button", { name: "Delete", exact: true });
  await expect(remove).toBeDisabled();
  await selectPath(page, "examples/imports/logic/practice/empty/child");
  await expect(remove).toBeEnabled();
  page.once("dialog", dialog => dialog.dismiss());
  await remove.click();
  await expect(page.getByRole("treeitem", { name: "child", exact: true })).toBeVisible();
  page.once("dialog", async dialog => { expect(dialog.message()).toContain("/examples/imports/logic/practice/empty/child"); await dialog.accept(); });
  await remove.click();
  await expect(page.getByRole("treeitem", { name: "child", exact: true })).toHaveCount(0);
  await expect(remove).toBeEnabled();
  await create(page, "examples/imports/logic/practice/empty/", "temporary");
  page.once("dialog", dialog => dialog.accept());
  await remove.click();
  await page.reload();
  await selectPath(page, "examples/imports/logic/practice/empty");
  await expect(page.getByRole("treeitem", { name: "child", exact: true })).toHaveCount(0);
  await expect(remove).toBeEnabled();
  page.once("dialog", dialog => dialog.accept());
  await remove.click();
  await page.reload();
  await expect(page.getByRole("treeitem", { name: "empty", exact: true })).toHaveCount(0);
  await selectPath(page, "/");
  await expect(remove).toBeDisabled();
});

test("every folder exports its latest text and subfolders as a valid ZIP", async ({ page }) => {
  await page.goto("./");
  await create(page, "examples/imports/logic/", "extra");
  await page.keyboard.insertText('const label string = "α"\n');
  const { file, entries } = await archive(page, "examples/imports");
  expect(file.suggestedFilename()).toBe("imports.zip");
  expect(entries["imports/ccgo.mod"]).toBe("module example.com/proofs\n");
  expect(entries["imports/logic/extra.ccgo"]).toBe('package logic\n\nconst label string = "α"\n');
  expect(entries["imports/logic/identity.ccgo"]).toContain("return ?");
  const subfolder = await archive(page, "examples/imports/logic");
  expect(subfolder.entries["logic/extra.ccgo"]).toBe(entries["imports/logic/extra.ccgo"]);
  expect(subfolder.entries["logic/ccgo.mod"]).toBeUndefined();
  const root = await archive(page, "/");
  expect(root.entries["workspace/examples/imports/logic/extra.ccgo"]).toBe(entries["imports/logic/extra.ccgo"]);
  expect(root.entries["workspace/examples/riemann/ccgo.mod"]).toBeDefined();
  expect(root.entries["workspace/examples/tutorial/tutorial.ccgo"]).toContain("WELCOME TO CCGO");
});

test("the toolbar deletes the selected file only after confirmation and preserves other editor contents", async ({ page }) => {
  await page.goto("./");
  await create(page, "/", "temporary");
  await page.keyboard.insertText("const answer = 42\n");
  await page.getByRole("tab", { name: "tutorial.ccgo", exact: true }).click();
  await selectPath(page, "temporary.ccgo");
  const remove = page.getByRole("button", { name: "Delete", exact: true });
  page.once("dialog", async dialog => { expect(dialog.message()).toContain("temporary.ccgo"); await dialog.dismiss(); });
  await remove.click();
  await expect(page.getByRole("treeitem", { name: "temporary.ccgo", exact: true })).toBeVisible();
  page.once("dialog", dialog => dialog.accept());
  await remove.click();
  await expect(page.getByRole("treeitem", { name: "temporary.ccgo", exact: true })).toHaveCount(0);
  await expect(page.getByRole("tab", { name: "temporary.ccgo", exact: true })).toHaveCount(0);
  await page.getByRole("tab", { name: "tutorial.ccgo", exact: true }).click();
  const file = await download(page);
  expect(await readFile(await file.path(), "utf8")).toBe(await readFile(new URL("../tutorial.ccgo", import.meta.url), "utf8"));
  await page.reload();
  await expect(page.getByRole("treeitem", { name: "temporary.ccgo", exact: true })).toHaveCount(0);
  await create(page, "/", "last");
  for (const filename of ["tutorial.ccgo", "riemann.ccgo"])
    await page.getByRole("button", { name: `Close ${filename}`, exact: true }).click();
  page.once("dialog", dialog => dialog.accept());
  await page.getByRole("button", { name: "Delete", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Open or create a file");
  await expect(page.getByRole("tab")).toHaveCount(0);
  await page.reload();
  await expect(page.locator("#check-status")).toHaveText("Open or create a file");
});

test("deleted bundled files stay deleted after reload and folder actions fit a mobile viewport", async ({ page }, testInfo) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("./");
  if (!(await page.locator("#explorer").isVisible())) await page.getByRole("button", { name: "Files", exact: true }).click();
  await selectPath(page, "examples/riemann");
  await expect(page.getByRole("button", { name: "Download", exact: true })).toBeVisible();
  await expect(page.getByRole("button", { name: "Delete", exact: true })).toBeDisabled();
  expect(await page.locator("#explorer-selection").evaluate(node => node.clientHeight >= node.scrollHeight)).toBe(true);
  await page.screenshot({ path: testInfo.outputPath("workspace-mobile.png") });
  await selectPath(page, "examples/tutorial/tutorial.ccgo");
  page.once("dialog", dialog => dialog.accept());
  await page.getByRole("button", { name: "Delete", exact: true }).click();
  await expect(page.locator("#filename")).toHaveText("riemann.ccgo");
  await page.reload();
  await expect(page.getByRole("treeitem", { name: "tutorial.ccgo", exact: true })).toHaveCount(0);
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
});

test("a root ccgo.mod connects ordinary files and deleting a dependency rechecks its importer", async ({ page }) => {
  await page.goto("./");
  await create(page, "/", "ccgo.mod");
  await expect(page.locator("#check-status")).toHaveText("Module configuration");
  await create(page, "/", "logic/identity.ccgo");
  await input(page).press("ControlOrMeta+A");
  await page.keyboard.insertText("package logic\nfunc Identity(T Type, x T) T { return x }\n");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await create(page, "/", "main.ccgo");
  const source = 'package main\nimport "playground/logic"\nconst answer = logic.Identity(42)\n';
  await input(page).press("ControlOrMeta+A");
  await page.keyboard.insertText(source);
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await input(page).press("ArrowUp");
  await input(page).press("Shift+Enter");
  await expect(page.locator(".evaluation-output")).toContainText("42");
  await page.getByRole("tab", { name: "tutorial.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await input(page).press("ControlOrMeta+Home");
  await page.keyboard.insertText("// personal notes\n");
  await page.getByRole("button", { name: "Compare / update", exact: true }).click();
  await page.getByRole("button", { name: "Keep copy and restore original", exact: true }).click();
  await page.getByRole("tab", { name: "main.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await selectPath(page, "logic/identity.ccgo");
  page.once("dialog", dialog => dialog.accept());
  await page.getByRole("button", { name: "Delete", exact: true }).click();
  await page.getByRole("tab", { name: "main.ccgo", exact: true }).click();
  await expect(page.locator("#problem-count")).toHaveText(/^[1-9]\d*$/);
  const file = await download(page);
  expect(await readFile(await file.path(), "utf8")).toBe(source);
  await page.reload();
  await expect(page.locator('#file-tree [data-tree-path="logic/identity.ccgo"]')).toHaveCount(0);
  await expect(page.locator("#problem-count")).toHaveText(/^[1-9]\d*$/);
});
