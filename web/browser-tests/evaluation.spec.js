import { test, expect } from "@playwright/test";
import { readFile } from "node:fs/promises";

test.beforeEach(async ({ page }) => {
  await page.addInitScript(() => {
    if (!sessionStorage.getItem("evaluation-test-started")) {
      localStorage.clear();
      localStorage.setItem("ccgo.theme", "false");
      sessionStorage.setItem("evaluation-test-started", "true");
    }
  });
});

const input = (page) =>
  page.getByRole("textbox", { name: "ccgo source editor", exact: true });
const results = (page) =>
  page.getByRole("status", { name: "Evaluation result", exact: true });

async function open(page, source, name = "evaluation.ccgo") {
  await page.locator("#file-input").setInputFiles({
    name,
    mimeType: "text/plain",
    buffer: Buffer.from(source),
  });
  await expect(page.locator("#filename")).toHaveText(name);
  await expect(page.locator(".inspector")).toHaveAttribute(
    "aria-busy",
    "false",
  );
}

async function goToLine(page, location) {
  await input(page).press("Control+g");
  const field = page.locator(".quick-input-widget input");
  await field.fill(`:${location}`);
  await field.press("Enter");
}

async function delayChanges(page) {
  await page.addInitScript(() => {
    const send = Worker.prototype.postMessage;
    Worker.prototype.postMessage = function (message, ...options) {
      if (message?.method === "textDocument/didChange")
        setTimeout(() => send.call(this, message, ...options), 400);
      else send.call(this, message, ...options);
    };
  });
}

test("Shift+Enter keeps separate inline results without changing source", async ({
  page,
}, testInfo) => {
  await page.goto("./");
  const source =
    'package demo\nfunc Double(n int) int { return n * 2 }\nDouble(21)\nvar message = "hello, ccgo"\n';
  await open(page, source);
  await goToLine(page, "3:5");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText("42 : int");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toHaveCount(1);
  await goToLine(page, "4:5");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toHaveCount(2);
  await expect(results(page).last()).toContainText(
    'message = "hello, ccgo" : string',
  );
  await page.screenshot({ path: testInfo.outputPath("evaluation.png") });
  const download = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download", exact: true }).click();
  expect(await readFile(await (await download).path(), "utf8")).toBe(source);
  await page
    .getByRole("button", { name: "Dismiss evaluation result" })
    .first()
    .click();
  await expect(results(page)).toHaveCount(1);
});

test("a selected subexpression evaluates in the document's context", async ({
  page,
}) => {
  await page.goto("./");
  await open(page, "package demo\nvar answer = (40 + 2) * 3\n");
  await goToLine(page, "2:15");
  for (let i = 0; i < "40 + 2".length; i++)
    await input(page).press("Shift+ArrowRight");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText("42 : int");
  await expect(results(page)).not.toContainText("answer =");
  await expect(results(page)).not.toContainText("126");
});

test("open terms show inline errors while independent values still run", async ({
  page,
}) => {
  await page.goto("./");
  await open(
    page,
    "package demo\nvar unfinished int = ?\nvar dependent = unfinished\nvar answer = 42\n",
  );
  await goToLine(page, "2:5");
  await expect(
    page.getByRole("button", { name: "Evaluate current term", exact: true }),
  ).toBeDisabled();
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText(
    "cannot evaluate an incomplete term",
  );
  await expect(page.locator(".evaluation-value")).toHaveCount(0);
  await expect(page.locator("body")).toHaveAttribute("data-service", "ready");
  await goToLine(page, "4:5");
  await input(page).press("Shift+Enter");
  await expect(page.locator(".evaluation-value")).toHaveText(
    "answer = 42 : int",
  );
  await expect(page.locator("#goal-count")).toHaveText("1");
});

test("Shift+Enter waits for real pending checks and edits invalidate results", async ({
  page,
}) => {
  await delayChanges(page);
  await page.goto("./");
  await open(page, "var answer = 40 + 2\n");
  await input(page).press("ControlOrMeta+A");
  await page.keyboard.insertText("var answer = 40 + 3");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText("Evaluating…");
  await expect(results(page)).toContainText("answer = 43 : int");
  await input(page).press("ControlOrMeta+A");
  await page.keyboard.insertText("var answer int = ?");
  await expect(results(page)).toHaveCount(0);
  await expect(page.locator("#goal-count")).toHaveText("1");
  await expect(results(page)).toHaveCount(0);
});

test("the hover arrow runs terms and tab results stay separate", async ({
  page,
}) => {
  await page.goto("./");
  await open(page, "40 + 2\n");
  await page.locator(".view-line").first().hover();
  await expect(page.locator(".ccgo-run-glyph")).toBeVisible();
  await page.locator(".ccgo-run-glyph").click();
  await expect(results(page)).toContainText("42 : int");
  await open(page, "6 * 7\n", "other.ccgo");
  await expect(results(page)).toHaveCount(0);
  await goToLine(page, "1:1");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText("42 : int");
  await page.getByRole("tab", { name: "evaluation.ccgo", exact: true }).click();
  await expect(results(page)).toHaveCount(1);
  await expect(results(page)).toContainText("42 : int");
  await input(page).press("ControlOrMeta+End");
  await page.keyboard.insertText("// changed");
  await expect(results(page)).toHaveCount(0);
  await page.getByRole("tab", { name: "other.ccgo", exact: true }).click();
  await expect(results(page)).toHaveCount(0);
});

test("late worker results cannot reappear after a source edit", async ({
  page,
}) => {
  await page.addInitScript(() => {
    const descriptor = Object.getOwnPropertyDescriptor(
      Worker.prototype,
      "onmessage",
    );
    window.deliveredEvaluations = 0;
    Object.defineProperty(Worker.prototype, "onmessage", {
      get: descriptor.get,
      set(handler) {
        descriptor.set.call(this, (event) => {
          if (event.data.result?.values) {
            setTimeout(() => {
              handler(event);
              window.deliveredEvaluations++;
            }, 400);
          } else handler(event);
        });
      },
    });
  });
  await page.goto("./");
  await open(page, "var answer = 42");
  await goToLine(page, "1:1");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText("Evaluating…");
  await input(page).press("ControlOrMeta+A");
  await page.keyboard.insertText("var answer = 43");
  await page.waitForFunction(() => window.deliveredEvaluations === 1);
  await expect(results(page)).toHaveCount(0);
  await expect(page.locator("#check-status")).toHaveText("Checked");
});

test("inline results follow scrolling and stay inside the resized editor", async ({
  page,
}) => {
  await page.goto("./");
  const source = [
    "var answer = 42",
    ...Array.from({ length: 70 }, (_, i) => `var value${i} = ${i}`),
  ].join("\n");
  await open(page, source);
  await goToLine(page, "1:1");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText("answer = 42 : int");
  await goToLine(page, "70:1");
  await expect(page.locator(".evaluation-output")).toBeHidden();
  await goToLine(page, "1:1");
  await expect(results(page)).toBeVisible();
  await page.setViewportSize({ width: 950, height: 800 });
  await expect(async () => {
    const result = await results(page).boundingBox();
    const editor = await page.locator("#editor").boundingBox();
    expect(result.x).toBeGreaterThan(editor.x);
    expect(result.x + result.width).toBeLessThanOrEqual(
      editor.x + editor.width + 1,
    );
  }).toPass();
});

test("long results expand into an indented highlighted read-only editor", async ({
  page,
}, testInfo) => {
  await page.goto("./");
  await open(
    page,
    'package demo\ntype Item struct { Name string; Count int }\ntype Pair struct { First Item; Second Item }\nvar answer Pair = Pair{First: Item{Name: "first item with a longer description", Count: 42}, Second: Item{Name: "second item with a longer description", Count: 7}}\n',
  );
  await goToLine(page, "4:5");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText(
    "first item with a longer description",
  );
  await page
    .getByRole("button", { name: "Expand evaluation result", exact: true })
    .click();
  const dialog = page.getByRole("dialog", {
    name: "Evaluation result",
    exact: true,
  });
  await expect(dialog).toBeVisible();
  const expanded = page.getByRole("textbox", {
    name: "Expanded evaluation result",
    exact: true,
  });
  await expect(expanded).not.toBeEditable();
  const before = await dialog.locator(".view-lines").textContent();
  await expanded.press("x");
  await expect(dialog.locator(".view-lines")).toHaveText(before);
  await expect(dialog.locator(".view-line")).not.toHaveCount(1);
  const lines = await dialog.locator(".view-line").allTextContents();
  expect(
    lines.some((line) => /^ {8}Name/.test(line.replace(/\u00a0/g, " "))),
  ).toBeTruthy();
  const colors = await dialog
    .locator(".view-line span span")
    .evaluateAll((nodes) => [
      ...new Set(
        nodes
          .filter((node) => node.textContent.trim())
          .map((node) => getComputedStyle(node).color),
      ),
    ]);
  expect(colors.length).toBeGreaterThanOrEqual(3);
  await page.screenshot({ path: testInfo.outputPath("expanded-result.png") });
  await expanded.press("Escape");
  await expect(dialog).toBeHidden();
  await expect(results(page)).toHaveCount(1);
});

test("Play is enabled only for a checked term or complete evaluable selection", async ({
  page,
}) => {
  await page.goto("./");
  const source =
    'package demo\n// comment\nvar answer = 42\n\nfunc Incomplete(x int) int { return x + ? }\nvar text = "ok"\nvar wrong int = "no"\n';
  await open(page, source);
  const play = page.getByRole("button", {
    name: "Evaluate current term",
    exact: true,
  });
  for (const location of ["1:4", "2:5", "4:1", "5:5", "7:10"]) {
    await goToLine(page, location);
    await expect(play).toBeDisabled();
  }
  await goToLine(page, "3:5");
  await expect(play).toBeEnabled();
  for (let i = 0; i < 3; i++) await input(page).press("Shift+ArrowRight");
  await expect(play).toBeDisabled();
  await goToLine(page, "3:14");
  await input(page).press("Shift+ArrowRight");
  await input(page).press("Shift+ArrowRight");
  await expect(play).toBeEnabled();
  await play.click();
  await expect(results(page)).toContainText("42 : int");
  const column =
    source.split("\n")[4].indexOf("return x") + "return ".length + 1;
  await goToLine(page, `5:${column}`);
  await input(page).press("Shift+ArrowRight");
  await expect(play).toBeEnabled();
  await play.click();
  await expect(page.locator(".evaluation-value").last()).toHaveText("x : int");
});

test("typing inside an evaluated term immediately removes its output and disables Play until checked", async ({
  page,
}) => {
  await delayChanges(page);
  await page.goto("./");
  await open(page, "var answer = 40 + 2");
  await goToLine(page, "1:16");
  await input(page).press("Shift+Enter");
  await expect(results(page)).toContainText("answer = 42 : int");
  await input(page).press("ArrowLeft");
  await page.keyboard.insertText("1");
  await expect(results(page)).toHaveCount(0);
  const play = page.getByRole("button", {
    name: "Evaluate current term",
    exact: true,
  });
  await expect(play).toBeDisabled();
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(play).toBeEnabled();
  await expect(results(page)).toHaveCount(0);
  await play.click();
  await expect(results(page)).toContainText("answer = 412 : int");
});
