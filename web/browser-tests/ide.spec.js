import { test, expect } from "@playwright/test";
import { mkdtemp, mkdir, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { sources, tutorialStatus, tutorialGoalCount } from "./fixtures.mjs";

test.beforeEach(async ({ page }) => {
  await page.addInitScript(() => {
    if (!sessionStorage.getItem("test-started")) {
      localStorage.clear();
      localStorage.setItem("ccgo.theme", "false");
      sessionStorage.setItem("test-started", "true");
    }
  });
});

async function revealExplorer(page) {
  if (!(await page.locator("#explorer").isVisible()))
    await page.getByRole("button", { name: "Files", exact: true }).click();
}

async function openFile(page, filename) {
  await revealExplorer(page);
  let root = page.locator("#file-tree");
  const parts = filename.split("/");
  for (const part of parts.slice(0, -1)) {
    const folder = root.getByRole("treeitem", { name: part, exact: true });
    if ((await folder.getAttribute("aria-expanded")) !== "true")
      await folder.click();
    root = folder.locator("..");
  }
  const file =
    parts.length === 1
      ? root.getByTitle(filename, { exact: true })
      : root.getByRole("treeitem", { name: parts.at(-1), exact: true });
  await file.click();
}

async function openExample(page, name) {
  await openFile(
    page,
    name === "imports" ? "imports/main.ccgo" : `${name}.ccgo`,
  );
}

// Inspect the rendered overview pixels, without reading Monaco's internal models.
async function overviewPoint(page, kind) {
  return page.locator(".decorationsOverviewRuler").evaluate((canvas, kind) => {
    const colors =
      kind === "goal"
        ? [
            [162, 103, 16],
            [245, 188, 100],
          ]
        : [
            [213, 76, 67],
            [246, 141, 134],
          ];
    const { data } = canvas
      .getContext("2d")
      .getImageData(0, 0, canvas.width, canvas.height);
    const points = [];
    for (let y = 0; y < canvas.height; y++) {
      for (let x = 0; x < canvas.width; x++) {
        const index = (y * canvas.width + x) * 4;
        if (
          data[index + 3] &&
          colors.some((color) =>
            color.every((channel, i) => data[index + i] === channel),
          )
        ) {
          points.push({ x, y });
          break;
        }
      }
    }
    if (!points.length) return null;
    const point = points[Math.floor(points.length / 2)];
    const rect = canvas.getBoundingClientRect();
    return {
      x: rect.left + ((point.x + 0.5) * rect.width) / canvas.width,
      y: rect.top + ((point.y + 0.5) * rect.height) / canvas.height,
    };
  }, kind);
}

async function expectOverview(page, kind, visible = true) {
  await expect
    .poll(async () => !!(await overviewPoint(page, kind)))
    .toBe(visible);
}

async function clickOverview(page, kind) {
  await expectOverview(page, kind);
  const point = await overviewPoint(page, kind);
  await page.mouse.click(point.x, point.y);
}

async function checkedLineNumbers(page) {
  return page.locator("#editor").evaluate((editor) => {
    const backgrounds = [...editor.querySelectorAll(".ccgo-checked-line")].map(
      (node) => node.getBoundingClientRect(),
    );
    return [...editor.querySelectorAll(".line-numbers")]
      .filter((node) =>
        backgrounds.some(
          (rect) => Math.abs(rect.top - node.getBoundingClientRect().top) < 1,
        ),
      )
      .map((node) => Number(node.textContent.trim()));
  });
}

async function load(page) {
  await page.goto("./");
  await openFixture(page, "identity");
  await expect(page.locator("#expected-type")).toHaveText("T");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
}

test("new documents open the complete tutorial at the beginning", async ({
  page,
}) => {
  await page.goto("./");
  await expect(
    page.getByRole("treeitem", { name: "tutorial.ccgo", exact: true }),
  ).toHaveAttribute("aria-selected", "true");
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await expect(page.locator("#problem-count")).toHaveText("0");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 1, Col 1");
  await expect(page.locator(".view-lines")).toContainText("WELCOME TO CCGO");
  await page.getByRole("button", { name: "Files", exact: true }).click();
  await page.setViewportSize({ width: 900, height: 900 });
  await expect(
    page
      .locator(".view-line span span")
      .filter({ hasText: /definition.is.checked\./ })
      .first(),
  ).toBeInViewport({ ratio: 1 });
  await revealExplorer(page);
  const downloadPromise = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download", exact: true }).click();
  const download = await downloadPromise;
  expect(download.suggestedFilename()).toBe("tutorial.ccgo");
  const source = await readFile(await download.path(), "utf8");
  for (const chapter of [
    "func Swap(",
    "type Equal(",
    "func DeMorgan(",
    "G-------------H",
    "const universeTwo Type(3) = Type(2)",
    "type UniverseLargeProof",
    "type Vec(",
    "EXERCISE SOLUTIONS",
  ]) {
    expect(source).toContain(chapter);
  }
  await page.getByRole("button", { name: "Next goal" }).click();
  await expect(page.locator("#expected-type")).toHaveText("int");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await expect(page.locator(".view-lines")).toContainText(
    "const LiteralPractice",
  );
});

async function openSource(page, source, filename = "test.ccgo") {
  await page.locator("#file-input").setInputFiles({
    name: filename,
    mimeType: "text/plain",
    buffer: Buffer.from(source),
  });
}

async function openFixture(page, name) {
  await openSource(page, sources[name], `${name}.ccgo`);
}

test("the Explorer contains every example once and reopening the import demo preserves its proof", async ({
  page,
}) => {
  await page.goto("./");
  for (const filename of [
    "tutorial.ccgo",
    "lean-tutorial.ccgo",
    "tactic-extensions.ccgo",
    "riemann.ccgo",
    "main.ccgo",
  ])
    await expect(
      page.getByRole("treeitem", { name: filename, exact: true }),
    ).toHaveCount(1);
  const gallery = page.getByRole("treeitem", { name: "examples", exact: true }).locator("..");
  await expect(gallery.locator(':scope > [role="group"] > .tree-file-row > .explorer-file')).toHaveText(["lean-tutorial.ccgo", "tactic-extensions.ccgo", "tutorial.ccgo"]);
  for (const name of ["swap", "dependent", "proofs", "errors", "complete"])
    await expect(page.getByRole("treeitem", { name: `${name}.ccgo`, exact: true })).toHaveCount(0);
  await expect(page.locator("select:visible")).toHaveCount(0);
  await expect(page.getByRole("button", { name: /^Check/ })).toHaveCount(0);
  for (const name of ["New file", "Open file", "Open project", "Download"])
    await expect(
      page.locator("#explorer").getByRole("button", { name, exact: true }),
    ).toBeVisible();

  await openExample(page, "imports");
  await expect(page.locator("#check-status")).toHaveText(
    "1 incomplete dependency",
  );
  await openFile(page, "imports/logic/identity.ccgo");
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText(
    "package logic\nfunc Identity(T Type, x T) T { return x }\n",
  );
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await openFixture(page, "identity");
  await expect(
    page.getByRole("tab", { name: "identity.ccgo", exact: true }),
  ).toHaveCount(1);
  await expect(
    page.getByRole("tab", { name: "logic/identity.ccgo", exact: true }),
  ).toHaveCount(1);
  for (let i = 0; i < 2; i++) {
    await openExample(page, "imports");
    await expect(page.locator("#check-status")).toHaveText("Checked");
    await openExample(page, "tutorial");
  }
  await expect(
    page.getByRole("treeitem", { name: "imports", exact: true }),
  ).toHaveCount(1);
  await expect(
    page.getByRole("treeitem", { name: "main.ccgo", exact: true }),
  ).toHaveCount(1);
  await expect(
    page.getByRole("tab", { name: "main.ccgo", exact: true }),
  ).toHaveCount(1);
  await page.reload();
  await openExample(page, "imports");
  await expect(page.locator("#check-status")).toHaveText("Checked");
});

test("collapsed tree groups and active folders stay closed across tabs and reloads", async ({
  page,
}) => {
  await page.goto("./");
  const examples = page.getByRole("treeitem", {
    name: "examples",
    exact: true,
  });
  await examples.click();
  await expect(examples).toHaveAttribute("aria-expanded", "false");
  await page.getByRole("tab", { name: "tutorial.ccgo", exact: true }).click();
  await expect(examples).toHaveAttribute("aria-expanded", "false");
  await expect(
    page.getByRole("treeitem", { name: "tutorial.ccgo", exact: true }),
  ).toBeHidden();
  await page.reload();
  await expect(examples).toHaveAttribute("aria-expanded", "false");
  await examples.press("ArrowRight");
  await expect(examples).toHaveAttribute("aria-expanded", "true");
  await examples.press("ArrowLeft");
  await expect(examples).toHaveAttribute("aria-expanded", "false");
  await examples.click();
  await openExample(page, "imports");
  await openFile(page, "imports/logic/identity.ccgo");
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  const logic = page
    .getByRole("treeitem", { name: "imports", exact: true })
    .locator("..")
    .getByRole("treeitem", { name: "logic", exact: true });
  await logic.click();
  await expect(logic).toHaveAttribute("aria-expanded", "false");
  await page.getByRole("tab", { name: "identity.ccgo", exact: true }).click();
  await expect(logic).toHaveAttribute("aria-expanded", "false");
  await page.reload();
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(logic).toHaveAttribute("aria-expanded", "false");
  await expect(
    page
      .locator("#file-tree")
      .getByTitle("logic/identity.ccgo", { exact: true }),
  ).toBeHidden();
});

test("New file creates persistent source files and preserves the tutorial", async ({
  page,
}) => {
  await page.goto("./");
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.getByLabel("Folder", { exact: true }).selectOption("workspace");
  await page.getByLabel("Filename", { exact: true }).fill("my-proof");
  await page.getByRole("button", { name: "Create file", exact: true }).click();
  await expect(page.locator("#filename")).toHaveText("my-proof.ccgo");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 1");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await page.keyboard.insertText("var answer int = 42\n");
  await expect(page.locator("#save-status")).toHaveText(
    "Saved in this browser",
  );
  await openFile(page, "tutorial.ccgo");
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await expect(page.locator(".view-lines")).toContainText("WELCOME TO CCGO");
  await openFile(page, "my-proof.ccgo");
  await expect(page.locator(".view-lines")).toContainText(
    "var answer int = 42",
  );
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.getByLabel("Filename", { exact: true }).fill("my-proof.ccgo");
  await page.getByRole("button", { name: "Create file", exact: true }).click();
  await expect(page.locator("#new-file-error")).toContainText("already exists");
  await page.getByRole("button", { name: "Cancel", exact: true }).click();
  await page.reload();
  await expect(page.locator("#filename")).toHaveText("my-proof.ccgo");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator(".view-lines")).toContainText(
    "var answer int = 42",
  );
  await revealExplorer(page);
  const downloadPromise = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download", exact: true }).click();
  const download = await downloadPromise;
  expect(download.suggestedFilename()).toBe("my-proof.ccgo");
  expect(await readFile(await download.path(), "utf8")).toBe(
    "package main\n\nvar answer int = 42\n",
  );
});

test("New file adds a sibling to an existing package", async ({ page }) => {
  await load(page);
  await openExample(page, "imports");
  await expect(page.locator("#check-status")).toHaveText(
    "1 incomplete dependency",
  );
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.getByLabel("Filename", { exact: true }).fill("logic/extra.ccgo");
  await page.getByRole("button", { name: "Create file", exact: true }).click();
  await expect(page.locator("#filename")).toHaveText("logic/extra.ccgo");
  await expect(page.locator(".view-lines")).toContainText("package logic");
  await expect(page.locator("#check-status")).toHaveText(
    "1 incomplete dependency",
  );
  await expect(page.locator("#problem-list")).not.toContainText("package-name");
  await openFile(page, "main.ccgo");
  await expectOverview(page, "goal");
  await page.reload();
  await expect(
    page.getByRole("treeitem", { name: "extra.ccgo", exact: true }),
  ).toHaveCount(1);
});

test("loads the real editor and Go WASM without external services", async ({
  page,
  baseURL,
}) => {
  const errors = [];
  const requests = [];
  page.on("pageerror", (error) => errors.push(error.message));
  page.on("request", (request) => requests.push(request.url()));
  await load(page);
  await expect(page.locator(".monaco-editor")).toBeVisible();
  await expect(page.locator("#context-list")).toContainText("value");
  await expect(page.locator("#goal-count")).toHaveText("1");
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await expectOverview(page, "goal");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 5, Col 12");
  expect(errors).toEqual([]);
  expect(requests.some((url) => url.endsWith(".wasm"))).toBeTruthy();
  expect(
    requests.every(
      (url) =>
        url.startsWith(baseURL) ||
        url.startsWith("data:") ||
        url.startsWith("blob:"),
    ),
  ).toBeTruthy();
});

test("context completion replaces ? and completes the program", async ({
  page,
}) => {
  await load(page);
  await page.getByRole("button", { name: "Complete from context" }).click();
  const suggestion = page
    .locator(".suggest-widget .monaco-list-row")
    .filter({ hasText: "value" })
    .first();
  await expect(suggestion).toBeVisible();
  await suggestion.dblclick();
  await expect(page.locator("#goal-count")).toHaveText("0");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await expectOverview(page, "goal", false);
});

test("shows actual error underlines and later definitions still check", async ({
  page,
}) => {
  await load(page);
  await openSource(page, 'package playground\n\n// Deliberate type error.\nvar wrong int = "hello"\nvar later int = 42\n');
  await expect(page.locator("#problem-list")).toContainText(
    "expected int, got string",
  );
  await expect(
    page.locator(".monaco-editor .squiggly-error").first(),
  ).toBeVisible();
  await expect(page.locator("#check-status")).toHaveText("1 error");
  await expect(page.locator("#problem-count")).toHaveText("1");
  await clickOverview(page, "error");
  await expect(page.locator("#selection-location")).toHaveText("Ln 4");
  await openSource(page, "package playground\nvar ready int = 42\n");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await expectOverview(page, "error", false);
});

test("verified terms are green and complete lines fill the editor width past holes and errors", async ({
  page,
}, testInfo) => {
  await page.goto("./");
  const source =
    'package demo\nvar good int = 42 // already complete\nvar open int = ?\nvar wrong int = "bad"\nvar blocked int = open\nvar later int = good + 1\n';
  await openSource(page, source);
  await expect(page.locator("#check-status")).toHaveText(
    "1 error · 1 open goal",
  );
  await expect(page.locator(".ccgo-checked-line")).toHaveCount(4);
  const terms = await page
    .locator(".view-lines .ccgo-checked")
    .allTextContents();
  expect(terms.join(" ")).toContain("int");
  expect(terms.join(" ")).not.toMatch(/bad|blocked|\?/);
  const background = page.locator(".ccgo-checked-line").first();
  const fullWidth = await background.boundingBox();
  const editorWidth = await page.locator(".monaco-editor").boundingBox();
  expect(fullWidth.width).toBeGreaterThan(editorWidth.width - 120);
  await expect(background).not.toHaveCSS(
    "background-color",
    "rgba(0, 0, 0, 0)",
  );
  const lightBackground = await background.evaluate(
    (node) => getComputedStyle(node).backgroundColor,
  );
  await expect(
    page.locator(
      ".ccgo-glyph, .ccgo-line-checked, .ccgo-line-goal, .ccgo-line-error",
    ),
  ).toHaveCount(0);
  await page.screenshot({ path: testInfo.outputPath("verified-regions.png") });
  await page.getByRole("button", { name: "Switch to dark theme" }).click();
  await expect(background).not.toHaveCSS("background-color", lightBackground);

  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText(
    source.replace("?", "7").replace('"bad"', "8"),
  );
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator(".ccgo-checked-line")).toHaveCount(7);
  await expectOverview(page, "goal", false);
  await expectOverview(page, "error", false);
});

test("orange question circles open every goal and disappear when the file is complete", async ({ page }) => {
  await page.goto("./");
  const source = 'package demo\nvar closed int = 42\nvar open int = ?\nvar wrong int = "bad"; var second bool = ?\n';
  await openSource(page, source);
  await expect(page.locator("#check-status")).toHaveText("1 error · 2 open goals");
  const circles = page.locator(".ccgo-goal-glyph");
  await expect(circles).toHaveCount(2);
  await expect(circles.first()).toBeVisible();
  const appearance = await circles.first().evaluate(node => {
    const style = getComputedStyle(node, "::after");
    return { content: style.content, color: style.color, background: style.backgroundColor, radius: style.borderRadius };
  });
  expect(appearance).toEqual({ content: '"?"', color: "rgb(0, 0, 0)", background: "rgb(162, 103, 16)", radius: "50%" });
  await expect(circles.first()).toHaveCSS("display", "flex");
  await expect(circles.first()).toHaveCSS("align-items", "center");
  const circle = await circles.first().boundingBox();
  const text = await page.locator(".view-lines").boundingBox();
  const number = await page.locator(".line-numbers").filter({ hasText: /^3$/ }).boundingBox();
  expect(Math.abs(circle.y + circle.height / 2 - number.y - number.height / 2)).toBeLessThan(1);
  expect(circle.x + circle.width).toBeLessThanOrEqual(text.x);
  await circles.first().click();
  await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 16");
  await expect(page.locator("#expected-type")).toHaveText("int");
  await expect(page.locator(".ccgo-run-glyph")).toHaveCount(0);

  // An error on the same line must not hide or redirect its question circle.
  await circles.last().click();
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await expect(page.locator("#expected-type")).toHaveText("bool");
  await expectOverview(page, "error");
  await expectOverview(page, "goal");
  await page.getByRole("button", { name: "Switch to dark theme" }).click();
  await expect.poll(() => circles.first().evaluate(node => getComputedStyle(node, "::after").backgroundColor))
    .toBe("rgb(245, 188, 100)");
  expect(await circles.first().evaluate(node => getComputedStyle(node, "::after").color))
    .toBe("rgb(0, 0, 0)");

  const input = page.getByRole("textbox", { name: "ccgo source editor", exact: true });
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText(source.replace("?", "7").replace('"bad"', "8").replace("?", "true"));
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(circles).toHaveCount(0);
  await expectOverview(page, "goal", false);
  await expectOverview(page, "error", false);
});

test("closed parameters include names and separators while unfinished function syntax stays unshaded", async ({
  page,
}, testInfo) => {
  await page.setViewportSize({ width: 1760, height: 900 });
  await page.goto("./");
  const source = `package demo
type Implies(P, Q Prop) func(P) Q

// Exercise: use the proof of P, then the implication to Q, then to R.
func ComposePractice(P, Q, R Prop, pq Implies(P, Q), qr Implies(Q, R), p P) R {
    return ?
}

// The following definition checks independently.
var later int = 42
`;
  await openSource(page, source);
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await page.getByRole("button", { name: "Switch to dark theme" }).click();
  await expect
    .poll(() => checkedLineNumbers(page))
    .toEqual([1, 2, 3, 4, 8, 9, 10, 11]);
  const shaded = (
    await page.locator(".view-lines .ccgo-checked").allTextContents()
  )
    .join("")
    .replaceAll("\u00a0", " ");
  expect(shaded).toContain(
    "P, Q, R Prop, pq Implies(P, Q), qr Implies(Q, R), p P",
  );
  expect(shaded).not.toMatch(/func ComposePractice|return|[{}]/);
  await expect(
    page
      .locator(".view-line")
      .filter({ hasText: "return ?" })
      .locator(".ccgo-checked"),
  ).toHaveCount(0);
  await page
    .locator(".source-pane")
    .screenshot({ path: testInfo.outputPath("compose-highlighting.png") });
});

test("dependent branches show different types and contexts", async ({
  page,
}) => {
  await load(page);
  await openFixture(page, "dependent");
  await expect(page.locator("#goal-count")).toHaveText("2");
  await expect(page.locator("#expected-type")).toHaveText("int");
  await page.getByRole("button", { name: "Next goal" }).click();
  await expect(page.locator("#expected-type")).toHaveText("string");
  await expect(
    page.locator(".context-binding").filter({ hasText: "value" }),
  ).toContainText("string");
});

test("question-mark arrows stop at the first and last goal and follow the cursor", async ({
  page,
}, testInfo) => {
  await page.goto("./");
  const source =
    'package demo\n// ? in a comment is not a goal.\nvar label = "?"\nvar first int = ?\nvar second int = ?\n';
  await openSource(page, source);
  await expect(page.locator("#goal-count")).toHaveText("2");
  const controls = page.getByRole("group", { name: "Navigate open ? goals" });
  const previous = controls.getByRole("button", {
    name: "Previous goal",
    exact: true,
  });
  const next = controls.getByRole("button", { name: "Next goal", exact: true });
  await expect(previous).toBeDisabled();
  await expect(next).toBeEnabled();
  await expect(controls.locator("svg text")).toHaveText(["?", "?"]);
  expect((await controls.boundingBox()).y).toBeLessThan(
    (await page.locator("#editor").boundingBox()).y,
  );
  for (const [button, line, hasPrevious, hasNext] of [
    [next, 4, false, true],
    [next, 5, true, false],
    [previous, 4, false, true],
  ]) {
    await button.click();
    await expect(page.locator("#selection-status")).toHaveText("Open goal");
    await expect(page.locator("#selection-location")).toHaveText(`Ln ${line}`);
    await expect(previous).toBeEnabled({ enabled: hasPrevious });
    await expect(next).toBeEnabled({ enabled: hasNext });
  }
  await page
    .locator(".source-tools")
    .screenshot({ path: testInfo.outputPath("question-navigation.png") });
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("ControlOrMeta+A");
  await input.press("ArrowRight");
  await expect(previous).toBeEnabled();
  await expect(next).toBeDisabled();
  await previous.click();
  await expect(page.locator("#selection-location")).toHaveText("Ln 5");
  await input.press("ControlOrMeta+A");
  await input.press("ArrowLeft");
  await expect(previous).toBeDisabled();
  await expect(next).toBeEnabled();
  await next.click();
  await input.press("ArrowRight");
  await expect(previous).toBeEnabled();
  await expect(next).toBeEnabled();
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText(source.replaceAll("int = ?", "int = 42"));
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(previous).toBeDisabled();
  await expect(next).toBeDisabled();
  await page
    .locator(".source-tools")
    .screenshot({ path: testInfo.outputPath("no-open-goals.png") });
  await page.setViewportSize({ width: 390, height: 844 });
  await page.locator(".source-tools").scrollIntoViewIfNeeded();
  await expect(controls).toBeInViewport();
  expect(
    await page.evaluate(
      () => document.documentElement.scrollWidth <= window.innerWidth,
    ),
  ).toBeTruthy();
});

test("question-mark arrows open an unfinished import proof and disable when it is complete", async ({
  page,
}) => {
  await page.goto("./");
  await openExample(page, "imports");
  await expect(page.locator("#check-status")).toHaveText(
    "1 incomplete dependency",
  );
  const previous = page.getByRole("button", {
    name: "Previous goal",
    exact: true,
  });
  const next = page.getByRole("button", { name: "Next goal", exact: true });
  await expect(page.locator("#goal-count")).toHaveText("0");
  await next.click();
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await expect(previous).toBeDisabled();
  await expect(next).toBeDisabled();
  await page.goBack();
  await expect(page.locator("#filename")).toHaveText("main.ccgo");
  await expect(previous).toBeDisabled();
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("ControlOrMeta+A");
  await input.press("ArrowRight");
  await expect(next).toBeDisabled();
  await previous.click();
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText(
    "package logic\nfunc Identity(T Type, x T) T { return x }\n",
  );
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(previous).toBeDisabled();
  await expect(next).toBeDisabled();
  await page.goBack();
  await expect(page.locator("#filename")).toHaveText("main.ccgo");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(previous).toBeDisabled();
  await expect(next).toBeDisabled();
});

test("context groups stay expanded per editor while local context follows the cursor", async ({
  page,
}) => {
  await load(page);
  await openFixture(page, "dependent");
  const local = page.locator('[data-context-group="local"]');
  const file = page.locator('[data-context-group="file"]');
  const pkg = page.locator('[data-context-group="package"]');
  const axioms = page.locator('[data-context-group="axioms"]');
  await expect(local.locator("summary")).toHaveCount(0);
  await expect(local).toContainText("value");
  await expect(file).not.toHaveAttribute("open", "");
  await file.locator("summary").click();
  await expect(file).toHaveAttribute("open", "");
  await expect(file).toContainText("Select");
  await axioms.locator("summary").click();
  await expect(axioms).toContainText("No axioms are declared");
  await page.getByRole("button", { name: "Next goal" }).click();
  await expect(page.locator("#expected-type")).toHaveText("string");
  await expect(
    local.locator(".context-binding").filter({ hasText: "value" }),
  ).toContainText("string");
  await expect(file).toHaveAttribute("open", "");
  await expect(axioms).toHaveAttribute("open", "");
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.getByRole("button", { name: "Create file", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(file).not.toHaveAttribute("open", "");
  await expect(axioms).not.toHaveAttribute("open", "");
  await pkg.locator("summary").click();
  await openFile(page, "dependent.ccgo");
  await expect(page.locator("#expected-type")).toHaveText("string");
  await expect(file).toHaveAttribute("open", "");
  await expect(pkg).not.toHaveAttribute("open", "");
  await page.reload();
  await expect(page.locator("#expected-type")).toHaveText("string");
  await expect(file).toHaveAttribute("open", "");
  await expect(axioms).toHaveAttribute("open", "");
});

test("typing inside an identifier retains context until the real checker updates it", async ({
  page,
}) => {
  // Hold real worker edits until the pending view has been inspected.
  await page.addInitScript(() => {
    const send = Worker.prototype.postMessage;
    const pending = [];
    let held = true;
    window.releaseContextCheck = () => {
      held = false;
      for (const [worker, message, options] of pending.splice(0))
        send.call(worker, message, ...options);
    };
    Worker.prototype.postMessage = function (message, ...options) {
      if (held && message?.method === "textDocument/didChange")
        pending.push([this, message, options]);
      else send.call(this, message, ...options);
    };
  });
  await page.goto("./");
  await openSource(
    page,
    "package demo\nvar global = 42\nfunc Identity(T Type, value T) T {\n    return value\n}\n",
  );
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await goToLine(page, "4:14");
  await expect(page.locator("#expected-type")).toHaveText("T");
  const local = page.locator('[data-context-group="local"]');
  const file = page.locator('[data-context-group="file"]');
  await file.locator("summary").click();
  await expect(file).toContainText("global");
  await page.evaluate(() => {
    const root = document.getElementById("context-list");
    const local = root.querySelector('[data-context-group="local"]');
    const row = [...local.querySelectorAll(".context-binding")].find(
      (node) => node.querySelector(".binding-name").textContent === "value",
    );
    window.contextTrace = { local, row, detached: false, placeholder: false };
    new MutationObserver((records) => {
      for (const record of records) {
        for (const node of record.removedNodes) {
          if (
            node === local ||
            node === row ||
            node.contains?.(local) ||
            node.contains?.(row)
          )
            window.contextTrace.detached = true;
        }
      }
      if (root.textContent.includes("Checking the current context"))
        window.contextTrace.placeholder = true;
    }).observe(root, { childList: true, subtree: true });
  });
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("x");
  await input.press("y");
  await input.press("z");
  await page.getByRole("tab", { name: "test.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Checking…");
  await expect(page.locator(".inspector")).toHaveAttribute("aria-busy", "true");
  await expect(page.locator("#expected-type")).toHaveText("T");
  await expect(page.locator("#context-count")).toHaveText("3");
  await expect(local).toContainText("value");
  await expect(file).toHaveAttribute("open", "");
  await expect(page.locator("#context-list")).not.toContainText("Checking");
  await expect(page.locator(".ccgo-checked-line")).toHaveCount(2);
  await page.evaluate(() => window.releaseContextCheck());
  await expect(page.locator("#check-status")).toHaveText("1 error");
  await expect(page.locator(".inspector")).toHaveAttribute(
    "aria-busy",
    "false",
  );
  expect(
    await page.evaluate(() => ({
      detached: window.contextTrace.detached,
      placeholder: window.contextTrace.placeholder,
      sameLocal:
        window.contextTrace.local ===
        document.querySelector('[data-context-group="local"]'),
      sameRow: window.contextTrace.row.isConnected,
    })),
  ).toEqual({
    detached: false,
    placeholder: false,
    sameLocal: true,
    sameRow: true,
  });

  // A genuine context change still replaces the old binding with the new one.
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText(
    "package demo\nvar global = 42\nfunc Identity(T Type, item T) T {\n    return item\n}\n",
  );
  await goToLine(page, "4:14");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(local).toContainText("item");
  await expect(local).not.toContainText("value");
  await expect(file).toHaveAttribute("open", "");
  await expect(page.locator(".ccgo-checked-line")).toHaveCount(6);
});

test("each import has a collapsible context row and a direct source opener", async ({
  page,
}) => {
  await load(page);
  await openExample(page, "imports");
  await expect(page.locator("#check-status")).toHaveText(
    "1 incomplete dependency",
  );
  const imported = page.locator('[data-context-kind="import"]');
  await expect(imported).toHaveCount(1);
  await imported.locator("summary").click();
  await imported
    .getByRole("button", { name: "Open examples/imports/logic/identity.ccgo", exact: true })
    .click();
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await openFile(page, "main.ccgo");
  await expect(imported).toHaveAttribute("open", "");
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("Control+g");
  await page.locator(".quick-input-widget input").fill(":7:26");
  await page.locator(".quick-input-widget input").press("Enter");
  await expect(imported.locator(".context-binding")).toContainText(
    "logic.Identity",
  );
  await input.press("Control+g");
  await page.locator(".quick-input-widget input").fill(":5:20");
  await page.locator(".quick-input-widget input").press("Enter");
  await input.press("F12");
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
});

test("multiple results check and expose a separate goal for each return value", async ({
  page,
}) => {
  await load(page);
  await openFixture(page, "swap");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await openSource(
    page,
    "func Swap(A, B Type, a A, b B) (B, A) { return ?, ? }",
  );
  await expect(page.locator("#goal-count")).toHaveText("2");
  await expect(page.locator("#expected-type")).toHaveText("B");
  await page.getByRole("button", { name: "Next goal" }).click();
  await expect(page.locator("#expected-type")).toHaveText("A");
  await expect(page.locator("#context-list")).toContainText("b");
  await openSource(page, "func Bad() (int, string) { return 1, false }");
  await expect(page.locator("#problem-list")).toContainText(
    "expected string, got bool",
  );
  await expect(
    page.locator(".monaco-editor .squiggly-error").first(),
  ).toBeVisible();
});

test("Unicode and CRLF map diagnostics and goals to the right editor locations", async ({
  page,
}) => {
  await load(page);
  await openSource(
    page,
    '// 😀 λ\r\nfunc Id(α Type, value α) α { return ? }\r\nvar wrong int = "λ"\r\nvar good = 42\r\n',
  );
  await expect(page.locator("#expected-type")).toHaveText("α");
  await expect(page.locator("#goal-list")).toContainText("Line 2");
  await expect(page.locator("#problem-list")).toContainText("Line 3");
  await expect(page.locator("#check-status")).toHaveText(
    "1 error · 1 open goal",
  );
});

test("rapid loads discard stale diagnostics", async ({ page }) => {
  await load(page);
  for (let i = 0; i < 3; i++) {
    await openSource(page, 'var broken int = "wrong"');
    await openSource(page, "var good int = 42");
  }
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await expect(page.locator("#expected-type")).not.toHaveText("…");
});

test("typing, undo and reload preserve an editable draft", async ({ page }) => {
  await load(page);
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText('var draft int = "wrong"');
  await expect(page.locator("#check-status")).toHaveText("1 error");
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText("var draft int = 42");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#save-status")).toHaveText(
    "Saved in this browser",
  );
  await openFixture(page, "dependent");
  await expect(page.locator("#goal-count")).toHaveText("2");
  await page.getByRole("tab", { name: "identity.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await input.press("ControlOrMeta+Z");
  await expect(page.locator("#check-status")).toHaveText("1 error");
  await input.press("ControlOrMeta+Shift+Z");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#save-status")).toHaveText(
    "Saved in this browser",
  );
  await page.reload();
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator(".view-lines")).toContainText("var draft int = 42");
});

test("a failed WASM load can restart without losing source", async ({
  page,
}) => {
  await page.route("**/*.wasm", (route) => route.abort());
  await page.goto("./");
  await expect(page.locator("#error-banner")).toBeVisible();
  await expect(page.locator("#check-status")).toHaveText(
    "Language service unavailable",
  );
  await page.unroute("**/*.wasm");
  await page.getByRole("button", { name: "Restart service" }).click();
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  await expect(page.locator("#goal-count")).toHaveText(String(tutorialGoalCount));
  await expect(page.locator("#error-banner")).toBeHidden();
});

test("theme, source download and mobile layout remain usable", async ({
  page,
}) => {
  await load(page);
  await page.getByRole("button", { name: "Switch to dark theme" }).click();
  await expect(page.locator("body")).toHaveClass(/\bdark\b/);
  await revealExplorer(page);
  const downloadPromise = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download", exact: true }).click();
  expect((await downloadPromise).suggestedFilename()).toBe("identity.ccgo");
  await page.setViewportSize({ width: 390, height: 844 });
  await expect(page.locator(".monaco-editor")).toBeVisible();
  await expect(page.locator("#expected-type")).toBeVisible();
  expect(
    await page.evaluate(
      () => document.documentElement.scrollWidth <= window.innerWidth,
    ),
  ).toBeTruthy();
});

test("unfinished imports show right-hand markers linking to the actual proof", async ({
  page,
}) => {
  await load(page);
  await openExample(page, "imports");
  await expect(page.locator("#filename")).toHaveText("main.ccgo");
  await expect(page.locator("#check-status")).toHaveText(
    "1 incomplete dependency",
  );
  await expect(page.locator("#goal-count")).toHaveText("0");
  await expect(page.locator(".ccgo-checked-line")).toHaveCount(6);
  await expect(page.locator("#goal-list")).toContainText(
    "Dependencies are still incomplete",
  );
  await expect(page.locator(".ccgo-goal-glyph")).toHaveCount(1);
  await expect(page.locator(".ccgo-goal-glyph")).toHaveAttribute("title", /Open \? goal.*logic\/identity.ccgo:4/);
  await expectOverview(page, "goal");
  await clickOverview(page, "goal");
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await expect(page.locator("#expected-type")).toHaveText("T");
  await openFile(page, "main.ccgo");
  await page.locator(".ccgo-goal-glyph").click();
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await openFile(page, "main.ccgo");
  await expect(page.locator("#problem-list")).toContainText("is loaded");
  await expect(page.locator("#problem-list")).toContainText("1 open '?' goal");
  await page
    .getByRole("button", { name: /Open \? goal.*logic\/identity.ccgo:4/ })
    .click();
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await page.getByRole("button", { name: "Complete from context" }).click();
  await page
    .locator(".suggest-widget .monaco-list-row")
    .filter({ hasText: /^x/ })
    .first()
    .dblclick();
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await openFile(page, "main.ccgo");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator(".ccgo-checked-line")).toHaveCount(8);
  await expect(page.locator("#problem-count")).toHaveText("0");
  await expectOverview(page, "goal", false);
  await expect(page.locator(".ccgo-goal-glyph")).toHaveCount(0);
  await page.reload();
  await expect(page.locator("#filename")).toHaveText("main.ccgo");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("Control+g");
  await page.locator(".quick-input-widget input").fill(":7:26");
  await page.locator(".quick-input-widget input").press("Enter");
  await input.press("F12");
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText(
    "package logic\nfunc Identity(T Type, x T) T { return false }",
  );
  await expect(page.locator("#check-status")).toHaveText("1 error");
  await openFile(page, "main.ccgo");
  await expectOverview(page, "error");
  await expect(page.locator("#problem-list")).toContainText("invalid-import");
  await expectOverview(page, "goal", false);
  await expect(page.locator(".ccgo-goal-glyph")).toHaveCount(0);
  await expect(page.locator(".ccgo-checked-line")).toHaveCount(6);
});

test("local folders resolve transitive proofs and invalid folders preserve the draft", async ({
  page,
}) => {
  const folder = await mkdtemp(path.join(tmpdir(), "ccgo-browser-"));
  try {
    await mkdir(path.join(folder, "middle"));
    await mkdir(path.join(folder, "logic"));
    await Promise.all([
      writeFile(path.join(folder, "ccgo.mod"), "module example.com/demo\n"),
      writeFile(
        path.join(folder, "main.ccgo"),
        'package demo\nimport _ "example.com/demo/middle"\nvar independent = 42\n',
      ),
      writeFile(
        path.join(folder, "middle/m.ccgo"),
        'package middle\nimport _ "example.com/demo/logic"\n',
      ),
      writeFile(
        path.join(folder, "logic/p.ccgo"),
        "package logic\nvar unfinished int = ?\n",
      ),
    ]);
    await load(page);
    const draftSource =
      'package demo\nimport _ "example.com/demo/middle"\nvar independent = 42\n';
    await openSource(page, draftSource);
    await expect(page.locator("#problem-list")).toContainText(
      "No project is open",
    );
    await expectOverview(page, "goal", false);
    const chooserPromise = page.waitForEvent("filechooser");
    await page
      .getByRole("button", { name: "Open project folder", exact: true })
      .click();
    await (await chooserPromise).setFiles(folder);
    await expect(page.locator("#filename")).toHaveText("main.ccgo");
    await expect(page.locator("#check-status")).toHaveText(
      "1 incomplete dependency",
    );
    await expectOverview(page, "goal");
    await expect(page.locator("#problem-list")).toContainText("logic/p.ccgo:2");
    await openFile(page, "test.ccgo");
    await expect(page.locator("#check-status")).toHaveText("1 error");
    await expect(page.locator("#goal-count")).toHaveText("0");
    await rm(path.join(folder, "ccgo.mod"));
    await page.locator("#project-input").setInputFiles(folder);
    await expect(page.locator("#save-status")).toContainText(
      "ccgo.mod at its root",
    );
    await expect(page.locator("#goal-count")).toHaveText("0");
    await expect(page.locator("#filename")).toHaveText("test.ccgo");
    await revealExplorer(page);
    const downloadPromise = page.waitForEvent("download");
    await page.getByRole("button", { name: "Download", exact: true }).click();
    const download = await downloadPromise;
    expect(await readFile(await download.path(), "utf8")).toBe(draftSource);
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
});

async function goToLine(page, target) {
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("Control+g");
  await page.locator(".quick-input-widget input").fill(`:${target}`);
  await page.locator(".quick-input-widget input").press("Enter");
}

test("right overview markers navigate a long file on desktop and scrolled mobile pages", async ({
  page,
}) => {
  await page.goto("./");
  await openSource(
    page,
    [
      "package demo",
      ...Array(400).fill("// padding"),
      "var open int = ?\n",
    ].join("\n"),
  );
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  for (const width of [1280, 390]) {
    await page.setViewportSize({ width, height: 844 });
    await goToLine(page, "1:1");
    if (width === 390) await page.evaluate(() => window.scrollTo(0, 80));
    await clickOverview(page, "goal");
    await expect(page.locator("#selection-status")).toHaveText("Open goal");
    await expect(page.locator("#selection-location")).toHaveText("Ln 402");
  }
});

test("Explorer and tabs follow definitions and browser back restores the exact source position", async ({
  page,
}) => {
  await load(page);
  await openExample(page, "imports");
  await expect(page.locator("#check-status")).toHaveText(
    "1 incomplete dependency",
  );
  await expect(
    page.getByRole("tree", { name: "Files", exact: true }),
  ).toBeVisible();
  await expect(
    page.getByRole("tab", { name: "tutorial.ccgo", exact: true }),
  ).toBeVisible();
  const logic = page
    .getByRole("treeitem", { name: "imports", exact: true })
    .locator("..")
    .getByRole("treeitem", { name: "logic", exact: true });
  await expect(logic).toBeVisible();
  await logic.press("ArrowLeft");
  await expect(logic).toHaveAttribute("aria-expanded", "false");
  await goToLine(page, "7:26");
  await page
    .getByRole("textbox", { name: "ccgo source editor", exact: true })
    .press("F12");
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 6");
  await expect(logic).toHaveAttribute("aria-expanded", "true");
  await expect(
    page.getByRole("tab", { name: "main.ccgo", exact: true }),
  ).toHaveCount(1);
  await expect(
    page.getByRole("tab", { name: "logic/identity.ccgo", exact: true }),
  ).toHaveAttribute("aria-selected", "true");
  await page.goBack();
  await expect(page.locator("#filename")).toHaveText("main.ccgo");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 7, Col 26");
  await page.reload();
  await expect(page.locator("#cursor-position")).toHaveText("Ln 7, Col 26");
  await page.goForward();
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 6");
  await page.getByRole("treeitem", { name: "main.ccgo", exact: true }).click();
  await expectOverview(page, "goal");
  await clickOverview(page, "goal");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await page
    .getByRole("button", { name: "Navigate back", exact: true })
    .click();
  await expect(page.locator("#filename")).toHaveText("main.ccgo");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 7, Col 26");
  await page
    .getByRole("button", { name: "Close logic/identity.ccgo", exact: true })
    .click();
  await page.goForward();
  await expect(page.locator("#filename")).toHaveText("logic/identity.ccgo");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 4, Col 12");
  await expect(
    page.getByRole("tab", { name: "main.ccgo", exact: true }),
  ).toHaveCount(1);
});

test("multiple uploaded files keep their own tabs, undo and reload state", async ({
  page,
}) => {
  await page.goto("./");
  await page.locator("#file-input").setInputFiles([
    {
      name: "first.ccgo",
      mimeType: "text/plain",
      buffer: Buffer.from("var first int = 1\n"),
    },
    {
      name: "second.ccgo",
      mimeType: "text/plain",
      buffer: Buffer.from("var second int = 2\n"),
    },
  ]);
  await expect(page.locator("#filename")).toHaveText("first.ccgo");
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("ControlOrMeta+A");
  await page.keyboard.insertText("var first int = 42");
  await page.getByRole("tab", { name: "second.ccgo", exact: true }).click();
  await expect(page.locator(".view-lines")).toContainText("var second int = 2");
  await page.getByRole("tab", { name: "first.ccgo", exact: true }).click();
  await expect(page.locator(".view-lines")).toContainText("var first int = 42");
  await input.press("ControlOrMeta+Z");
  await expect(page.locator(".view-lines")).not.toContainText("42");
  await input.press("ControlOrMeta+Shift+Z");
  await expect(page.locator(".view-lines")).toContainText("var first int = 42");
  await page.reload();
  await expect(
    page.getByRole("tab", { name: "first.ccgo", exact: true }),
  ).toHaveAttribute("aria-selected", "true");
  await expect(
    page.getByRole("tab", { name: "second.ccgo", exact: true }),
  ).toHaveCount(1);
  await expect(page.locator(".view-lines")).toContainText("var first int = 42");
  await page
    .getByRole("button", { name: "Close first.ccgo", exact: true })
    .click();
  await page.getByRole("treeitem", { name: "first.ccgo", exact: true }).click();
  await expect(page.locator(".view-lines")).toContainText("var first int = 42");
  await page.locator("#file-input").setInputFiles({
    name: "second.ccgo",
    mimeType: "text/plain",
    buffer: Buffer.from("var second int = 2\n"),
  });
  await expect(
    page.getByRole("tab", { name: "second.ccgo", exact: true }),
  ).toHaveCount(1);
  await expect(
    page.getByRole("treeitem", { name: "second.ccgo", exact: true }),
  ).toHaveCount(1);
});

test("same-file definitions and editor shortcuts use browser navigation", async ({
  page,
}) => {
  await page.goto("./");
  await openSource(
    page,
    "package demo\nvar original = 42\nfunc F(value int) int { return original + value }\n",
  );
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await goToLine(page, "3:32");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 32");
  await page.goBack();
  await expect(page.locator("#cursor-position")).toHaveText("Ln 1, Col 1");
  await page.goForward();
  await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 32");
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await input.press("F12");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 2, Col 5");
  await input.press("Alt+ArrowLeft");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 32");
  await input.press("Alt+ArrowRight");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 2, Col 5");
  await page.goBack();
  await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 32");
  await page
    .getByRole("treeitem", { name: "tutorial.ccgo", exact: true })
    .click();
  await expect(
    page.getByRole("button", { name: "Navigate forward", exact: true }),
  ).toBeDisabled();
});

test("closing every tab keeps sources available and allows creating another file", async ({
  page,
}) => {
  await page.goto("./");
  const closeButtons = page.locator("#editor-tabs .close-tab");
  while (await closeButtons.count()) await closeButtons.first().click();
  await expect(page.locator("#filename")).toHaveText("No file open");
  await expect(page.locator("#check-status")).toHaveText(
    "Open or create a file",
  );
  await page.getByRole("button", { name: "New file", exact: true }).click();
  await page.getByRole("button", { name: "Create file", exact: true }).click();
  await expect(page.locator("#filename")).toHaveText("untitled.ccgo");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await page
    .getByRole("treeitem", { name: "tutorial.ccgo", exact: true })
    .click();
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
});
