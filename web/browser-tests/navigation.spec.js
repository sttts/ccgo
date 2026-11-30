import { test, expect } from "@playwright/test";
import { tutorialStatus } from "./fixtures.mjs";

async function position(page, filename, line, column) {
  await expect(page.locator("#filename")).toHaveText(filename);
  await expect(page.locator("#cursor-position")).toHaveText(`Ln ${line}, Col ${column}`);
}

test("the first visit opens the tutorial and later visits restore an explicitly selected Riemann proof", async ({ page, context }) => {
  await page.goto("./");
  await position(page, "tutorial.ccgo", 1, 1);
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.getByRole("tab", { name: "riemann.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("1 open goal");

  // A later plain visit preserves the user's explicit file choice.
  const home = await context.newPage();
  await home.goto("./");
  await expect(home.locator("#filename")).toHaveText("riemann.ccgo");
  await expect(home.locator("#check-status")).toHaveText("1 open goal");
  await expect(home.getByRole("tab", { name: "riemann.ccgo", exact: true }))
    .toHaveAttribute("aria-selected", "true");

  await home.goto("./#file=tutorial.ccgo&line=1&column=1");
  await position(home, "tutorial.ccgo", 1, 1);
});

test("a fresh URL opens a proof at its exact line and column and survives reload", async ({ page }) => {
  await page.goto("./#file=riemann.ccgo&line=40&column=12");
  await position(page, "riemann.ccgo", 40, 12);
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await expect(page.locator("#selection-status")).toHaveText("Open goal");
  await expect(page).toHaveURL(/file=riemann\/riemann.ccgo&line=40&column=12/);
  await page.reload();
  await position(page, "riemann.ccgo", 40, 12);
});

test("the Riemann direct link focuses the editor at its target without a click", async ({
  page,
}, testInfo) => {
  await page.goto("./#file=riemann/riemann.ccgo&line=32&column=6");
  const input = page.getByRole("textbox", {
    name: "ccgo source editor",
    exact: true,
  });
  await position(page, "riemann.ccgo", 32, 6);
  await expect(input).toBeFocused();
  await page.keyboard.press("ArrowRight");
  await position(page, "riemann.ccgo", 32, 7);
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await expect(input).toBeFocused();
  await expect(page).toHaveURL(/file=riemann\/riemann.ccgo&line=32&column=7/);
  await page.reload();
  await position(page, "riemann.ccgo", 32, 7);
  await expect(input).toBeFocused();
  await page.keyboard.press("ArrowLeft");
  await position(page, "riemann.ccgo", 32, 6);
  await expect(
    page.locator(".view-line").filter({ hasText: "func RiemannProof(" }),
  ).toBeInViewport();
  await page.keyboard.insertText("X");
  await position(page, "riemann.ccgo", 32, 7);
  await expect(page.locator(".view-lines")).toContainText("XRiemannProof");
  await page.keyboard.press("ControlOrMeta+Z");
  await position(page, "riemann.ccgo", 32, 6);
  await expect(page.locator(".view-lines")).not.toContainText("XRiemannProof");
  await expect(page.locator("#check-status")).toHaveText("1 open goal");
  await expect(input).toBeFocused();
  await page.screenshot({ path: testInfo.outputPath("focused-direct-link.png") });
});

test("nested dependency links load directly without opening the parent proof", async ({ page }) => {
  await page.goto("./#file=riemann/real/real.ccgo&line=53&column=5");
  await position(page, "real/real.ccgo", 53, 5);
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#problem-count")).toHaveText("0");
});

test("cursor movement replaces the address while tab changes preserve browser back and forward", async ({ page }) => {
  await page.goto("./#file=tutorial.ccgo&line=1&column=1");
  await position(page, "tutorial.ccgo", 1, 1);
  const entries = await page.evaluate(() => history.length);
  const input = page.getByRole("textbox", { name: "ccgo source editor", exact: true });
  await input.press("ArrowDown");
  await input.press("ArrowRight");
  await position(page, "tutorial.ccgo", 2, 2);
  await expect(page).toHaveURL(/file=tutorial.ccgo&line=2&column=2/);
  expect(await page.evaluate(() => history.length)).toBe(entries);
  await page.getByRole("tab", { name: "riemann.ccgo", exact: true }).click();
  await expect(page).toHaveURL(/file=riemann\/riemann.ccgo&line=1&column=1/);
  expect(await page.evaluate(() => history.length)).toBe(entries + 1);
  await page.goBack();
  await position(page, "tutorial.ccgo", 2, 2);
  await page.goForward();
  await position(page, "riemann.ccgo", 1, 1);
});

test("pasting a fragment in an open IDE participates in the same navigation history", async ({ page }) => {
  await page.goto("./#file=tutorial.ccgo&line=20&column=1");
  await position(page, "tutorial.ccgo", 20, 1);
  await page.evaluate(() => { window.location.hash = "file=imports/main.ccgo&line=7&column=5"; });
  await position(page, "main.ccgo", 7, 5);
  await expect(page.locator("#check-status")).toHaveText("1 incomplete dependency");
  await page.goBack();
  await position(page, "tutorial.ccgo", 20, 1);
  await page.goForward();
  await position(page, "main.ccgo", 7, 5);
});

test("the URL takes precedence over saved editor state and unavailable files explain how to load them", async ({ page }) => {
  await page.goto("./#file=riemann.ccgo&line=40&column=12");
  await position(page, "riemann.ccgo", 40, 12);
  await page.evaluate(() => { history.replaceState(history.state, "", "#file=tutorial.ccgo&line=1&column=3"); });
  await page.reload();
  await position(page, "tutorial.ccgo", 1, 3);
  await page.evaluate(() => { window.location.hash = "file=missing.ccgo&line=5"; });
  await expect(page.locator("#link-banner")).toBeVisible();
  await expect(page.locator("#link-message")).toContainText('"missing.ccgo" is not in this workspace');
  await expect(page.getByRole("button", { name: "Open project folder", exact: true })).toBeVisible();
  await page.getByRole("button", { name: "Dismiss", exact: true }).click();
  await expect(page.locator("#link-banner")).toBeHidden();
});

for (const kind of ["file", "project"]) {
  test(`personal ${kind} links reopen the stored source in another browser tab`, async ({ page, context }) => {
    await page.goto("./");
    await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
    if (kind === "file") {
      await page.locator("#file-input").setInputFiles({
        name: "Überblick.ccgo", mimeType: "text/plain",
        buffer: Buffer.from("package notes\n\nvar answer int = 42\n"),
      });
    } else {
      await page.addInitScript(() => {
        if (sessionStorage.getItem("personal-project-seeded")) return;
        sessionStorage.setItem("personal-project-seeded", "true");
        const saved = JSON.parse(localStorage.getItem("ccgo.workspace.v2")) ?? { documents: {}, projects: {}, tabs: [] };
        saved.projects.mine = { id: "mine", label: "mine", files: { "ccgo.mod": "module example.com/mine\n", "main.ccgo": "package main\n" } };
        localStorage.setItem("ccgo.workspace.v2", JSON.stringify(saved));
      });
      await page.reload();
      await page.getByRole("button", { name: "New file", exact: true }).click();
      await page.getByLabel("Folder", { exact: true }).selectOption({ label: "mine/" });
      await page.getByLabel("Filename", { exact: true }).fill("Überblick.ccgo");
      await page.getByRole("button", { name: "Create file", exact: true }).click();
      await page.keyboard.insertText("var answer int = 42\n");
    }
    await expect(page.locator("#check-status")).toHaveText("Checked");
    const input = page.getByRole("textbox", { name: "ccgo source editor", exact: true });
    await input.press("Control+g");
    await page.locator(".quick-input-widget input").fill(":3:12");
    await page.locator(".quick-input-widget input").press("Enter");
    await expect(page).toHaveURL(/line=3&column=12/);
    const other = await context.newPage();
    await other.goto(page.url());
    await position(other, "Überblick.ccgo", 3, 12);
    await expect(other.locator("#check-status")).toHaveText("Checked");
  });
}
