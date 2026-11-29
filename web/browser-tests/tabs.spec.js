import { test, expect } from "@playwright/test";

async function scrollTabsToEnd(page, direction) {
  const tabs = page.locator("#editor-tabs");
  const strip = page.locator(".editor-tab-strip");
  await tabs.hover();
  for (
    let step = 0;
    step < 20 &&
    (await strip.getAttribute(`data-scroll-${direction}`)) !== null;
    step++
  ) {
    await page.mouse.wheel(direction === "right" ? 500 : -500, 0);
    await page.waitForTimeout(100);
  }
  await expect(strip).not.toHaveAttribute(`data-scroll-${direction}`, "");
}

test("visible tab scrolling keeps the active file and edge hints follow the scroll position", async ({
  page,
}, testInfo) => {
  await page.goto("./");
  const strip = page.locator(".editor-tab-strip");
  const scrollbar = page.getByRole("slider", { name: "Scroll open tabs" });
  await expect(scrollbar).toBeHidden();
  await expect(strip).not.toHaveAttribute("data-scroll-left", "");
  await expect(strip).not.toHaveAttribute("data-scroll-right", "");
  const names = Array.from(
    { length: 12 },
    (_, i) => `proof-${String(i + 1).padStart(2, "0")}.ccgo`,
  );
  await page.locator("#file-input").setInputFiles(
    names.map((name, i) => ({
      name,
      mimeType: "text/plain",
      buffer: Buffer.from(`package demo\nvar value = ${i + 1}\n`),
    })),
  );
  await expect(page.locator("#filename")).toHaveText(names[0]);
  await expect(scrollbar).toBeVisible();
  await expect(strip).not.toHaveAttribute("data-scroll-left", "");
  await expect(strip).toHaveAttribute("data-scroll-right", "");
  const url = page.url();
  await scrollTabsToEnd(page, "right");
  await expect(strip).toHaveAttribute("data-scroll-left", "");
  await expect(
    page.getByRole("tab", { name: names.at(-1), exact: true }),
  ).toBeInViewport({ ratio: 1 });
  await expect(page.locator("#filename")).toHaveText(names[0]);
  await expect(
    page.getByRole("tab", { name: names[0], exact: true }),
  ).toHaveAttribute("aria-selected", "true");
  expect(page.url()).toBe(url);
  await strip.screenshot({ path: testInfo.outputPath("overflow-tabs.png") });
  await scrollbar.focus();
  await scrollbar.press("Home");
  await expect(strip).not.toHaveAttribute("data-scroll-left", "");
  await scrollbar.press("End");
  await expect(strip).not.toHaveAttribute("data-scroll-right", "");
  await scrollTabsToEnd(page, "left");
  await expect(
    page.getByRole("tab", { name: "tutorial.ccgo", exact: true }),
  ).toBeInViewport({ ratio: 1 });
  await expect(page.locator("#filename")).toHaveText(names[0]);
  await page.getByRole("treeitem", { name: names.at(-1), exact: true }).click();
  await expect(
    page.getByRole("button", { name: `Close ${names.at(-1)}`, exact: true }),
  ).toBeInViewport({ ratio: 1 });
  for (const name of names)
    await page
      .getByRole("button", { name: `Close ${name}`, exact: true })
      .click();
  await expect(strip).not.toHaveAttribute("data-scroll-left", "");
  await expect(strip).not.toHaveAttribute("data-scroll-right", "");
  await expect(scrollbar).toBeHidden();
});

test("tab overflow follows window resizing and the explorer width", async ({
  page,
}) => {
  await page.goto("./");
  await page.locator("#file-input").setInputFiles({
    name: "additional-proof-with-a-long-name.ccgo",
    mimeType: "text/plain",
    buffer: Buffer.from("package demo\nvar value = 42\n"),
  });
  const strip = page.locator(".editor-tab-strip");
  await expect(page.locator("#filename")).toHaveText(
    "additional-proof-with-a-long-name.ccgo",
  );
  await expect(strip).not.toHaveAttribute("data-scroll-left", "");
  await expect(strip).not.toHaveAttribute("data-scroll-right", "");
  await page.setViewportSize({ width: 900, height: 900 });
  await expect(strip).toHaveAttribute("data-scroll-left", "");
  await expect(
    page.getByRole("button", {
      name: "Close additional-proof-with-a-long-name.ccgo",
      exact: true,
    }),
  ).toBeInViewport({ ratio: 1 });
  await page.getByRole("button", { name: "Files", exact: true }).click();
  await expect(strip).not.toHaveAttribute("data-scroll-left", "");
  await expect(strip).not.toHaveAttribute("data-scroll-right", "");
  await page.getByRole("button", { name: "Files", exact: true }).click();
  await expect(strip).toHaveAttribute("data-scroll-left", "");
  await page.setViewportSize({ width: 1760, height: 900 });
  await expect(strip).not.toHaveAttribute("data-scroll-left", "");
  await expect(strip).not.toHaveAttribute("data-scroll-right", "");
});
