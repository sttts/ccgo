import { test, expect } from "@playwright/test";
import { readFile } from "node:fs/promises";
import { sources, tutorialStatus } from "./fixtures.mjs";

for (const edited of [false, true]) {
  test(`retired examples ${edited ? "preserve completed proofs at the workspace root" : "disappear from saved workspaces"}`, async ({ page }) => {
    const source = edited ? sources.identity.replace("return ?", "return value") : sources.identity;
    await page.addInitScript((source) => {
      if (sessionStorage.getItem("retirement-seeded")) return;
      sessionStorage.setItem("retirement-seeded", "true");
      localStorage.setItem("ccgo.workspace.v2", JSON.stringify({
        documents: { "example:identity": {
          id: "example:identity", filename: "identity.ccgo", example: "identity", source,
        } },
        tabs: ["example:identity"], active: "example:identity", lastLoose: "example:identity",
      }));
    }, source);
    await page.goto("./");
    await expect(page.locator("#filename")).toHaveText(edited ? "identity.ccgo" : "tutorial.ccgo");
    await expect(page.locator("#check-status")).toHaveText(edited ? "Checked" : tutorialStatus);
    const gallery = page.getByRole("treeitem", { name: "examples", exact: true }).locator("..");
    await expect(gallery.getByTitle("identity.ccgo", { exact: true })).toHaveCount(0);
    if (edited) {
      const files = page.getByRole("treeitem", { name: "workspace", exact: true }).locator("..");
      await expect(files.locator(':scope > [role="group"] > .tree-file-row').getByRole("treeitem", { name: "identity.ccgo", exact: true })).toBeVisible();
      const downloadPromise = page.waitForEvent("download");
      await page.getByRole("button", { name: "Download", exact: true }).click();
      const download = await downloadPromise;
      expect(await readFile(await download.path(), "utf8")).toBe(source);
    } else {
      await expect(page.locator("#editor-tabs").getByRole("tab")).toHaveText(["tutorial.ccgo", "riemann.ccgo"]);
    }
    // Reload the migrated snapshot, rather than reinstating the legacy fixture.
    await page.reload();
    await expect(page.locator("#filename")).toHaveText(edited ? "identity.ccgo" : "tutorial.ccgo");
    await expect(page.locator("#check-status")).toHaveText(edited ? "Checked" : tutorialStatus);
  });
}
