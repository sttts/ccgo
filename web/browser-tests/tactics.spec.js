import { test, expect } from "@playwright/test";
import { tutorialStatus } from "./fixtures.mjs";

test("the standalone Lean Go tutorial opens from Examples and retains its own tab", async ({ page }) => {
  await page.goto("./");
  await expect(page.locator("#filename")).toHaveText("tutorial.ccgo");
  const file = page.getByRole("treeitem", { name: "lean-tutorial.ccgo", exact: true });
  await expect(file).toHaveCount(1);
  await file.click();
  await expect(page.locator("#filename")).toHaveText("lean-tutorial.ccgo");
  await expect(page.locator("#check-status")).toHaveText("5 open goals");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await expect(page.locator(".view-lines")).toContainText("LEAN GO: INTERACTIVE PROOFS");
  await page.getByRole("button", { name: "Next goal", exact: true }).click();
  await expect(page.locator("#expected-type")).toHaveText("P");
  await page.getByRole("button", { name: "Complete from context" }).click();
  await page.locator(".suggest-widget .monaco-list-row").filter({ hasText: /^p/ }).first().dblclick();
  await expect(page.locator("#check-status")).toHaveText("4 open goals");
  await page.getByRole("tab", { name: "tutorial.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.getByRole("tab", { name: "lean-tutorial.ccgo", exact: true }).click();
  await expect(page.locator("#check-status")).toHaveText("4 open goals");
  await page.reload();
  await expect(page.locator("#filename")).toHaveText("lean-tutorial.ccgo");
  await expect(page.locator("#check-status")).toHaveText("4 open goals");
});

test("advanced tactic extensions open as a separate, fully checked example", async ({ page }) => {
  await page.goto("./");
  const file = page.getByRole("treeitem", { name: "tactic-extensions.ccgo", exact: true });
  await expect(file).toHaveCount(1);
  await file.click();
  await expect(page.locator("#filename")).toHaveText("tactic-extensions.ccgo");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#goal-count")).toHaveText("0");
  await expect(page.locator(".view-lines")).toContainText("EXTENDING LEAN GO TACTICS");
});

test("Lean Go shows command checkpoints and runs the linked Go tactic", async ({ page }) => {
  const source = `package proof
import "ccgo/goccgo"
extern tactic Native() = goccgo.Bind("github.com/sttts/ccgo/goccgo", "Identity")
theorem Host(P Prop) func(P) P by { Native() }
theorem Id(P Prop) func(P) P by {
    intro(p)

    exact(p)

}
`;
  await page.addInitScript((source) => {
    if (sessionStorage.getItem("lean-go-seeded")) return;
    sessionStorage.setItem("lean-go-seeded", "true");
    localStorage.setItem("ccgo.workspace.v2", JSON.stringify({
      documents: { "user:lean-go": { id: "user:lean-go", filename: "lean-go.ccgo", source } },
      tabs: ["user:lean-go"], active: "user:lean-go", lastLoose: "user:lean-go",
    }));
  }, source);
  await page.goto("./#file=lean-go.ccgo&line=6&column=7");
  await expect(page.locator("#filename")).toHaveText("lean-go.ccgo");
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await expect(page.locator("#proof-state-phase")).toHaveText("Before this step");
  await expect(page.locator("#proof-state-list")).toContainText("⊢ func(P) P");
  await page.evaluate(() => { location.hash = "file=lean-go.ccgo&line=7&column=1"; });
  await expect(page.locator("#proof-state-phase")).toHaveText("After this step");
  await expect(page.locator("#proof-state-list")).toContainText("p : P");
  await page.evaluate(() => { location.hash = "file=lean-go.ccgo&line=9&column=1"; });
  await expect(page.locator("#proof-state-list")).toContainText("No remaining goals");
  await page.reload();
  await expect(page.locator("#check-status")).toHaveText("Checked");
});
