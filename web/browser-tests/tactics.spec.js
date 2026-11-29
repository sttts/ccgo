import { test, expect } from "@playwright/test";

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
