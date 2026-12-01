import { test, expect } from "@playwright/test";
import { tutorialStatus } from "./fixtures.mjs";

const editor = (page) => page.getByRole("textbox", { name: "ccgo source editor", exact: true });

async function lastTerm(page, source) {
  await editor(page).press("Control+g");
  const field=page.locator(".quick-input-widget input");
  await field.fill(`:${source.trimEnd().split("\n").length}:5`);
  await field.press("Enter");
  await editor(page).press("Shift+Enter");
}

async function open(page, source) {
  await page.goto("./");
  await expect(page.locator("#check-status")).toHaveText(tutorialStatus);
  await page.locator("#file-input").setInputFiles({
    name: "control.ccgo", mimeType: "text/plain", buffer: Buffer.from(source),
  });
}

const naturals = `type Nat sum { Zero struct{}; Succ Nat }
var zero Nat = Nat{Zero:{}}
var one Nat = Nat{Succ:zero}
`;

test("WASM elaborates pure control flow and runs the resulting loop", async ({ page }) => {
  const source = naturals + `func Add(n rec Nat, m Nat) Nat {
 return switch n {case Nat{Zero:_}:m;case Nat{Succ:k}:Nat{Succ:Add(k,m)}}
}
func Select(b bool, A Type, B Type) Type {return if b {A} else {B}}
func Count(rest Nat) int {
 var count=0
 for {switch rest {case Nat{Zero:_}:return count;case Nat{Succ:k}:rest=k;count++}}
}
func Branch(b bool) int {var x=1;var y=10;if b {x=2;y=20};x,y=y,x;return x+y}
var value Select(true,int,string) = Branch(true) + Count(Add(one,one))
`;
  await open(page, source);
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await lastTerm(page, source);
  await expect(page.getByRole("status", { name: "Evaluation result", exact: true })).toContainText("value = 24 : int");
  await expect(page.locator("#problem-count")).toHaveText("0");
});

test("WASM keeps assignment goals and checks past a nonterminating loop", async ({ page }) => {
  const source=naturals + `func Open(b bool) int {var x=0;if b {x=?};return x}
func Bad(n Nat) int {for {switch n {case Nat{Zero:_}:return 0;case Nat{Succ:k}:n=n}}}
var later int=42
`;
  await open(page,source);
  await expect(page.locator("#goal-count")).toHaveText("1");
  await expect(page.locator("#problem-list")).toContainText("termination");
  await page.locator("#goal-list").getByRole("button").first().click();
  await expect(page.locator("#context-list")).toContainText("x");
  await expect(page.locator("#goal-list")).toContainText("int");
  await lastTerm(page, source);
  await expect(page.getByRole("status", { name: "Evaluation result", exact: true })).toContainText("later = 42 : int");
});

test("Local retains imperative bindings when the cursor is immediately after a hole", async ({ page }, testInfo) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  const source = `func ContinueFromNine(
    LE func(int, int) Type,
    transitive func(a, b, c int) func(LE(a, b)) func(LE(b, c)) LE(a, c),
    twoLeNine LE(2, 9),
) func(LE(9, 12)) LE(2, 12) {
    var chain = transitive(2, 9, 12)
    return ?
}
`;
  await open(page, source);
  await expect(page.locator("#goal-count")).toHaveText("1");
  await expect(page.locator("#problem-count")).toHaveText("0");
  await page.locator("#goal-list").getByRole("button").click();
  const local = page.locator('[data-context-group="local"]');
  const chain = local.locator(".context-binding").filter({ hasText: "chain" });
  await expect(local.locator(".count")).toHaveText("4");
  await expect(chain.locator(".binding-type")).toHaveText("func(LE(2, 9)) func(LE(9, 12)) LE(2, 12)");
  await editor(page).press("Control+g");
  const field = page.locator(".quick-input-widget input");
  await field.fill(":1:1");
  await field.press("Enter");
  await expect(local.locator(".count")).toHaveText("0");
  await editor(page).press("Control+g");
  await field.fill(":7:12");
  await field.press("Enter");
  await expect(field).not.toBeVisible();
  await expect(page.locator("#cursor-position")).toHaveText("Ln 7, Col 12");
  await editor(page).press("ArrowRight");
  await expect(page.locator("#cursor-position")).toHaveText("Ln 7, Col 13");
  await expect(chain).toBeVisible();
  await expect(local.locator(".count")).toHaveText("4");
  await page.locator(".inspector-scroll").evaluate(node => { node.scrollTop = 0; });
  await page.screenshot({ path: testInfo.outputPath("local-context-after-hole.png") });
  await editor(page).press("Control+Space");
  await expect(page.locator(".suggest-widget")).toContainText("chain");
  await chain.click();
  await expect(page.locator("#cursor-position")).toHaveText("Ln 6, Col 9");
});

test("const values evaluate while local var stays assignable", async ({ page }) => {
  const source = `package constants
const increment = func(x int) int { return x + 1 }
func Next(x int) int {
    const saved = increment(x)
    var next = saved
    next++
    return next
}
const answer = Next(40)
`;
  await open(page, source);
  await expect(page.locator("#check-status")).toHaveText("Checked");
  await lastTerm(page, source);
  await expect(page.getByRole("status", { name: "Evaluation result", exact: true }))
    .toContainText("answer = 42 : int");
  await editor(page).press("ControlOrMeta+A");
  await page.keyboard.insertText(source.replace("next++", "saved++"));
  await expect(page.locator("#problem-list")).toContainText("assignment-target");
});
