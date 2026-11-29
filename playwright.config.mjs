import { defineConfig } from "@playwright/test";

const port = process.env.CCGO_PREVIEW_PORT ?? "4173";
if (!/^\d+$/.test(port)) throw new Error("CCGO_PREVIEW_PORT must be numeric");
const baseURL = `http://127.0.0.1:${port}/ccgo/`;

export default defineConfig({
  testDir: "./web/browser-tests",
  timeout: 30000,
  expect: { timeout: 15000 },
  fullyParallel: true,
  forbidOnly: !!process.env.CI,
  retries: 0,
  reporter: "list",
  use: {
    baseURL,
    trace: "retain-on-failure",
    screenshot: "only-on-failure",
    viewport: { width: 1280, height: 720 },
    launchOptions:
      process.platform === "darwin"
        ? {
            executablePath:
              "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
          }
        : {},
  },
  webServer: {
    command: `go run ./cmd/ccgo-preview -dir dist -base /ccgo/ -addr 127.0.0.1:${port}`,
    url: baseURL,
    reuseExistingServer: !process.env.CI,
    timeout: 60000,
  },
});
