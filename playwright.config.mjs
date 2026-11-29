import { defineConfig } from "@playwright/test";

export default defineConfig({
  testDir: "./web/browser-tests",
  timeout: 30000,
  expect: { timeout: 15000 },
  fullyParallel: true,
  forbidOnly: !!process.env.CI,
  retries: 0,
  reporter: "list",
  use: {
    baseURL: "http://127.0.0.1:4173/ccgo/",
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
    command: "npm run preview",
    url: "http://127.0.0.1:4173/ccgo/",
    reuseExistingServer: !process.env.CI,
    timeout: 60000,
  },
});
