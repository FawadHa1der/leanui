import { createRequire } from "node:module"; import os from "node:os"; import fs from "node:fs";
const require = createRequire(import.meta.url);
const { chromium } = require("/opt/node22/lib/node_modules/playwright");
const browser = await chromium.launch(); const page = await browser.newPage();
page.on("pageerror", (e) => console.error("pageerror", String(e))); page.on("console", (m) => { if (m.type() === "error") console.error(m.text()); });
await page.goto(process.argv[2] + "par.html");
const out = { loadavg: os.loadavg().map((x) => +x.toFixed(2)), cores: os.cpus().length, frame: "1280x720", rows: [] };
for (const op of ["blur-8", "sharpen", "adjust-color"]) for (const K of [1, 2, 3, 4]) {
  const r = await page.evaluate(([op, K]) => window.runPar(1280, 720, op, K, 7), [op, K]);
  out.rows.push({ op, ...r }); console.error(op, JSON.stringify(r));
}
await browser.close(); out.loadavgEnd = os.loadavg().map((x) => +x.toFixed(2));
for (const op of ["blur-8", "sharpen", "adjust-color"]) { const b = out.rows.find((r) => r.op === op && r.K === 1).wallMs; for (const r of out.rows.filter((r) => r.op === op)) r.speedup = +(b / r.wallMs).toFixed(2); }
console.log(JSON.stringify(out, null, 1)); fs.writeFileSync(process.argv[3], JSON.stringify(out, null, 1));
