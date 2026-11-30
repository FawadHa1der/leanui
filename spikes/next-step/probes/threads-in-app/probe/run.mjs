// Probe: the photo editor on the page's main thread (as shipped) against the same app.wasm in a Worker.
import { createRequire } from "node:module"; import os from "node:os"; import fs from "node:fs";
const require = createRequire(import.meta.url);
const { chromium } = require("/opt/node22/lib/node_modules/playwright");
const base = process.argv[2], modes = (process.argv[3] || "main,worker,conflate").split(","), MP = process.argv[4] || "4", N = +(process.argv[5] || 30);
const sizes = { "1": [1152, 864], "4": [2304, 1728], "12": [4000, 3000] };
const urls = { main: "index.html", worker: "worker.html", conflate: "worker.html?conflate" };
const init = () => {
  window.__gaps = { on: false, last: 0, max: 0, n: 0, over50: 0 };
  window.__long = { total: 0, n: 0, max: 0 };
  (function loop(t) { const g = window.__gaps; if (g.on) { if (g.last) { const d = t - g.last; if (d > g.max) g.max = d; if (d > 50) g.over50++; g.n++; } g.last = t; } else g.last = 0; requestAnimationFrame(loop); })(0);
  new PerformanceObserver((l) => { for (const e of l.getEntries()) if (window.__gaps.on) { const L = window.__long; L.total += e.duration; L.n++; L.max = Math.max(L.max, e.duration); } }).observe({ type: "longtask" });
  window.__mon = (on) => { Object.assign(window.__gaps, { on, last: 0, max: 0, n: 0, over50: 0 }); Object.assign(window.__long, { total: 0, n: 0, max: 0 }); };
  window.__read = () => { const r = (x) => Math.round(x * 10) / 10, g = window.__gaps, L = window.__long; return { frames: g.n, maxGapMs: r(g.max), gapsOver50ms: g.over50, longTasks: L.n, longTaskMs: r(L.total), longestTaskMs: r(L.max) }; };
  window.__idle = async () => { const tr = window.__leanui.transport; if (tr && tr.idle) await tr.idle(); await new Promise((ok) => requestAnimationFrame(() => setTimeout(ok, 0))); };
};
async function openJpeg(page, w, h) {
  return page.evaluate(async ([w, h]) => {
    const c = new OffscreenCanvas(w, h), x = c.getContext("2d");
    const g = x.createLinearGradient(0, 0, w, h); g.addColorStop(0, "#2a6"); g.addColorStop(0.5, "#fc6"); g.addColorStop(1, "#36c");
    x.fillStyle = g; x.fillRect(0, 0, w, h);
    for (let i = 0; i < 400; i++) { x.fillStyle = `hsla(${(i * 37) % 360},70%,50%,.35)`; x.beginPath(); x.arc((i * 7919) % w, (i * 104729) % h, 20 + (i % 9) * 15, 0, 6.3); x.fill(); }
    const blob = await c.convertToBlob({ type: "image/jpeg", quality: 0.9 });
    const file = new File([blob], `photo-${w}x${h}.jpg`, { type: "image/jpeg" });
    const dt = new DataTransfer(); dt.items.add(file);
    const input = document.querySelector("#open"); input.files = dt.files;
    const t0 = performance.now();
    input.dispatchEvent(new Event("change", { bubbles: true }));
    for (;;) {
      await new Promise((ok) => requestAnimationFrame(ok));
      const s = document.querySelector("#status");
      if (s && s.textContent.startsWith(`photo-${w}x${h}:`)) break;
      if (performance.now() - t0 > 60000) throw new Error("open timed out");
    }
    return Math.round(performance.now() - t0);
  }, [w, h]);
}
const out = { loadavg: os.loadavg().map((x) => +x.toFixed(2)), mp: MP, inputs: N, modes: {} };
const browser = await chromium.launch();
for (const mode of modes) {
  const page = await browser.newPage({ viewport: { width: 1600, height: 1000 } });
  const errors = []; page.on("pageerror", (e) => errors.push(String(e))); page.on("console", (m) => { if (m.type() === "error") errors.push(m.text()); });
  await page.addInitScript(init);
  await page.goto(base + urls[mode]);
  await page.waitForFunction(() => window.__ready, null, { timeout: 60000 });
  const R = { bootMs: Math.round(await page.evaluate(() => window.__leanui.bootMs)) };
  R.openMs = await openJpeg(page, ...sizes[MP]);
  await page.evaluate(() => window.__idle());
  // warm-up: one blur preview
  await page.evaluate(async () => { const e = document.querySelector("#blur-radius"); e.value = "7"; e.dispatchEvent(new Event("input", { bubbles: true })); await window.__idle(); });
  // A. a slider drag: one input per animation frame, radius 6/7 alternating
  R.drag = await page.evaluate(async (n) => {
    const rt = window.__leanui, tr = rt.transport, e = document.querySelector("#blur-radius"), now = () => performance.now();
    let previews = 0, clobbers = 0, want = e.value;
    const put = rt.putImage.bind(rt); rt.putImage = (...a) => { previews++; return put(...a); };
    const ap = rt.apply.bind(rt); rt.apply = (...a) => { const r = ap(...a); if (e.value !== want) { clobbers++; } return r; };
    if (tr && tr.stats) Object.assign(tr.stats, { replies: 0, leanMs: 0, applyMs: 0, sent: 0, dropped: 0, rt: [], maxQueue: 0 });
    window.__mon(true);
    const t0 = now(); let blocked = 0;
    for (let i = 0; i < n; i++) {
      await new Promise((ok) => requestAnimationFrame(ok));
      want = String(6 + (i & 1)); e.value = want;
      const a = now(); e.dispatchEvent(new Event("input", { bubbles: true })); blocked += now() - a;
    }
    const tLast = now();
    await window.__idle();
    const tEnd = now(), m = window.__read(); window.__mon(false);
    rt.putImage = put; rt.apply = ap;
    const r = (x) => Math.round(x * 10) / 10, s = tr && tr.stats;
    return { wallMs: r(tEnd - t0), inputDispatchBlockedMs: r(blocked), lastInputToSettledMs: r(tEnd - tLast), previewsDrawn: previews, sliderClobbers: clobbers, finalValue: e.value, ...m,
      lane: s ? { sent: s.sent, conflatedAway: s.dropped, replies: s.replies, leanMs: r(s.leanMs), applyMsOnMain: r(s.applyMs), maxQueue: s.maxQueue } : null };
  }, N);
  // B. a cheap event: toggle between two tools, dispatch to DOM applied
  R.cheapClick = await page.evaluate(async () => {
    const bs = [...document.querySelectorAll('[id^="tool-"]')].slice(0, 2), ts = [];
    for (let i = 0; i < 21; i++) { const t = performance.now(); bs[i & 1].click(); const tr = window.__leanui.transport; if (tr && tr.idle) await tr.idle(); ts.push(performance.now() - t); await new Promise((ok) => setTimeout(ok, 20)); }
    ts.shift(); ts.sort((a, b) => a - b);
    return { medianMs: Math.round(ts[10] * 100) / 100, maxMs: Math.round(ts[19] * 100) / 100 };
  });
  // C. the full-resolution job (sliced per animation frame by the app)
  R.applyBlur = await page.evaluate(async () => {
    window.__mon(true); const t0 = performance.now();
    document.querySelector("#blur-apply").click();
    await window.__idle();
    for (;;) { await new Promise((ok) => requestAnimationFrame(ok)); if (!document.querySelector("#busy")) break; if (performance.now() - t0 > 120000) throw new Error("job timed out"); }
    const ms = Math.round(performance.now() - t0), m = window.__read(); window.__mon(false);
    return { ms, ...m };
  });
  R.status = await page.evaluate(() => document.querySelector("#status").textContent);
  R.errors = errors;
  out.modes[mode] = R;
  await page.close();
}
await browser.close();
out.loadavgEnd = os.loadavg().map((x) => +x.toFixed(2));
console.log(JSON.stringify(out, null, 1));
if (process.argv[6]) fs.writeFileSync(process.argv[6], JSON.stringify(out, null, 1));
