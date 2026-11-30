// big-offline.cjs: a tab that is offline for a long time. Its pending queue goes out whole with every request;
// the Lean server refuses bodies over 64 KiB. Does the tab ever get back in step?
const { chromium } = require('/opt/node22/lib/node_modules/playwright');
const { spawn } = require('child_process');
const W = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay';
const port = 5389, base = `http://127.0.0.1:${port}/together/`; const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const N = Number(process.argv[2] || 1100);
(async () => {
  const server = spawn(`${W}/repo/.lake/build/bin/leanui-together`, ['--port', String(port), '--dist', 'dist'], { cwd: `${W}/repo`, stdio: 'ignore' });
  for (let i = 0; i < 100; i++) { try { if ((await fetch(base + 'log')).ok) break; } catch (e) {} await sleep(50); }
  const browser = await chromium.launch({ headless: true });
  const ctx = await browser.newContext(); const page = await ctx.newPage(); await page.goto(base);
  const statuses = []; page.on('response', (r) => { if (r.url().endsWith('/sync')) statuses.push(r.status()); });
  await page.waitForFunction(() => /tab #\d+/.test(document.querySelector('#status').textContent));
  await page.fill('#name', 'a-person-with-a-rather-long-name-of-sixty-characters-in-all!');
  await ctx.setOffline(true);
  const t0 = Date.now();
  await page.evaluate((n) => { for (let i = 0; i < n; i++) { (document.getElementById('take-3') || document.getElementById('leave-3')).click(); } }, N);
  const clickMs = Date.now() - t0;
  const pend = () => page.evaluate(() => Number(document.querySelector('#pending').textContent));
  console.log(`offline: ${N} clicks in ${clickMs} ms (${(clickMs / N).toFixed(2)} ms each, the view replays the pending queue each time); pending`, await pend());
  await ctx.setOffline(false);
  const t1 = Date.now(); let p = await pend();
  for (let i = 0; i < 40 && p > 0; i++) { await sleep(250); p = await pend(); }
  const count = {}; for (const s of statuses) count[s] = (count[s] || 0) + 1;
  console.log(`back online for ${Date.now() - t1} ms: pending ${p}; sync responses by status ${JSON.stringify(count)}; server log entries ${(await (await fetch(base + 'log')).text()).split('\n').length - 1}`);
  console.log('status line:', await page.evaluate(() => document.querySelector('#status').textContent));
  await browser.close(); server.kill('SIGKILL');
})().catch((e) => { console.error(e); process.exit(1); });
