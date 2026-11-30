// forge.cjs: what "nobody sends messages under another tab's id" means. There is no per-tab secret in the spike,
// so one forged request under tab A's id makes A's pending edit vanish: not in the log, not pending, no error.
const { chromium } = require('/opt/node22/lib/node_modules/playwright');
const { spawn } = require('child_process');
const W = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay';
const port = 5388, base = `http://127.0.0.1:${port}/together/`; const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
(async () => {
  const server = spawn(`${W}/repo/.lake/build/bin/leanui-together`, ['--port', String(port), '--dist', 'dist'], { cwd: `${W}/repo`, stdio: 'ignore' });
  for (let i = 0; i < 100; i++) { try { if ((await fetch(base + 'log')).ok) break; } catch (e) {} await sleep(50); }
  const browser = await chromium.launch({ headless: true }); console.log('chromium', browser.version());
  const ctx = await browser.newContext({ viewport: { width: 900, height: 900 } }); const page = await ctx.newPage(); await page.goto(base);
  await page.waitForFunction(() => /tab #\d+/.test(document.querySelector('#status').textContent));
  await page.fill('#name', 'ann');
  const status = () => page.evaluate(() => document.querySelector('#status').textContent + ' | ' + document.querySelector('#state').textContent);
  const epoch = (await (await fetch(base + 'log')).text()).split('\n')[0].split(' ')[0];
  await ctx.setOffline(true);
  await page.click('#take-0');                               // ann takes the Door: pending, seq 0 under id 1
  console.log('victim, offline, after her click :', await status());
  const forged = await fetch(base + 'sync', { method: 'POST', body: `1 0 0 ${epoch}\nt 3 mallory` });   // anyone can say "I am tab 1"
  console.log('forged request under id 1        :', forged.status, JSON.stringify(await forged.text()));
  await ctx.setOffline(false);
  await page.waitForFunction(() => document.querySelector('#pending').textContent === '0' && document.querySelector('#seen').textContent !== '0', null, { timeout: 8000 });
  console.log('victim, back online              :', await status());
  const log = await (await fetch(base + 'log')).text();
  console.log('server log                       :', JSON.stringify(log));
  console.log('her click is in the log          :', log.includes('t 0 ann'), '| still pending:', await page.evaluate(() => document.querySelector('#pending').textContent));
  await page.screenshot({ path: `${W}/out/shot-after-forgery.png`, fullPage: true });
  await browser.close(); server.kill('SIGKILL');
})().catch((e) => { console.error(e); process.exit(1); });
