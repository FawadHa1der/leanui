// garbage.cjs: a client that joins honestly and then logs strings no honest tab would send.
// The theorem (wire_ok / screen_ok) says every screen stays valid whatever is in the log; here it is tried once.
const { chromium } = require('/opt/node22/lib/node_modules/playwright');
const { spawn } = require('child_process');
const W = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay';
const port = 5393, base = `http://127.0.0.1:${port}/together/`; const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const caps = [1, 2, 2, 3];
const parse = (t) => t.split('; ').map((part) => { const names = part.slice(part.indexOf(':') + 1).trim(); return names ? names.split(', ') : []; });
(async () => {
  const server = spawn(`${W}/repo/.lake/build/bin/leanui-together`, ['--port', String(port), '--dist', 'dist'], { cwd: `${W}/repo`, stdio: 'ignore' });
  for (let i = 0; i < 100; i++) { try { if ((await fetch(base + 'log')).ok) break; } catch (e) {} await sleep(50); }
  const browser = await chromium.launch({ headless: true }); const errors = [];
  const tabs = []; for (const name of ['ann', 'bob']) { const page = await (await browser.newContext()).newPage(); page.on('pageerror', (e) => errors.push(e.message)); await page.goto(base);
    await page.waitForFunction(() => /tab #\d+/.test(document.querySelector('#status').textContent)); await page.fill('#name', name); tabs.push(page); }
  await tabs[0].click('#take-0'); await tabs[1].click('#take-1');
  const [id, epoch] = (await (await fetch(base + 'join', { method: 'POST' })).text()).split(' ').map(Number);
  const junk = ['', 'zzz', 't', 't x ann', 't 99 ann', 't 0 ann', 't 0 bob', 't 0 eve', 't 1 eve', 't 1 zed', 't 1 yan', 't 1 xu', 'l 0 ann', 't 0 mallory', 't 0 ann', 't 2 ann', 't 3 ann',
    't 18446744073709551616 q', 'l 3', 't 3 ' + 'x'.repeat(5000), 't 3 a, b', 't 3 a; 9: b', 't 3 \u0000‮', 'T 0 ann', 't 0  ann', 't -1 ann', 't 1_0 ann', 't 0x1 ann'];
  for (let k = 0; k < junk.length; k++) { const r = await fetch(base + 'sync', { method: 'POST', body: `${id} 0 ${k} ${epoch}\n${junk[k]}` }); if (r.status !== 200) console.log('refused', k, r.status); }
  await sleep(1200);
  const len = (await (await fetch(base + 'log')).text()).split('\n').length - 1;
  const server_state = await (await fetch(base + 'state')).text();
  const out = [];
  for (const page of tabs) { const s = await page.evaluate(() => [document.querySelector('#state').textContent, document.querySelector('#seen').textContent, document.querySelectorAll('tr.over').length]); out.push(s); }
  const counts = caps.map((c, k) => { const row = out[0][0].split('; ')[k]; return row; });
  console.log('log entries', len, '(2 honest +', junk.length, 'from the hostile client)');
  console.log('tab ann:', JSON.stringify(out[0][0].slice(0, 160)), 'seen', out[0][1], 'rows over capacity', out[0][2]);
  console.log('tab bob = tab ann:', out[1][0] === out[0][0], '| = native replay on the server:', server_state === out[0][0], '| page errors:', errors.length);
  // the sheet's own rule, from the DOM table (not from the text line, which a name with ", " or "; " in it can confuse)
  const cells = await tabs[0].evaluate(() => [...document.querySelectorAll('td.cap')].map((td) => td.textContent));
  console.log('seats taken per shift (from the table):', JSON.stringify(cells), 'caps', JSON.stringify(caps));
  await browser.close(); server.kill('SIGKILL');
})().catch((e) => { console.error(e); process.exit(1); });
