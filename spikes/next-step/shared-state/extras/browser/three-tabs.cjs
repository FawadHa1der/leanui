// Two Chromium contexts on the Together page (wasm64 in each), a native Lean sequencer.
// usage: node two-tabs.cjs [port]
const { chromium } = require('/opt/node22/lib/node_modules/playwright');
const { spawn } = require('child_process');
const W = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay';
const port = process.env.MODE === 'workerd' ? 5385 : Number(process.argv[2] || 5381);
const base = `http://127.0.0.1:${port}/together/`;
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const caps = [1, 2, 2, 3];

const EDGE = process.env.MODE === 'workerd';
const WD = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/lean-web/vision/workerd/node_modules/@cloudflare/workerd-linux-64/bin/workerd';
function startServer() {
  if (EDGE) return spawn(WD, ['serve', 'config.capnp'], { cwd: `${W}/edge`, stdio: 'ignore' });   // port 5385, from config.capnp
  const p = spawn(`${W}/repo/.lake/build/bin/${process.env.MODE === 'fast' ? 'leanui-together-fast' : 'leanui-together'}`, ['--port', String(port), '--dist', 'dist'], { cwd: `${W}/repo`, stdio: 'ignore' });
  return p;
}
async function waitUp() { for (let i = 0; i < 100; i++) { try { const r = await fetch(base + 'log'); if (r.ok) return; } catch (e) {} await sleep(50); } throw new Error('server did not start'); }
// "0: a, b; 1: ; ..." -> [[a,b],[],...]
const parse = (t) => t.split('; ').map((part) => { const names = part.slice(part.indexOf(':') + 1).trim(); return names ? names.split(', ') : []; });
function violations(t) { const s = parse(t); const out = []; const seen = new Map();
  s.forEach((names, k) => { if (names.length > caps[k]) out.push(`shift ${k} over capacity: ${names}`); for (const n of names) { if (seen.has(n)) out.push(`${n} holds two seats`); seen.set(n, k); } });
  return out; }

(async () => {
  let server = startServer(); await waitUp();
  const browser = await chromium.launch({ headless: true });
  const results = { checks: [], frames: {}, counters: {} };
  const check = (name, ok, detail) => { results.checks.push({ name, ok, detail }); console.log(ok ? 'ok  ' : 'FAIL', name, detail === undefined ? '' : JSON.stringify(detail)); };
  const requests = { join: 0, sync: 0, failed: 0 };
  const open = async (label) => {
    const ctx = await browser.newContext();
    const page = await ctx.newPage();
    page.on('console', (m) => { if (m.type() === 'error' && !/ERR_INTERNET_DISCONNECTED|ERR_CONNECTION_REFUSED|Failed to load resource/.test(m.text())) console.log(`[${label}] console.error`, m.text()); });
    page.on('pageerror', (e) => console.log(`[${label}] pageerror`, e.message));
    page.on('request', (r) => { if (r.url().endsWith('/sync')) requests.sync++; if (r.url().endsWith('/join')) requests.join++; });
    page.on('requestfailed', () => { requests.failed++; });
    await page.goto(base + (process.env.LONG ? '?mode=long' : ''));
    await page.waitForFunction(() => /tab #\d+/.test(document.querySelector('#status')?.textContent || ''), null, { timeout: 20000 });
    // record every distinct sheet this screen ever shows
    await page.evaluate(() => { window.__frames = [document.querySelector('#state').textContent];
      new MutationObserver(() => { const t = document.querySelector('#state').textContent; if (window.__frames[window.__frames.length - 1] !== t) window.__frames.push(t); })
        .observe(document.querySelector('#app'), { subtree: true, childList: true, characterData: true }); });
    return { ctx, page, label };
  };
  const txt = (t, sel) => t.page.evaluate((s) => document.querySelector(s).textContent, sel);
  const num = async (t, sel) => Number(await txt(t, sel));
  const settled = async (...tabs) => { // everyone has nothing pending and has read the whole log
    for (let i = 0; i < 200; i++) {
      const len = (await (await fetch(base + 'log')).text()).split('\n').length - 1;
      let ok = true; for (const t of tabs) if ((await num(t, '#pending')) !== 0 || (await num(t, '#seen')) !== len) ok = false;
      if (ok) return len; await sleep(50);
    } throw new Error('did not settle');
  };
  const click = async (t, id) => { await t.page.click('#' + id); };
  // the sheet the log replays to, by the natively compiled Lean step: the Lean server computes it itself;
  // the Durable Object does not know the app, so its log is piped through `leanui-together --replay`
  const serverState = async () => EDGE
    ? require('child_process').execFileSync(`${W}/repo/.lake/build/bin/leanui-together`, ['--replay'], { input: await (await fetch(base + 'log')).text() }).toString()
    : (await (await fetch(base + 'state')).text());

  const A = await open('A'), B = await open('B');
  await A.page.fill('#name', 'ann'); await B.page.fill('#name', 'bob');
  check('two tabs got different ids', (await txt(A, '#status')).match(/tab #(\d+)/)[1] !== (await txt(B, '#status')).match(/tab #(\d+)/)[1], [await txt(A, '#status'), await txt(B, '#status')]);

  // 1. both online: both take a Bar seat
  await click(A, 'take-1'); await click(B, 'take-1');
  let len = await settled(A, B);
  let [a, b, s] = [await txt(A, '#state'), await txt(B, '#state'), await serverState()];
  check('online: A = B = native replay on the server', a === b && a === s, { a, b, s, len });

  // edit-to-other-screen latency over the polling transport (localhost)
  const lat = [];
  for (let i = 0; i < 20; i++) {
    const want = i % 2 === 0 ? 'leave-1' : 'take-1';
    const t0 = Date.now(); await click(A, want);
    await B.page.waitForFunction((has) => document.querySelector('#names-1').textContent.includes('ann') === has, i % 2 !== 0, { polling: 5 });
    lat.push(Date.now() - t0);
  }
  lat.sort((x, y) => x - y);
  results.latencyMs = { median: lat[10], min: lat[0], max: lat[19] };
  console.log(`edit on A -> visible on B (${process.env.LONG ? 'long poll' : '300 ms poll'}, localhost):`, JSON.stringify(results.latencyMs));
  await settled(A, B);

  // 2. B really offline (the browser context has no network): 20 edits; A edits too, and takes the Door
  await B.ctx.setOffline(true);
  await click(B, 'leave-1');
  const seq = ['take-2', 'leave-2', 'take-3', 'leave-3'];
  for (let i = 0; i < 18; i++) { await click(B, seq[i % 4]); }
  await click(B, 'take-0');                      // optimistic: bob at the Door (1 seat)
  const bOffline = await txt(B, '#state'); const bPending = await num(B, '#pending');
  check('offline: 20 edits pending on B, shown optimistically', bPending === 20 && parse(bOffline)[0].includes('bob'), { bOffline, bPending });
  await click(A, 'leave-1'); await click(A, 'take-0');   // ann takes the Door for real
  await settled(A);
  check('A sees ann at the Door', parse(await txt(A, '#state'))[0].join() === 'ann', await txt(A, '#state'));
  await sleep(700);                               // let B fail a few requests
  const bErrors = await num(B, '#errors');
  check('B had failing requests while offline', bErrors > 0, bErrors);

  // 3. reconnect
  await B.ctx.setOffline(false);
  len = await settled(A, B);
  [a, b, s] = [await txt(A, '#state'), await txt(B, '#state'), await serverState()];
  check('after reconnect: A = B = native replay on the server', a === b && a === s, { a, b, s, len });
  check('the Door went to ann (her request reached the log first); bob\'s take did nothing', parse(a)[0].join() === 'ann' && !a.includes('bob'), a);
  results.counters.B = { replays: await num(B, '#replays'), syncs: await num(B, '#syncs'), errors: await num(B, '#errors') };
  results.counters.A = { replays: await num(A, '#replays'), syncs: await num(A, '#syncs'), errors: await num(A, '#errors') };

  // 4. random interleaving: three tabs (C is a second device of ann), A and B flap offline at different times
  const C = await open('C'); await C.page.fill('#name', 'ann');
  const seed0 = Number(process.argv[3] || 1);
  let st = seed0 >>> 0; const rnd = (n) => { st = (st + 0x6D2B79F5) >>> 0; let t = st; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return (((t ^ (t >>> 14)) >>> 0) % n); };
  let clicks = 0; const per = { A: 0, B: 0, C: 0 }; const tabs = [A, B, C];
  const N = Number(process.argv[4] || 600);
  for (let i = 0; i < N; i++) {
    const t = tabs[rnd(3)];
    if (i % 53 === 7) await B.ctx.setOffline(true);
    if (i % 53 === 31) await B.ctx.setOffline(false);
    if (i % 71 === 11) await A.ctx.setOffline(true);
    if (i % 71 === 40) await A.ctx.setOffline(false);
    const ids = await t.page.evaluate(() => [...document.querySelectorAll('table.shifts button:not([disabled])')].map((b) => b.id));
    if (ids.length) { const id = ids[rnd(ids.length)];
      // the button may be disabled or replaced by a reply between the query and the click: then no click
      const done = await t.page.evaluate((id) => { const b = document.getElementById(id); if (!b || b.disabled) return false; b.click(); return true; }, id);
      if (done) { clicks++; per[t.label]++; } else console.log('no click at', i, t.label, id, await txt(t, '#status')); }
    else console.log('no enabled button at', i, t.label, await txt(t, '#status'), await txt(t, '#state'), await t.page.evaluate(() => document.querySelector('#name').value));
    if (rnd(4) === 0) await sleep(rnd(120));
  }
  await B.ctx.setOffline(false); await A.ctx.setOffline(false);
  len = await settled(A, B, C);
  let c; [a, b, c, s] = [await txt(A, '#state'), await txt(B, '#state'), await txt(C, '#state'), await serverState()];
  check(`random (seed ${seed0}): ${clicks} clicks ${JSON.stringify(per)}, A and B flapping: A = B = C = native replay`, a === b && a === c && a === s, { a, s, len });
  results.random = { seed: seed0, clicks, per, logLength: len, final: s };

  // every sheet either screen ever showed keeps the proved invariant
  for (const t of [A, B, C]) {
    const frames = await t.page.evaluate(() => window.__frames);
    const bad = frames.flatMap((f) => violations(f).map((v) => `${v} in "${f}"`));
    results.frames[t.label] = frames.length;
    check(`${t.label}: ${frames.length} distinct sheets shown, none over capacity, nobody twice`, bad.length === 0, bad.slice(0, 3));
    check(`${t.label}: no row was ever marked over capacity now`, (await t.page.locator('tr.over').count()) === 0);
  }
  results.requests = { ...requests }; results.logLength = len;
  results.counters.end = {}; for (const t of [A, B, C]) results.counters.end[t.label] = { replays: await num(t, '#replays'), syncs: await num(t, '#syncs'), errors: await num(t, '#errors') };

  // 5. the server is killed and restarted
  server.kill('SIGKILL'); await sleep(300); server = startServer(); await waitUp();
  if (!EDGE) {
    // the Lean server keeps its log in memory: it is gone, and the tab says so
    // the tab notices at its next request: at most one retry-timer period later (300 ms, or 2 s in long-poll mode)
    await A.page.waitForFunction(() => /restarted/.test(document.querySelector('#status').textContent), null, { timeout: 8000 }).catch(() => {});
    const afterRestart = { A: await txt(A, '#status'), Astate: await txt(A, '#state'), server: await serverState() };
    check('server restart is detected by the tab (epoch), not repaired', /restarted/.test(afterRestart.A), afterRestart);
  } else {
    // the Durable Object reloads its log from storage: the tabs carry on
    const before = len;
    for (let i = 0; i < 60; i++) { const t = tabs[rnd(3)];
      const ids = await t.page.evaluate(() => [...document.querySelectorAll('table.shifts button:not([disabled])')].map((b) => b.id));
      if (ids.length) await t.page.evaluate((id) => { const b = document.getElementById(id); if (b && !b.disabled) b.click(); }, ids[rnd(ids.length)]); await sleep(rnd(40)); }
    len = await settled(A, B, C);
    [a, b, c, s] = [await txt(A, '#state'), await txt(B, '#state'), await txt(C, '#state'), await serverState()];
    check(`after kill -9 and restart of workerd: log kept (${before} -> ${len} entries), nobody lost, A = B = C = native replay`,
      len > before && a === b && a === c && a === s && !/restarted/.test(await txt(A, '#status') + await txt(B, '#status') + await txt(C, '#status')), { a, s, statusA: await txt(A, '#status') });
  }

  console.log(JSON.stringify(results, null, 1));
  await browser.close(); server.kill('SIGKILL');
  process.exit(results.checks.every((c) => c.ok) ? 0 : 1);
})().catch((e) => { console.error(e); process.exit(2); });
