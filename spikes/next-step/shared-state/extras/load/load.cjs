// load.cjs <port>: requests/s the sequencer answers, as ratios (same process, same machine).
let EPOCH = 0;
const http = require('http');
const { spawn } = require('child_process');
const W = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay';
const port = Number(process.argv[2] || 5390);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
function req(agent, method, path, body) {
  return new Promise((resolve, reject) => {
    const r = http.request({ host: '127.0.0.1', port, method, path, agent, headers: body ? { 'content-length': Buffer.byteLength(body) } : {} }, (res) => {
      const chunks = []; res.on('data', (c) => chunks.push(c)); res.on('end', () => resolve({ status: res.statusCode, body: Buffer.concat(chunks).toString() }));
    });
    r.on('error', reject); if (body) r.write(body); r.end();
  });
}
async function bench(name, conc, ms, make) {
  const agent = new http.Agent({ keepAlive: true, maxSockets: conc });
  let n = 0, bad = 0; const lat = []; const end = Date.now() + ms;
  await Promise.all(Array.from({ length: conc }, async (_, w) => { while (Date.now() < end) { const [m, p, b] = make(w); const t0 = process.hrtime.bigint(); const r = await req(agent, m, p, b); lat.push(Number(process.hrtime.bigint() - t0) / 1e6); if (r.status !== 200) bad++; n++; } }));
  agent.destroy(); lat.sort((a, b) => a - b);
  const out = { name, conc, rps: Math.round(n / (ms / 1000)), p50ms: +lat[Math.floor(lat.length / 2)].toFixed(2), p99ms: +lat[Math.floor(lat.length * 0.99)].toFixed(2), bad };
  console.log(JSON.stringify(out)); return out;
}
(async () => {
  const server = spawn(`${W}/repo/.lake/build/bin/${process.env.BIN || 'leanui-together'}`, ['--port', String(port), '--dist', 'dist'], { cwd: `${W}/repo`, stdio: 'ignore' });
  for (let i = 0; i < 100; i++) { try { await req(undefined, 'GET', '/together/log'); break; } catch (e) { await sleep(50); } }
  const agent = new http.Agent({ keepAlive: true });
  const ids = []; for (let i = 0; i < 16; i++) { const [i, e] = (await req(agent, 'POST', '/together/join')).body.split(' ').map(Number); ids.push(i); EPOCH = e; }
  const rows = [];
  let len = 0; const next = new Map(ids.map((i) => [i, 0]));
  const grow = async (target) => { // fill the log through the real route, 50 ops per request
    while (len < target) { const id = ids[len % ids.length]; const k = next.get(id); const ops = Array.from({ length: 50 }, (_, j) => `t ${j % 4} p${id}_${k + j}`);
      const r = await req(agent, 'POST', '/together/sync', `${id} ${len} ${k} ${EPOCH}\n` + ops.join('\n')); if (r.status !== 200) throw new Error(r.body); next.set(id, k + 50); len += 50; } };
  for (const conc of [1, 16]) rows.push(await bench('static index.html (2.9 kB)', conc, 3000, () => ['GET', '/together/index.html']));
  for (const target of [0, 1000, 10000, 50000]) {
    await grow(target);
    for (const conc of [1, 16]) rows.push(await bench(`idle poll, log ${len}`, conc, 3000, (w) => ['POST', '/together/sync', `${ids[w]} ${len} ${next.get(ids[w])} ${EPOCH}`]));
  }
  // a poll that also submits one op (a duplicate after the first: the server recounts and ignores it)
  rows.push(await bench(`poll + 1 duplicate op, log ${len}`, 1, 3000, (w) => ['POST', '/together/sync', `${ids[w]} ${len} 0 ${EPOCH}\nt 0 x`]));
  // a tab that joins late and asks for the whole log (reply capped at 5,000 entries)
  rows.push(await bench(`catch-up from 0 (5,000 entries per reply), log ${len}`, 1, 3000, (w) => ['POST', '/together/sync', `${ids[w]} 0 ${next.get(ids[w])} ${EPOCH}`]));
  require('fs').writeFileSync(`${W}/out/load.${process.env.BIN || 'leanui-together'}.json`, JSON.stringify(rows, null, 1));
  server.kill('SIGKILL');
})().catch((e) => { console.error(e); process.exit(1); });
