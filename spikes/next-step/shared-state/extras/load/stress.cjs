// stress.cjs [clients] [ops per client]: many clients submit overlapping, repeated, out-of-order windows of
// their ops concurrently; afterwards the log must hold every client's ops exactly once, in order.
// A test of the single writer (one atomic IO.Ref.modifyGet per request) under real parallel requests.
let EPOCH = 0;
const http = require('http'); const fs = require('fs'); const { spawn } = require('child_process');
const W = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay';
const port = 5392, C = Number(process.argv[2] || 32), N = Number(process.argv[3] || 400);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
function req(agent, method, path, body) { return new Promise((resolve, reject) => { const r = http.request({ host: '127.0.0.1', port, method, path, agent, headers: body ? { 'content-length': Buffer.byteLength(body) } : {} }, (res) => { const c = []; res.on('data', (x) => c.push(x)); res.on('end', () => resolve({ status: res.statusCode, body: Buffer.concat(c).toString() })); }); r.on('error', reject); if (body) r.write(body); r.end(); }); }
let st = 99; const rnd = (n) => { st = (st + 0x6D2B79F5) >>> 0; let t = st; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return (((t ^ (t >>> 14)) >>> 0) % n); };
(async () => {
  const server = spawn(`${W}/repo/.lake/build/bin/${process.env.BIN || 'leanui-together'}`, ['--port', String(port), '--dist', 'dist'], { cwd: `${W}/repo`, stdio: 'ignore' });
  for (let i = 0; i < 100; i++) { try { await req(undefined, 'GET', '/together/log'); break; } catch (e) { await sleep(50); } }
  const agent = new http.Agent({ keepAlive: true, maxSockets: 128 });
  const ids = []; for (let i = 0; i < C; i++) { const [i, e] = (await req(agent, 'POST', '/together/join')).body.split(' ').map(Number); ids.push(i); EPOCH = e; }
  const msg = (id, n) => `t ${n % 4} c${id}_${n}`;
  let requests = 0, bad = 0; const t0 = Date.now();
  const window = async (id, first, w) => { const ops = []; for (let n = first; n < Math.min(N, first + w); n++) ops.push(msg(id, n)); requests++;
    const r = await req(agent, 'POST', '/together/sync', `${id} 999999999 ${first} ${EPOCH}\n` + ops.join('\n')); if (r.status !== 200) bad++; };
  await Promise.all(ids.flatMap((id) => [
    // two unruly senders: random windows anywhere (stale, future, overlapping), racing each other and the third
    ...[0, 1].map(async () => { for (let k = 0; k < N / 4; k++) await window(id, rnd(N), 1 + rnd(12)); }),
    // one orderly sender: windows of 7 from the start, each sent twice
    (async () => { for (let f = 0; f < N; f += 7) { await window(id, f, 7); await window(id, f, 7); } })(),
  ]));
  // whatever raced: one more orderly pass makes everything land
  await Promise.all(ids.map(async (id) => { for (let f = 0; f < N; f += 50) await window(id, f, 50); }));
  const ms = Date.now() - t0;
  // read the whole log in pages and check it
  const log = []; for (;;) { const r = await req(agent, 'POST', '/together/sync', `${ids[0]} ${log.length} ${N} ${EPOCH}`); const lines = r.body.split('\n').slice(1); if (!lines.length) break; log.push(...lines); }
  const per = new Map(ids.map((id) => [id, 0])); let wrong = 0;
  for (const line of log) { const [c, s, ...rest] = line.split(' '); const id = Number(c), n = per.get(id);
    if (n === undefined || Number(s) !== n || rest.join(' ') !== msg(id, n)) wrong++; else per.set(id, n + 1); }
  const complete = [...per.values()].every((n) => n === N);
  const out = { clients: C, opsPerClient: N, requests, non200: bad, seconds: +(ms / 1000).toFixed(1), logLength: log.length, expected: C * N, entriesOutOfPlace: wrong, everyClientComplete: complete };
  console.log(JSON.stringify(out)); fs.writeFileSync(`${W}/out/stress.${process.env.BIN || 'leanui-together'}.json`, JSON.stringify(out, null, 1));
  server.kill('SIGKILL'); process.exit(wrong === 0 && complete && log.length === C * N ? 0 : 1);
})().catch((e) => { console.error(e); process.exit(2); });
