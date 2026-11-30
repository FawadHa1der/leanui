// quota.cjs: the spike's Lean sequencer under a 25% CPU quota (cgroup v1), long poll and plain poll.
// usage: node quota.cjs <quota|free> <bin>
// For each N: N tabs each keep one waiting request open (sync?wait=20000) and re-issue it when answered;
// one more tab logs an op every `gap` ms. Measured: time from "op sent" to "tab k has it", per tab and op.
const http = require('http'); const fs = require('fs'); const { spawn } = require('child_process');
const W = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay';
const CG = '/sys/fs/cgroup/cpu/leanui-next-q';
const mode = process.argv[2] || 'quota'; const BIN = process.argv[3] || 'leanui-together-fast';
const port = 5396; const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
function req(agent, method, path, body) { return new Promise((resolve, reject) => { const r = http.request({ host: '127.0.0.1', port, method, path, agent, headers: body ? { 'content-length': Buffer.byteLength(body) } : {} }, (res) => { const c = []; res.on('data', (x) => c.push(x)); res.on('end', () => resolve({ status: res.statusCode, body: Buffer.concat(c).toString() })); }); r.on('error', reject); if (body) r.write(body); r.end(); }); }
const cpuMs = (pid) => { const f = fs.readFileSync(`/proc/${pid}/stat`, 'utf8').split(' '); return (Number(f[13]) + Number(f[14])) * 10; };
const rssMB = (pid) => +(Number(fs.readFileSync(`/proc/${pid}/statm`, 'utf8').split(' ')[1]) * 4096 / 1048576).toFixed(1);
const pct = (a, p) => a.length ? a[Math.min(a.length - 1, Math.floor(a.length * p))] : null;
async function run(N, gap, secs, kind) {
  const server = spawn(`${W}/repo/.lake/build/bin/${BIN}`, ['--port', String(port), '--dist', 'dist'], { cwd: `${W}/repo`, stdio: 'ignore' });
  if (mode === 'quota') fs.writeFileSync(`${CG}/cgroup.procs`, String(server.pid));
  for (let i = 0; i < 200; i++) { try { await req(undefined, 'GET', '/together/log'); break; } catch (e) { await sleep(50); } }
  const agent = new http.Agent({ keepAlive: true, maxSockets: N + 16 });
  let EPOCH = 0; const ids = [];
  for (let i = 0; i < N + 1; i++) { const [id, e] = (await req(agent, 'POST', '/together/join')).body.split(' ').map(Number); ids.push(id); EPOCH = e; }
  const writer = ids.pop();
  const sent = new Map(); const lat = []; let stop = false; let errors = 0; let requests = 0;
  const tab = async (id) => { let seen = 0;
    while (!stop) {
      let r; const t0 = Date.now();
      try { r = await req(agent, 'POST', kind === 'long' ? '/together/sync?wait=20000' : '/together/sync', `${id} ${seen} 0 ${EPOCH}`); requests++; } catch (e) { if (!stop) errors++; await sleep(100); continue; }
      if (r.status !== 200) { if (!stop) errors++; await sleep(100); continue; }
      const lines = r.body.split('\n').slice(1).filter((x) => x.length); const now = Date.now();
      for (const line of lines) { const m = line.split(' ').slice(2).join(' '); const t = sent.get(m); if (t !== undefined) lat.push(now - t); }
      seen += lines.length;
      if (kind !== 'long') await sleep(Math.max(0, kind - (Date.now() - t0)));
    } };
  const tabs = ids.map((id, k) => (async () => { if (kind !== 'long') await sleep((k * kind) / N); return tab(id); })());
  await sleep(1500);                       // everyone parked / polling
  const c0 = cpuMs(server.pid); const t0 = Date.now(); let acked = 0, wseen = 0, ops = 0; const wlat = [];
  while (Date.now() - t0 < secs * 1000) {
    const m = `t 3 op${ops}`; const ts = Date.now(); sent.set(m, ts);
    try { const r = await req(agent, 'POST', '/together/sync', `${writer} ${wseen} ${acked} ${EPOCH}\n${m}`); requests++;
      if (r.status === 200) { const n = r.body.split('\n').slice(1).filter((x) => x.length).length; wseen += n; acked++; ops++; wlat.push(Date.now() - ts); } else errors++; } catch (e) { errors++; }
    await sleep(Math.max(0, gap - (Date.now() - ts)));
  }
  await sleep(1500);
  const wall = Date.now() - t0; const cpu = cpuMs(server.pid) - c0; const rss = rssMB(server.pid);
  stop = true; server.kill('SIGKILL'); agent.destroy(); await sleep(300);
  lat.sort((a, b) => a - b); wlat.sort((a, b) => a - b);
  const row = { mode, kind: kind === 'long' ? 'long poll' : `poll ${kind} ms`, tabs: N, opEveryMs: gap, ops, deliveriesExpected: ops * N, deliveries: lat.length,
    deliverMs: { p50: pct(lat, 0.5), p95: pct(lat, 0.95), max: pct(lat, 1) }, writerRoundTripMs: { p50: pct(wlat, 0.5), p95: pct(wlat, 0.95) },
    requests, errors, serverCpuShare: +(cpu / wall).toFixed(3), rssMB: rss };
  console.log(JSON.stringify(row)); return row;
}
(async () => {
  const out = [];
  const rows = mode === 'quota'
    ? [[10, 500, 'long'], [20, 500, 'long'], [20, 250, 'long'], [30, 500, 'long'], [50, 500, 'long'], [50, 2000, 'long'], [100, 2000, 'long'], [200, 5000, 'long'],
       [20, 500, 1000], [50, 500, 1000], [75, 2000, 1000], [100, 2000, 1000]]
    : [[20, 500, 'long'], [50, 500, 'long'], [100, 2000, 'long'], [100, 2000, 1000]];
  for (const [N, gap, kind] of rows) out.push(await run(N, gap, 12, kind));
  fs.writeFileSync(`${__dirname}/result.${mode}.json`, JSON.stringify(out, null, 1));
})().catch((e) => { console.error(e); process.exit(1); });
