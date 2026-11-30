// parked.cjs: N waiting (long-poll) requests against the Lean sequencer: what do they cost, do they all wake?
let EPOCH = 0;
const http = require('http'); const fs = require('fs');
const { spawn } = require('child_process');
const W = '/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay';
const port = 5391; const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
function req(agent, method, path, body) { return new Promise((resolve, reject) => { const r = http.request({ host: '127.0.0.1', port, method, path, agent, headers: body ? { 'content-length': Buffer.byteLength(body) } : {} }, (res) => { const c = []; res.on('data', (x) => c.push(x)); res.on('end', () => resolve({ status: res.statusCode, body: Buffer.concat(c).toString() })); }); r.on('error', reject); if (body) r.write(body); r.end(); }); }
const stat = (pid) => { const f = fs.readFileSync(`/proc/${pid}/stat`, 'utf8').split(' '); const rss = Number(fs.readFileSync(`/proc/${pid}/statm`, 'utf8').split(' ')[1]) * 4096; return { cpuMs: (Number(f[13]) + Number(f[14])) * 10, rssMB: +(rss / 1048576).toFixed(1) }; };
(async () => {
  const server = spawn(`${W}/repo/.lake/build/bin/${process.env.BIN || 'leanui-together'}`, ['--port', String(port), '--dist', 'dist'], { cwd: `${W}/repo`, stdio: 'ignore' });
  for (let i = 0; i < 100; i++) { try { await req(undefined, 'GET', '/together/log'); break; } catch (e) { await sleep(50); } }
  const out = [];
  for (const N of [100, 1000]) {
    const agent = new http.Agent({ keepAlive: true, maxSockets: N + 8 });
    const ids = []; for (let i = 0; i < N; i++) { const [i, e] = (await req(agent, 'POST', '/together/join')).body.split(' ').map(Number); ids.push(i); EPOCH = e; }
    const len = (await req(agent, 'GET', '/together/log')).body.split('\n').length - 1;
    const s0 = stat(server.pid);
    // (a) N tabs polling every 300 ms for 6 s
    let polls = 0; const end = Date.now() + 6000;
    await Promise.all(ids.map(async (id, k) => { await sleep((k * 300) / N); while (Date.now() < end) { await req(agent, 'POST', '/together/sync', `${id} ${len} 0 ${EPOCH}`); polls++; await sleep(300); } }));
    const s1 = stat(server.pid);
    // (b) N tabs each with one waiting request, 6 s idle
    let woke = 0; const t0 = Date.now(); const lat = [];
    const waits = ids.map((id) => req(agent, 'POST', '/together/sync?wait=20000', `${id} ${len} 0 ${EPOCH}`).then((r) => { woke++; lat.push(Date.now() - tSubmit); return r; }));
    let tSubmit = 0;
    await sleep(6000);
    const s2 = stat(server.pid); const parkedWoke = woke;
    // (c) one op arrives: everyone must be answered
    tSubmit = Date.now(); await req(agent, 'POST', '/together/sync', `${ids[0]} ${len} 0 ${EPOCH}\nt 3 w${N}`);
    const rs = await Promise.all(waits); lat.sort((a, b) => a - b);
    const s3 = stat(server.pid);
    const row = { tabs: N, poll300: { requests: polls, serverCpuMsPer6s: s1.cpuMs - s0.cpuMs }, parked: { answeredWhileIdle: parkedWoke, serverCpuMsPer6s: s2.cpuMs - s1.cpuMs, rssMB: s2.rssMB },
      wake: { answered: rs.filter((r) => r.status === 200 && r.body.split('\n').length === 2).length, medianMs: lat[Math.floor(N / 2)], maxMs: lat[N - 1], serverCpuMs: s3.cpuMs - s2.cpuMs } };
    console.log(JSON.stringify(row)); out.push(row); agent.destroy();
  }
  fs.writeFileSync(`${W}/out/parked.${process.env.BIN || 'leanui-together'}.json`, JSON.stringify(out, null, 1));
  server.kill('SIGKILL');
})().catch((e) => { console.error(e); process.exit(1); });
