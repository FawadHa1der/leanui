// Drives the Room probe: 3 clients, each with its own replica of the production app.wasm (Node 24),
// submit events against a Durable Object authority in workerd with optimistic sequence numbers.
// workerd is SIGKILLed and restarted in the middle (storage on disk). Checks that every replica's
// patch stream equals the authority's replies byte for byte, across the restart.
import { readFileSync, rmSync, mkdirSync } from "node:fs";
import { spawn } from "node:child_process";
import { instantiate, encodeFlush } from "./loader3.mjs";
const WD = process.argv[2], N = Number(process.argv[3] ?? 60), SEED = Number(process.argv[4] ?? 1);
const base = "http://127.0.0.1:8811/room/";
let s = SEED >>> 0; const rnd = (n) => { s = (s + 0x6D2B79F5) >>> 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) % n; };  // mulberry32
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
let wd;
const start = async () => { wd = spawn(WD, ["serve", "config.capnp"], { stdio: "ignore" }); for (let i = 0; i < 100; i++) { try { await fetch("http://127.0.0.1:8811/"); return; } catch { await sleep(50); } } throw new Error("workerd did not start"); };
const kill = async () => { wd.kill("SIGKILL"); await sleep(300); };
const post = async (room, body) => { const t0 = performance.now(); const r = await fetch(base + room, { method: "POST", body }); const b = new Uint8Array(await r.arrayBuffer()); return { status: r.status, bytes: b, ms: performance.now() - t0, how: r.headers.get("x-how"), seq: Number(r.headers.get("x-seq")), dirty: r.headers.get("x-dirty-pages") }; };
rmSync("do", { recursive: true, force: true }); mkdirSync("do");
const mod = await WebAssembly.compile(readFileSync("app.wasm"));
const mk = async () => { const fl = []; const app = await instantiate(mod, { onFlush: (...x) => fl.push(encodeFlush(...x)), log: () => {} }); app.boot("/", "#app", true); const h = fl.splice(0); return { app, fl, seq: 0, stream: [], h }; };
const apply = (c, [k, id, payload]) => { if (k === "e") c.app.event(id, payload); else c.app.callback(id, true, payload); const f = c.fl.splice(0); c.stream.push(Buffer.concat(f)); c.seq++; };
const pull = async (c, room) => { const j = await (await fetch(base + room + "?since=" + c.seq)).json(); for (const e of j.log) apply(c, e); };
const eq = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);

await start();
const cold = await post("main", "h\n/");                       // fresh process: compile + instantiate + boot
const warmNew = []; for (let i = 0; i < 5; i++) warmNew.push((await post("w" + i, "h\n/")).ms);   // new rooms, warm isolate
const clients = [await mk(), await mk(), await mk()];
const hSame = clients.every((c) => eq(c.h[0], cold.bytes));
const authorityKinds = {}; const authority = []; let accepted = 0, stale = 0, restarts = 0, restoredSeen = 0; const evMs = [], restoreMs = [];
const actions = [["e", 1, ""], ["c", 2, "/examples"], ["c", 2, "/benchmarks"], ["c", 2, "/"]];
for (let i = 0; i < N; i++) {
  if (i === Math.floor(N / 3) || i === Math.floor(2 * N / 3)) { await kill(); await start(); restarts++; }
  const c = clients[rnd(3)]; const [k, id, payload] = actions[rnd(actions.length)];
  if (rnd(4) === 0) await pull(c, "main");                    // some clients are up to date, some are not
  const r = await post("main", `${k}\n${c.seq}\n${id}\n${payload}`);
  if (r.status === 200) { accepted++; authorityKinds[k + id + payload] = (authorityKinds[k + id + payload] ?? 0) + 1; authority.push(Buffer.from(r.bytes)); if (r.how === "restored") { restoredSeen++; restoreMs.push(r.ms); } else evMs.push(r.ms); await pull(c, "main"); }
  else if (r.status === 409) { stale++; await pull(c, "main"); }
  else throw new Error("status " + r.status);
}
for (const c of clients) await pull(c, "main");
// reference: one uninterrupted replica fed the accepted log
const ref = await mk(); await pull(ref, "main");
let ok = true; const per = [];
for (const c of [...clients, ref]) { let same = 0; for (let i = 0; i < authority.length; i++) same += eq(c.stream[i], authority[i]); per.push(`${same}/${authority.length}`); ok &&= same === authority.length && c.stream.length === authority.length; }
const med = (a) => a.slice().sort((x, y) => x - y)[Math.floor(a.length / 2)];
console.log(JSON.stringify({ seed: SEED, accepted_by_kind: authorityKinds, submitted: N, accepted, stale_rejected: stale, restarts, restored_seen: restoredSeen, hydration_same_as_authority: hSame,
  streams_identical_to_authority: per, all_identical: ok,
  ms: { cold_first_request_fresh_process: +cold.ms.toFixed(1), new_room_warm_isolate_median: +med(warmNew).toFixed(1), event_median: +med(evMs).toFixed(2), first_request_after_kill_restore: restoreMs.map((x) => +x.toFixed(1)) },
  patch_bytes_total: authority.reduce((n, b) => n + b.length, 0) }));
await kill();
