import { readFileSync, writeFileSync } from "node:fs";
import { instantiate, encodeFlush } from "./mini-loader.mjs";
const [wasmPath, flags, outPrefix, ...events] = process.argv.slice(2);
const calls = new Map();
let flushes = [];
const t0 = performance.now();
const mod = await WebAssembly.compile(readFileSync(wasmPath));
const t1 = performance.now();
const app = await instantiate(mod, { onFlush: (...a) => flushes.push(encodeFlush(...a)), trace: (n) => calls.set(n, (calls.get(n) ?? 0) + 1) });
const t2 = performance.now();
const ok = app.boot(flags, "#app", true);
const t3 = performance.now();
console.log("compile", (t1 - t0).toFixed(1), "ms; instantiate+ctors", (t2 - t1).toFixed(1), "ms; boot (init+hydrate)", (t3 - t2).toFixed(1), "ms; ok", ok, "flushes", flushes.length, flushes.map(f => f.length));
const one = () => { const f = flushes; flushes = []; if (f.length > 1) throw new Error(f.length + " flushes"); return f[0] ?? new Uint8Array(0); };
writeFileSync(outPrefix + "-h.bin", one());
let i = 0;
for (const ev of events) { const [slot, ...rest] = ev.split(":"); const s = performance.now(); app.event(Number(slot), rest.join(":")); const b = one(); console.log("event", ev, (performance.now() - s).toFixed(2), "ms", b.length, "bytes"); writeFileSync(outPrefix + "-e" + (i++) + ".bin", b); }
console.log("imports called:", JSON.stringify(Object.fromEntries(calls)), "memory", app.memory().buffer.byteLength);
