// Snapshot/restore of a booted LeanUI app.wasm (production binary), Node 24.
// A: instantiate, ctors, boot(flags) -> snapshot = copy of linear memory. Then events.
// B: fresh instance of the same module, NO ctors, NO boot; memory := snapshot; same events.
// Compares every flush byte for byte.
import { readFileSync, writeFileSync } from "node:fs";
import { brotliCompressSync, gzipSync, constants } from "node:zlib";
import { instantiate, encodeFlush } from "./loader2.mjs";
const [wasmPath, flags = "/", mode = "full"] = process.argv.slice(2);
const events = [["e",1,""],["c",2,"/examples"],["e",1,""],["c",2,"/benchmarks"],["e",1,""],["c",2,"/"],["e",1,""],["e",1,""]];
const drive = (app, fl) => { const out = []; for (const [k,a,p] of events) { if (k === "e") app.event(a, p); else app.callback(a, true, p); out.push(fl.splice(0)); } return out; };
const t0 = performance.now();
const mod = await WebAssembly.compile(readFileSync(wasmPath));
const t1 = performance.now();
if (mode === "restore-only") {
  const snap = readFileSync("snap.bin"); const fl = [];
  const s0 = performance.now();
  const b = await instantiate(mod, { onFlush: (...a) => fl.push(encodeFlush(...a)), restore: snap });
  const s1 = performance.now();
  b.event(1, ""); const s2 = performance.now();
  console.log(`restore-only: compile ${(t1-t0).toFixed(1)} ms; instantiate+restore ${(s1-s0).toFixed(1)} ms; first event ${(s2-s1).toFixed(2)} ms (${fl[0].length} B)`);
  process.exit(0);
}
const fa = [];
const a = await instantiate(mod, { onFlush: (...x) => fa.push(encodeFlush(...x)), log: () => {} });
const t2 = performance.now();
a.boot(flags, "#app", true);
const t3 = performance.now();
const h = fa.splice(0);
const snap = new Uint8Array(a.memory().buffer).slice();
const ra = drive(a, fa);
const fb = [];
const s0 = performance.now();
const b = await instantiate(mod, { onFlush: (...x) => fb.push(encodeFlush(...x)), log: () => {}, restore: snap });
const s1 = performance.now();
const rb = drive(b, fb);
let same = 0; for (let i = 0; i < ra.length; i++) { const x = Buffer.concat(ra[i]), y = Buffer.concat(rb[i]); same += x.equals(y); }
// second cold boot in the same process (code already compiled/tiered): the runtime-init work itself
const fc = []; const c0 = performance.now();
const c = await instantiate(mod, { onFlush: (...x) => fc.push(encodeFlush(...x)), log: () => {} });
const c1 = performance.now(); c.boot(flags, "#app", true); const c2 = performance.now();
// snapshot size
let nz = 0, hi = 0; for (let p = 0; p < snap.length; p += 65536) { let z = true; for (let i = p; i < p + 65536; i++) if (snap[i]) { z = false; break; } if (!z) { nz++; hi = p + 65536; } }
const trimmed = snap.subarray(0, hi);
console.log(JSON.stringify({ compile_ms: +(t1-t0).toFixed(1), inst_ctors_ms: +(t2-t1).toFixed(1), boot_ms: +(t3-t2).toFixed(1), hydrate_bytes: h.map(x=>x.length),
  restore_inst_ms: +(s1-s0).toFixed(2), replies_identical: `${same}/${ra.length}`, reply_sizes: ra.map(r=>r.map(x=>x.length)),
  second_boot_same_process_ms: { inst_ctors: +(c1-c0).toFixed(1), boot: +(c2-c1).toFixed(1) },
  snapshot: { bytes: snap.length, nonzero_64k_pages: nz, highest_nonzero_MiB: +(hi/1048576).toFixed(2), trimmed_bytes: trimmed.length,
    gzip9: gzipSync(trimmed, { level: 9 }).length, brotli5: brotliCompressSync(trimmed, { params: { [constants.BROTLI_PARAM_QUALITY]: 5 } }).length } }));
writeFileSync("snap.bin", trimmed);
