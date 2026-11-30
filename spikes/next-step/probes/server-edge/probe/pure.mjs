// Is a LeanUI reply a function of (flags, events) only? Run the production app.wasm three times with
// different clocks and different entropy and compare every flush byte for byte.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { instantiate, encodeFlush } from "./loader3.mjs";
const mod = await WebAssembly.compile(readFileSync(process.argv[2]));
const flagsList = ["/", "/examples", "/benchmarks"];
const events = [["e",1,""],["c",2,"/examples"],["e",1,""],["c",2,"/benchmarks"],["e",1,""],["c",2,"/"],["e",1,""],["e",1,""]];
const worlds = {
  real:   {},
  frozen: { clock: () => 0, rand: (b) => b.fill(0) },
  weird:  { clock: (() => { let t = 1e15; return () => (t += 7919.5); })(), rand: (b) => b.fill(0xA5) },
};
let total = 0, same = 0;
for (const flags of flagsList) {
  const digests = {};
  for (const [name, w] of Object.entries(worlds)) {
    const fl = []; const app = await instantiate(mod, { onFlush: (...x) => fl.push(encodeFlush(...x)), log: () => {}, ...w });
    app.boot(flags, "#app", true);
    for (const [k,a,p] of events) { if (k === "e") app.event(a, p); else app.callback(a, true, p); fl.push(new Uint8Array([0xff])); }
    digests[name] = createHash("sha256").update(Buffer.concat(fl)).digest("hex").slice(0, 16) + ":" + fl.reduce((n, x) => n + x.length, 0);
  }
  const ok = new Set(Object.values(digests)).size === 1; total++; same += ok;
  console.log(flags.padEnd(12), JSON.stringify(digests), ok ? "IDENTICAL" : "DIFFERENT");
}
console.log(`${same}/${total} flag values: replies independent of clock and entropy`);
