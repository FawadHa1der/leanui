// Re-run (judge): interleaved rounds of leanui-perf native and the proposer's wasm64 builds.
import { execFileSync } from "node:child_process";
const S = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad";
const W = S + "/next-step/client-speed", NODE = S + "/iris/lean-threads/ext/emsdk/node/24.19.0_64bit/bin/node";
const rounds = +process.argv[2], vs = ["native", "a64-today", "b64-ndebug", "c64-ndebug-fa"];
const parse = (out) => { const r = {}; let sec = ""; for (const l of out.split("\n")) { if (/lazy rows/.test(l)) sec = "lazy"; else if (/eager rows/.test(l)) sec = "eager"; const m = l.match(/^\s+(\w+)\s+([\d.e-]+) ms/); if (m && sec === "lazy") r[m[1]] = +m[2]; } return r; };
const res = {};
for (let k = 0; k < rounds; k++) for (const v of vs) {
  const out = v === "native" ? execFileSync("/home/user/leanui/.lake/build/bin/leanui-perf", [], { encoding: "utf8" })
    : execFileSync(NODE, ["--no-liftoff", W + "/out/" + v + "/perf.js"], { encoding: "utf8", cwd: W + "/out/" + v });
  (res[v] ||= []).push(parse(out));
}
const med = (a) => a.slice().sort((x, y) => x - y)[a.length >> 1];
const ops = Object.keys(res[vs[0]][0]);
const M = {}; for (const v of vs) { M[v] = {}; for (const o of ops) M[v][o] = med(res[v].map((r) => r[o])); }
console.log("| op | " + vs.join(" | ") + " |");
for (const o of ops) console.log("| " + o + " | " + vs.map((v) => M[v][o].toFixed(3) + " (" + (M[v][o] / M[vs[0]][o]).toFixed(2) + "x)").join(" | ") + " |");
const gm = (v) => Math.exp(ops.reduce((s, o) => s + Math.log(M[v][o] / M[vs[0]][o]), 0) / ops.length);
console.log("| geomean vs native | " + vs.map((v) => gm(v).toFixed(2) + "x").join(" | ") + " |");
