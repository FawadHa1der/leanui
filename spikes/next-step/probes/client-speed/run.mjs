// run.mjs <rounds> <variant[:nodeflags]>...  : interleaved rounds of leanui-perf (default mode, lazy rows), medians per op
import { execFileSync } from "node:child_process";
const S = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad";
const W = S + "/next-step/client-speed", NODE = S + "/iris/lean-threads/ext/emsdk/node/24.19.0_64bit/bin/node";
const rounds = +process.argv[2], vs = process.argv.slice(3);
const res = {};
const parse = (out) => { const r = {}; let sec = ""; for (const l of out.split("\n")) { if (/lazy rows/.test(l)) sec = "lazy"; else if (/eager rows/.test(l)) sec = "eager"; const m = l.match(/^\s+(\w+)\s+([\d.e-]+) ms/); if (m && sec === "lazy") r[m[1]] = +m[2]; } return r; };
const t0 = Date.now();
for (let k = 0; k < rounds; k++) for (const v of vs) {
  const [name, ...flags] = v.split(":");
  const out = name === "native" ? execFileSync("/home/user/leanui/.lake/build/bin/leanui-perf", [], { encoding: "utf8" })
    : execFileSync(NODE, [...flags.filter(Boolean), W + "/out/" + name + "/perf.js"], { encoding: "utf8", cwd: W + "/out/" + name });
  const r = parse(out); (res[v] ||= []).push(r);
}
const med = (a) => a.slice().sort((x, y) => x - y)[a.length >> 1];
const ops = Object.keys(res[vs[0]][0]);
const M = {}; for (const v of vs) { M[v] = {}; for (const o of ops) M[v][o] = med(res[v].map((r) => r[o])); }
console.log("| op | " + vs.join(" | ") + " |"); console.log("|---|" + vs.map(() => "--:").join("|") + "|");
for (const o of ops) console.log("| " + o + " | " + vs.map((v) => M[v][o].toFixed(3) + " (" + (M[v][o] / M[vs[0]][o]).toFixed(2) + "x)").join(" | ") + " |");
const gm = (v) => Math.exp(ops.reduce((s, o) => s + Math.log(M[v][o] / M[vs[0]][o]), 0) / ops.length);
console.log("| geomean vs first | " + vs.map((v) => gm(v).toFixed(2) + "x").join(" | ") + " |");
console.log("rounds", rounds, "secs", ((Date.now() - t0) / 1000).toFixed(0));
