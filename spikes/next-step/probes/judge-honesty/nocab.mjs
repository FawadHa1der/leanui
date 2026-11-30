// Judge probe: native leanui-perf with the inline C (repo build) vs without it (scratch build), interleaved.
import { execFileSync } from "node:child_process";
const J = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/judge-engineer";
const bins = { "with-C": "/home/user/leanui/.lake/build/bin/leanui-perf", "no-C": J + "/noc/.lake/build/bin/leanui-perf" };
const rounds = +process.argv[2];
const parse = (out) => { const r = {}; let sec = ""; for (const l of out.split("\n")) { if (/lazy rows/.test(l)) sec = "lazy"; else if (/eager rows/.test(l)) sec = "eager"; const m = l.match(/^\s+(\w+)\s+([\d.e-]+) ms/); if (m && sec) r[sec + ":" + m[1]] = +m[2]; } return r; };
const res = {};
for (let k = 0; k < rounds; k++) for (const v of Object.keys(bins)) (res[v] ||= []).push(parse(execFileSync(bins[v], [], { encoding: "utf8" })));
const med = (a) => a.slice().sort((x, y) => x - y)[a.length >> 1];
const ops = Object.keys(res["with-C"][0]);
let lg = 0, n = 0, lgE = 0, nE = 0;
for (const o of ops) { const a = med(res["with-C"].map((r) => r[o])), b = med(res["no-C"].map((r) => r[o])); console.log(o.padEnd(18), a.toFixed(3), b.toFixed(3), (b / a).toFixed(2) + "x"); if (o.startsWith("lazy")) { lg += Math.log(b / a); n++; } else { lgE += Math.log(b / a); nE++; } }
console.log("geomean no-C / with-C, lazy rows:", Math.exp(lg / n).toFixed(2) + "x", " eager rows:", Math.exp(lgE / nE).toFixed(2) + "x");
