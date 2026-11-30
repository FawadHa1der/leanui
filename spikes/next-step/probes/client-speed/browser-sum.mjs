// summarize browser/<variant>.<round>.json : per-op median over rounds (each round = median of 7 fresh loads) of script ms
import fs from "node:fs";
const W = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/client-speed/browser";
const vs = ["bench-today", "bench-ndebug", "bench-ndebug-fa", "bench32-ndebug", "bench32-ndebug-fa"];
const med = (a) => a.slice().sort((x, y) => x - y)[a.length >> 1];
const rows = {}; const van = {}; let n = {};
for (const v of vs) for (let r = 1; r <= 9; r++) {
  const f = `${W}/${v}.${r}.json`; if (!fs.existsSync(f)) continue;
  const cpu = JSON.parse(fs.readFileSync(f, "utf8")).engines.chromium.cpu; n[v] = (n[v] || 0) + 1;
  for (const [op, o] of Object.entries(cpu)) {
    ((rows[op] ||= {})[v] ||= []).push(o.leanui);
    if (o.vanilla) (van[op] ||= []).push(o.vanilla);
  }
}
const key = process.argv[2] || "script";
console.log(`Chromium 157 traced, ${key} ms per click; rounds per variant: ${JSON.stringify(n)}`);
console.log("| op | vanilla | " + vs.join(" | ") + " |"); console.log("|---|--:|" + vs.map(() => "--:").join("|") + "|");
const gm = Object.fromEntries(vs.map((v) => [v, []])); const gv = Object.fromEntries(vs.map((v) => [v, []]));
for (const [op, o] of Object.entries(rows)) {
  const va = med(van[op].map((x) => x[key])), base = med(o[vs[0]].map((x) => x[key]));
  console.log(`| ${op} | ${va.toFixed(2)} | ` + vs.map((v) => { if (!o[v]) return "-"; const m = med(o[v].map((x) => x[key])); gm[v].push(m / base); gv[v].push(m / va); return `${m.toFixed(2)} (${(m / base).toFixed(2)}x)`; }).join(" | ") + " |");
}
const g = (a) => a.length ? Math.exp(a.reduce((s, x) => s + Math.log(x), 0) / a.length).toFixed(2) + "x" : "-";
console.log("| geomean vs today | | " + vs.map((v) => g(gm[v])).join(" | ") + " |");
console.log("| geomean vs vanilla | | " + vs.map((v) => g(gv[v])).join(" | ") + " |");
