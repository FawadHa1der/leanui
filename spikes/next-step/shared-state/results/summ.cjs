const fs = require('fs');
for (const f of process.argv.slice(2)) {
  const t = fs.readFileSync(f, 'utf8'); const i = t.indexOf('\n{\n "checks"'); if (i < 0) { console.log(f, 'no json'); continue; }
  const j = JSON.parse(t.slice(i + 1, t.lastIndexOf('}') + 1));
  const ok = j.checks.filter((c) => c.ok).length, bad = j.checks.filter((c) => !c.ok).map((c) => c.name);
  console.log(require('path').basename(f), JSON.stringify({ checks: `${ok}/${j.checks.length}`, failed: bad, clicks: j.random?.clicks, log: j.logLength, frames: j.frames, latency: j.latencyMs, requests: j.requests, end: j.counters.end }));
}
