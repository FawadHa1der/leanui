// Drives leanui-dev: mount, click, edit the source on disk, reload, print the DOM.
import { spawn } from "node:child_process";
import fs from "node:fs";
import readline from "node:readline";
const [file, konst, ...edits] = process.argv.slice(2);
const W = "/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/authoring-adoption";
const p = spawn(W + "/devprobe/.lake/build/bin/leanui-dev", [file, konst, W + "/repo/.lake/build/lib/lean"], { stdio: ["pipe", "pipe", "inherit"] });
const rl = readline.createInterface({ input: p.stdout });
const lines = []; let wake = null;
rl.on("line", (l) => { lines.push(l); if (wake) { wake(); wake = null; } });
const next = async () => { while (!lines.length) await new Promise((r) => (wake = r)); return lines.shift(); };
const cmd = async (c) => { p.stdin.write(c + "\n"); const l = await next(); console.log("> " + c + "\n  " + (l.length > 600 ? l.slice(0, 600) + "…" : l)); return l; };
console.log(await next());
const script = JSON.parse(fs.readFileSync(edits[0], "utf8"));
for (const step of script) {
  if (step.cmd) await cmd(step.cmd);
  if (step.edit) { const s = fs.readFileSync(file, "utf8"); if (!s.includes(step.edit[0])) throw new Error("edit target missing: " + step.edit[0]); fs.writeFileSync(file, s.replace(step.edit[0], step.edit[1])); console.log("# edited: " + step.note); }
}
p.stdin.end();
