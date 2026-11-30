// Probe: class names used in a LeanUI module's templates vs the selectors of its stylesheet.
import fs from "node:fs";
const [css, ...leans] = process.argv.slice(2);
const cssText = css.split(",").map((f) => fs.readFileSync(f, "utf8")).join("\n").replace(/\/\*[\s\S]*?\*\//g, "");
const defined = new Set([...cssText.matchAll(/\.(-?[_a-zA-Z][\w-]*)/g)].map((m) => m[1]).filter((c) => !/^\d/.test(c)));
const used = new Map();
const add = (c, where) => { if (c) used.set(c, (used.get(c) || []).concat(where)); };
for (const f of leans) {
  const lines = fs.readFileSync(f, "utf8").split("\n");
  lines.forEach((line, i) => {
    if (/^\s*--/.test(line)) return;
    const where = `${f.split("/").pop()}:${i + 1}`;
    for (const m of line.matchAll(/\bclass="([^"]*)"/g)) m[1].split(/\s+/).forEach((c) => add(c, where));
    for (const m of line.matchAll(/\bclass:([\w-]+)/g)) add(m[1], where);
    for (const m of line.matchAll(/\bcls\s+"([^"]*)"/g)) m[1].split(/\s+/).forEach((c) => add(c, where));
    for (const m of line.matchAll(/\bclass=\{([^}]*)\}/g)) for (const s of m[1].matchAll(/"([^"]*)"/g)) s[1].split(/\s+/).forEach((c) => add(c, where));
    for (const m of line.matchAll(/\bcls\s+\(([^)]*)\)/g)) for (const s of m[1].matchAll(/"([^"]*)"/g)) s[1].split(/\s+/).forEach((c) => add(c, where));
  });
}
const missing = [...used].filter(([c]) => !defined.has(c));
const unusedCss = [...defined].filter((c) => !used.has(c));
console.log(`${leans.map((f) => f.split("/").pop()).join(", ")} vs ${css}: ${used.size} class names used, ${defined.size} defined in CSS`);
console.log(`  used but not in the stylesheet (${missing.length}): ` + missing.map(([c, w]) => `${c} (${w[0]})`).join(", "));
console.log(`  in the stylesheet but not used by a literal (${unusedCss.length}): ` + unusedCss.join(", "));
