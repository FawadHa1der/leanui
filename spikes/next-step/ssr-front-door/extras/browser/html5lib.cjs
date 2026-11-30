// SPIKE: the specification tokenizer against the html5lib-tests tokenizer suite (Data state).
//   node html5lib.cjs <dir with *.test> <leanui-ssr-model binary>
// Rule under test: wherever the model answers (no `bad` token), its tokens are the suite's expected tokens.
const fs = require('fs'), path = require('path'), cp = require('child_process');
const dir = process.argv[2], bin = process.argv[3];
const unesc = (s) => s.replace(/\\u([0-9a-fA-F]{4})/g, (_, h) => String.fromCharCode(parseInt(h, 16)));
const wellFormed = (s) => !/[\uD800-\uDBFF](?![\uDC00-\uDFFF])|(?<![\uD800-\uDBFF])[\uDC00-\uDFFF]/.test(s);
const cases = [];
for (const f of fs.readdirSync(dir).filter((f) => f.endsWith('.test')).sort()) {
  const j = JSON.parse(fs.readFileSync(path.join(dir, f), 'utf8'));
  for (const t of j.tests || []) {
    if (t.initialStates && !t.initialStates.includes('Data state')) continue;
    let input = t.input, output = t.output;
    if (t.doubleEscaped) { input = unesc(input); output = JSON.parse(unesc(JSON.stringify(output).replace(/\\\\u/g, '\\u')).replace(/[\u0000-\u001f]/g, (c) => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0'))); }
    if (!wellFormed(input)) continue;
    cases.push({ file: f, description: t.description, input, output });
  }
}
const tmpIn = path.join(__dirname, 'h5.in'), tmpOut = path.join(__dirname, 'h5.out');
fs.writeFileSync(tmpIn, cases.map((c) => Buffer.from(c.input, 'utf8').toString('hex')).join('\n') + '\n');
cp.execFileSync(bin, ['--tokenize', tmpIn, tmpOut]);
const outs = fs.readFileSync(tmpOut, 'utf8').trim().split('\n').map((l) => JSON.parse(l));
// the suite's form: characters coalesced, attributes as an object
const canonModel = (toks) => { const o = []; for (const t of toks) {
  if (t[0] === 'c') { if (o.length && o[o.length - 1][0] === 'Character') o[o.length - 1][1] += t[1]; else o.push(['Character', t[1]]); }
  else if (t[0] === 's') o.push(['StartTag', t[1], Object.fromEntries(t[2])]);
  else if (t[0] === 'e') o.push(['EndTag', t[1]]);
  else if (t[0] === 'm') o.push(['Comment', t[1]]); }
  return o; };
const sortObj = (x) => Array.isArray(x) ? x.map(sortObj) : x && typeof x === 'object' ? Object.fromEntries(Object.keys(x).sort().map((k) => [k, sortObj(x[k])])) : x;
const per = {}; let answered = 0, agree = 0; const bad = [];
cases.forEach((c, i) => {
  const p = per[c.file] || (per[c.file] = { cases: 0, answered: 0, agree: 0 }); p.cases++;
  const toks = outs[i]; if (!toks || toks.some((t) => t[0] === 'bad')) return;
  p.answered++; answered++;
  if (JSON.stringify(sortObj(canonModel(toks))) === JSON.stringify(sortObj(c.output))) { p.agree++; agree++; }
  else bad.push({ file: c.file, description: c.description, input: c.input, want: c.output, got: canonModel(toks) });
});
console.log('html5lib-tests tokenizer cases that start in the Data state:', cases.length);
for (const [f, p] of Object.entries(per)) console.log(' ', f.padEnd(30), 'cases', String(p.cases).padStart(5), ' model answers', String(p.answered).padStart(5), ' agree', String(p.agree).padStart(5));
console.log('model answers:', answered, ' agree with the expected tokens:', agree, ' disagree:', bad.length);
for (const b of bad.slice(0, 12)) console.log('DISAGREE', JSON.stringify(b));
process.exit(bad.length ? 1 : 0);
