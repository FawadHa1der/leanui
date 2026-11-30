// SPIKE: the specification tokenizer (LeanUI/Proofs/Tokenizer.lean) against Chromium's HTML parser.
//   node tokfuzz.cjs <corpus.jsonl>     (corpus from leanui-ssr-model)
// For every input the model reads without a `bad` token, and whose tokens are "tree-safe"
// (properly nested, only ordinary HTML elements, so that tree construction is one push or pop per
// tag), the DOM Chromium builds must be the tree of those tokens. One tree-construction rule is
// applied to the model's tokens: a line feed right after <pre>/<listing> is dropped.
const { chromium } = require('/opt/node22/lib/node_modules/playwright');
const fs = require('fs');
const VOID = new Set(['area','base','br','col','embed','hr','img','input','link','meta','source','track','wbr']);
const SAFE = new Set(['div','span','section','b','i','em','s','u','label','article','ul','pre','input','br','img','hr']);
// Names with their own tree-construction rules (the standard's "special" and formatting elements and a few more):
// a token stream using one of them outside SAFE is not compared.
const DENY = new Set(('address applet area article aside base basefont bgsound blockquote body br button caption center col colgroup dd details dir div dl dt embed fieldset figcaption figure footer form frame frameset h1 h2 h3 h4 h5 h6 head header hgroup hr html iframe img input keygen li link listing main marquee menu meta nav noembed noframes noscript object ol p param plaintext pre script search section select source style summary table tbody td template textarea tfoot th thead title tr track ul wbr xmp ' +
  'a b big code em font i nobr s small strike strong tt u image option optgroup rb rp rt rtc ruby math svg selectedcontent').split(' '));
const ordinary = (name, parent) => SAFE.has(name) || (name === 'li' && parent === 'ul') || !DENY.has(name);

// tokens -> tree, or null when not tree-safe
function tree(toks) {
  const root = []; const stack = [{ name: '#root', kids: root }];
  let dropLf = false;
  const text = (c) => {
    if (c === '&') return; // TEETH: a model that loses a decoded &
    const kids = stack[stack.length - 1].kids; const last = kids[kids.length - 1];
    if (last && last[0] === 't') last[1] += c; else kids.push(['t', c]);
  };
  for (const t of toks) {
    if (t[0] === 'c') { if (dropLf && t[1] === '\n') { dropLf = false; continue; } dropLf = false; text(t[1]); continue; }
    dropLf = false;
    if (t[0] === 'm') { stack[stack.length - 1].kids.push(['m', t[1]]); continue; }
    if (t[0] === 's') {
      if (!ordinary(t[1], stack[stack.length - 1].name)) return null;
      const el = ['e', t[1], t[2], []];
      stack[stack.length - 1].kids.push(el);
      if (!VOID.has(t[1])) { stack.push({ name: t[1], kids: el[3] }); if (t[1] === 'pre') dropLf = true; }
      continue;
    }
    if (t[0] === 'e') {
      if (VOID.has(t[1]) || stack.length < 2 || stack[stack.length - 1].name !== t[1]) return null;
      stack.pop(); continue;
    }
    return null;
  }
  return stack.length === 1 ? root : null;
}

function inPage(htmls) {
  const walk = (n) => n.nodeType === 3 ? ['t', n.data] : n.nodeType === 8 ? ['m', n.data]
    : ['e', n.localName, [...n.attributes].map((a) => [a.name, a.value]), [...n.childNodes].map(walk)];
  return htmls.map((h) => {
    const d = new DOMParser().parseFromString('<!doctype html><html><head><meta charset="utf-8"></head><body><div id="app">' + h + '</div></body></html>', 'text/html');
    const app = d.getElementById('app');
    if (!app || d.body.childNodes.length !== 1 || d.body.firstChild !== app) return JSON.stringify({ escaped: true, body: [...d.body.childNodes].map(walk) });
    return JSON.stringify([...app.childNodes].map(walk));
  });
}

(async () => {
  const lines = fs.readFileSync(process.argv[2], 'utf8').trim().split('\n').map((l) => JSON.parse(l));
  console.log('inputs:', lines.length);
  const b = await chromium.launch(); const page = await b.newPage();
  await page.setContent('<!doctype html><title>tokfuzz</title>');
  const mk = () => ({ total: 0, bad: 0, unsafe: 0, compared: 0, mismatch: 0 });
  const stats = { view: mk(), mutant: mk(), weird: mk() };
  const insideClean = { total: 0, compared: 0, mismatch: 0 };
  const todo = [];
  for (const c of lines) {
    const s = stats[c.kind]; s.total++;
    if (c.toks.some((t) => t[0] === 'bad')) { s.bad++; continue; }
    const tr = tree(c.toks);
    if (c.kind === 'view' && c.inside && c.hazards === 0) insideClean.total++;
    if (!tr) { s.unsafe++; continue; }
    todo.push({ c, want: JSON.stringify(tr) });
  }
  const examples = [];
  for (let i = 0; i < todo.length; i += 400) {
    const batch = todo.slice(i, i + 400);
    const got = await page.evaluate(inPage, batch.map((x) => x.c.html));
    batch.forEach((x, k) => {
      const s = stats[x.c.kind]; s.compared++;
      const clean = x.c.kind === 'view' && x.c.inside && x.c.hazards === 0;
      if (clean) insideClean.compared++;
      if (got[k] !== x.want) { s.mismatch++; if (clean) insideClean.mismatch++; if (examples.length < 5) examples.push({ kind: x.c.kind, html: x.c.html.slice(0, 300), want: x.want.slice(0, 300), got: got[k].slice(0, 300) }); }
    });
  }
  await b.close();
  console.log('chromium', (await Promise.resolve(require('/opt/node22/lib/node_modules/playwright/package.json').version)));
  console.log(JSON.stringify(stats, null, 1));
  console.log('views inside the theorem with no lint hazard:', JSON.stringify(insideClean));
  for (const e of examples) console.log('MISMATCH', JSON.stringify(e));
  process.exit(stats.view.mismatch + stats.mutant.mismatch + stats.weird.mismatch === 0 ? 0 : 1);
})();
