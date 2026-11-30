const { chromium } = require('/opt/node22/lib/node_modules/playwright');
const fs = require('fs');
(async () => {
  const views = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
  const b = await chromium.launch();
  const out = [];
  for (const v of views) {
    const page = await b.newPage();
    // a full document parse, as a server-rendered page gets (scripts and onerror handlers run)
    await page.setContent('<!doctype html><html><head><meta charset="utf-8"></head><body><div id="app">' + v.html + '</div></body></html>');
    await page.waitForTimeout(150);
    const r = await page.evaluate(() => {
      const app = document.getElementById('app');
      const walk = (n) => n.nodeType === 3 ? { t: n.data } : n.nodeType === 1 ? { e: n.localName, a: [...n.attributes].map(a => [a.name, a.value]), k: [...n.childNodes].map(walk) } : { c: n.data };
      return { pwned: window.__pwned ?? null, ran: window.__ran ?? null, tree: app ? [...app.childNodes].map(walk) : 'no #app' };
    });
    out.push({ name: v.name, html: v.html, ...r });
    await page.close();
  }
  await b.close();
  for (const o of out) console.log(JSON.stringify(o));
})();
