const { chromium } = require('/opt/node22/lib/node_modules/playwright');
(async () => {
  const b = await chromium.launch(); const page = await b.newPage();
  await page.setContent('<!doctype html><div id=app></div>');
  const r = await page.evaluate(() => {
    const out = {};
    try { document.createElement('div').setAttribute('a><img src=x onerror=window.__pwned=1 b', 'v'); out.attr = 'ok'; } catch (e) { out.attr = e.name; }
    try { document.createElement('img src=x onerror=window.__pwned=2'); out.tag = 'ok'; } catch (e) { out.tag = e.name; }
    const t = document.createTextNode('x\u0000y'); out.nulTextLen = t.data.length;
    const d = document.createElement('div'); d.setAttribute('title', 'a\u0000b'); out.nulAttr = d.getAttribute('title').length + ':' + d.getAttribute('title').charCodeAt(1);
    return out;
  });
  console.log(JSON.stringify(r)); await b.close();
})();
