// which shapes of the hand-grammar strings were inside the model (and so compared)?
const fs = require('fs');
const feats = { 'upper-case tag or attribute name': /<[a-z]*[A-Z]|\s[a-z]*[A-Z][a-zA-Z:.]*=/, 'tab/LF/FF between attributes': /<[^>]*[\t\n\f][^>]*>/, '&#13;': /&#13;/, '&amp;amp;': /&amp;amp;/,
  'non-ASCII name': /<x[é😀]|\sé/, 'name with : . _': /\s(a:b|a\.b|a_b)|<x\.y|<xA:b/, 'tag name with quote, = or <': /<x["'=<]q/, 'comment': /<!--/, 'bare attribute': /<[^>]*\s[a-zA-Z:._é-]+[\s>]/, 'valueless then valued': / [a-z]+ [a-z]+="/,
  "single quote, =, / or > in a value": /="[^"]*['=\/>][^"]*"/, 'raw < in a value': /="[^"]*<[^"]*"/, 'text with > " \' = /': />[^<]*[>"'=\/]/ };
const n = {}; let total = 0;
const rl = require('readline').createInterface({ input: fs.createReadStream(process.argv[2]) });
rl.on('line', (l) => { const c = JSON.parse(l); if (c.kind !== 'weird' || c.toks.some((t) => t[0] === 'bad')) return; total++; for (const [k, re] of Object.entries(feats)) if (re.test(c.html)) n[k] = (n[k] || 0) + 1; });
rl.on('close', () => { console.log('hand-grammar strings inside the model:', total); for (const k of Object.keys(feats)) console.log(' ', k + ':', n[k] || 0); });
