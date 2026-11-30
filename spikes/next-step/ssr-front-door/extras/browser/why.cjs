const fs = require('fs');
const VOID = new Set(['area','base','br','col','embed','hr','img','input','link','meta','source','track','wbr']);
const SAFE = new Set(['div','span','section','b','i','em','label','article','ul','pre','input','br','img','hr']);
const reasons = {};
const rl = require('readline').createInterface({ input: fs.createReadStream(process.argv[2]) });
rl.on('line', (l) => {
  const c = JSON.parse(l); if (c.kind !== process.argv[3]) return;
  if (c.toks.some((t) => t[0] === 'bad')) return;
  const stack = []; let why = null;
  for (const t of c.toks) {
    if (t[0] === 's') { if (!SAFE.has(t[1]) && !(t[1][0] === 'x' && t[1] !== 'xmp')) { why = 'tag ' + t[1]; break; } if (!VOID.has(t[1])) stack.push(t[1]); }
    else if (t[0] === 'e') { if (VOID.has(t[1])) { why = 'end tag of void ' + t[1]; break; } if (stack[stack.length - 1] !== t[1]) { why = 'misnested'; break; } stack.pop(); }
  }
  if (!why && stack.length) why = 'unclosed';
  if (why) reasons[why] = (reasons[why] || 0) + 1;
});
rl.on('close', () => console.log(Object.entries(reasons).sort((a, b) => b[1] - a[1]).slice(0, 25)));
