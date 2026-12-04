// The shared sheet at /together/ (examples/Together.lean, mounted by examples/SiteServer.lean) in a
// real browser: tabs in separate browser contexts against a leanui-site that this test starts on
// port 5381, restarts once, and stops (by its PID).
//   tools/build-app.sh TogetherApp together && lake build leanui-site
//   node tests/browser/together.mjs [chromium|firefox] [--seed N] [--clicks N]
// Run it under the host browser lock.
//
// Every time the test looks at a tab it reads the sheet from the DOM and checks it (`wrong`): no
// shift over its seats, nobody in two seats, the tab's own seat marked, and every button and every
// sentence of the app that depends on the tab's state as the sheet the tab shows and what the test
// did in it require, word for word. It reads the DOM, and counts a sentence or a seat only if the
// browser says that it is shown (`checkVisibility`). Of where things are it asks, at every look,
// that every control is shown, is what a pointer at its middle would hit, and is where it was when
// the tab first showed the same seats: a sentence that comes or goes moves no control. Most clicks
// are made in the page, in one step with the look after them, so what a click changes is seen
// before any reply can arrive. Each kind of control is also clicked with the pointer (`point`), and
// a take, a leave, a clear and the switch twice in a row: the second click of a double click must
// not do something else. The windows are 1280 by 1400; one is 360 wide, where the page has its
// narrow layout, and a seat is taken there with the pointer.
//
// The test is also a visitor of the room (`probe`): it reads the whole log, so it knows when a tab
// has read all of it, and it replays the log with the sheet's rules written a second time, here in
// JavaScript (`replay`). Each time it has waited until the tabs it compares (all of them, or all
// but one that is offline or held back) are online, have read the whole log and have nothing
// unconfirmed (`checkpoint`, about twenty times a run), each of them must show that replay, and the
// log must hold each of their clicks once and in order.
//
// The cases, in order: what no button sends (a visitor that is not the page asks for a seat in a
// shift that does not exist, for a seat, and for a second one); a take behind another visitor's;
// the switch (a change waits in the tab, which reads nothing); two tabs that ask for the last seat
// of a shift before either request is in the log; a clear; a request that is looked at while it is
// unconfirmed; seeded random clicks with two switches flapping; a fourth tab that joins at the end;
// a tab in the narrow window that has not joined yet, and joins; a queue of 500; three minutes
// without input, with the page's clock run forward; every sheet a `MutationObserver` saw between
// the looks; the page's panel (every link into the repository leads to a file that declares the
// names quoted); a restart of the server and a reload; the room's limits. Until the test stops the
// server, no console error and no failed request of a page is allowed.
//
// The waits are on conditions, with timeouts. The pauses between random clicks are under 100 ms.
import { spawn } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { pw } from "./playwright.mjs";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const argv = process.argv.slice(2);
const option = (name, d) => (argv.includes(name) ? Number(argv[argv.indexOf(name) + 1]) : d);
const engine = argv[0] && !argv[0].startsWith("--") ? argv[0] : "chromium";
const SEED = option("--seed", 1), CLICKS = option("--clicks", 240);
const PORT = 5381, BASE = `http://127.0.0.1:${PORT}/together/`;
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
// Wait for a condition. It is asked from here, so it needs none of a page's timers or frames.
async function until(what, condition) {
  for (const deadline = Date.now() + 60000; !(await condition()); await sleep(50))
    if (Date.now() > deadline) throw new Error(`timed out waiting for ${what}`);
}

if (!fs.existsSync(path.join(ROOT, "dist/together/app.wasm"))) {
  console.error("no dist/together: run `tools/build-app.sh TogetherApp together` first");
  process.exit(2);
}

// ---- the sheet, a second time ----
// The shifts as examples/Together.lean has them, and the sheet's rules: a take needs a free seat and
// a sender without one, a leave frees its sender's seat, a clear empties the sheet.
const SHIFTS = [["Door, 18:00", 1], ["Bar, 18:00", 2], ["Bar, 21:00", 2], ["Clean-up, 23:00", 3]];
function replay(log) {
  let seats = [];   // [shift, visitor], in the order the seats were taken
  for (const [who, text] of log) {
    const take = /^t (\d)$/.exec(text);
    if (take) {
      const k = Number(take[1]);
      if (seats.filter(([j]) => j === k).length < (SHIFTS[k]?.[1] ?? 0) && !seats.some(([, v]) => v === who)) seats.push([k, who]);
    } else if (text === "l") seats = seats.filter(([, v]) => v !== who);
    else if (text === "c") seats = [];
    else throw new Error(`the log holds an entry this page does not write: ${JSON.stringify(text)}`);
  }
  return SHIFTS.map((_, k) => seats.filter(([j]) => j === k).map(([, v]) => v));
}
// What a click on a button puts into the log.
const written = (id) => (id === "clear" ? "c" : id.startsWith("leave-") ? "l" : `t ${id.slice(5)}`);
// The app's sentences, word for word, and the bound of a tab's queue (LeanUI.Sync.maxPending).
const QUEUE = 500;
const SAYS = {
  // the first line, before the tab has joined and once its sheet is gone (otherwise: who it is)
  unjoined: "Not joined yet.",
  gone: "This sheet is gone.",
  // the sentences that come and go, below the controls
  waiting: "This tab has not joined the sheet yet: its buttons are off until the server has given it a visitor number.",
  lost: "The server has started a new sheet, because it was restarted or this sheet reached one of its limits. The table above is what this tab last showed of the old one. Reload this page to join the new one.",
  rule: "A visitor holds one seat at most: to take another one, leave yours first.",
  offline: "This tab is offline: it sends nothing and takes no changes from the server. What you do here waits in this tab, and is sent once you switch it back on.",
  paused: "This tab has stopped asking the server, after 3 minutes without input: the sheet above may be out of date. Resume Any other button here that is not off resumes it too.",
  full: (pending) => `This tab holds ${pending} changes that are not confirmed yet, and takes no more until some are.`,
  missed: (k) => `You asked for a seat in “${SHIFTS[k][0]}” and do not hold one there: when your request reached the log the shift was full or you already held a seat, or the sheet was cleared after it.`,
  status: (seen, pending, lost) => `Log entries this tab has read: ${seen}. Changes of yours that ${lost ? "were never confirmed" : "are not confirmed yet"}: ${pending}.`,
};

// ---- the server ----
let server;
async function startServer() {
  server = spawn(path.join(ROOT, ".lake/build/bin/leanui-site"), ["--port", String(PORT), "--quiet"], { cwd: ROOT, stdio: ["ignore", "ignore", "inherit"] });
  // ready when it answers (its stdout is block-buffered in a pipe, so no banner to wait for)
  for (let i = 0; ; i++) {
    try { if ((await fetch(BASE, { signal: AbortSignal.timeout(2000) })).ok) return; } catch {}
    if (i > 200 || server.exitCode !== null) throw new Error("leanui-site did not start");
    await sleep(100);
  }
}
// Stop the server: SIGTERM, and SIGKILL if it has not exited ten seconds later. That happens. With
// a request in flight at the signal, leanui-site sometimes closes its listener and then neither
// answers that request nor exits: seen once in about a hundred runs of this test, and in a few of
// 40 rounds with six plain sockets that sent requests one after another, before and after main's
// change to `serve`. The restart below needs the process gone, not a clean exit.
let killed = 0;
async function stopServer() {
  const s = server;
  if (!s || s.exitCode !== null || s.signalCode !== null) return;
  const gone = new Promise((r) => s.once("exit", r));
  s.kill("SIGTERM");
  const kill = setTimeout(() => { killed++; s.kill("SIGKILL"); }, 10000);
  await gone;
  clearTimeout(kill);
}
process.on("exit", () => { try { server?.kill("SIGKILL"); } catch {} });

// ---- the test's own visitor: it reads the log, and sends the messages it is told to ----
async function post(url, body) {
  const r = await fetch(BASE + url, { method: "POST", body, signal: AbortSignal.timeout(30000) });
  return { status: r.status, text: await r.text() };
}
// a message as a field of a row (docs/SYNC.md, section 2), and back
const escape = (text) => text.replace(/\\/g, "\\\\").replace(/ /g, "\\s").replace(/\n/g, "\\n");
const unescape = (field) => field.replace(/\\(.)/gs, (_, c) => (c === "s" ? " " : c === "n" ? "\n" : c));
async function newProbe() {
  const joined = await post("join", "");
  const [id, secret, epoch] = joined.text.split(" ");   // kept as text: the secret has 128 bits
  if (joined.status !== 200 || !/^\d+ \d+ \d+$/.test(joined.text)) throw new Error(`join was answered ${joined.status} ${joined.text}`);
  const log = [];
  let sent = 0;
  // its next messages, numbered from the ones it has sent; the status they are answered with
  const send = async (texts) => {
    const r = await post("sync", [`${epoch} ${id} ${secret} ${log.length} ${sent}`, ...texts.map(escape)].join("\n"));
    if (r.status === 200) sent += texts.length;
    return r.status;
  };
  // the log from where the probe is, until a reply brings nothing more. `replies`, if given, gets
  // of each reply what its first row says of the rest of the log (`more`) and how many entries it had
  const read = async (replies) => {
    for (;;) {
      const r = await post("sync", `${epoch} ${id} ${secret} ${log.length} 0`);
      if (r.status !== 200) throw new Error(`the probe's sync was answered ${r.status} ${r.text}`);
      const [first, ...rows] = r.text.split("\n");
      replies?.push([first.split(" ")[2], rows.length]);
      for (const row of rows) log.push([Number(row.slice(0, row.indexOf(" "))), unescape(row.slice(row.indexOf(" ") + 1))]);
      if (rows.length === 0) return log;
    }
  };
  return { id: Number(id), epoch, read, send };
}

// ---- tabs ----
const checks = [], errors = [], violations = [], opened = [];
const check = (name, ok, detail) => { checks.push({ name, ok: !!ok, detail: ok ? undefined : detail }); };
let looks = 0, expectFailures = false;   // failures are expected only once the test has stopped the server
let browser, probe;

// What a tab shows, read from its DOM in one step. It runs in the page.
function LOOK() {
  // shown: not `display: none`, not `visibility: hidden`, not transparent (the element or what it is in)
  const shown = (e) => !!e && e.checkVisibility({ opacityProperty: true, visibilityProperty: true });
  const text = (sel) => { const e = document.querySelector(sel); return shown(e) ? e.textContent : null; };
  return {
    me: text("#me"), rule: text("#rule"), waiting: text("#waiting"), lost: text("#lost"), offline: text("#offline"),
    paused: text("#paused"), full: text("#full"), missed: text("#missed"),
    status: text("#status"), seen: Number(text("#seen")), pending: Number(text("#pending")),
    online: document.querySelector("#online")?.checked ?? null,
    clear: { text: text("#clear"), off: document.querySelector("#clear").disabled },
    // the controls: where each is in the page, and whether it is shown and is what a pointer at its middle hits
    controls: [...document.querySelectorAll("#app button, #app input")].map((e) => {
      const b = e.getBoundingClientRect();
      return { id: e.id, at: [Math.round(b.x + scrollX), Math.round(b.y + scrollY)], hit: shown(e) && e === document.elementFromPoint(b.x + b.width / 2, b.y + b.height / 2) };
    }),
    rows: [...document.querySelectorAll(".shifts tbody tr")].map((tr) => ({
      label: tr.querySelector("th").textContent,
      seats: [...tr.querySelectorAll(".seat")].filter(shown).map((s) => ({ text: s.textContent, taken: s.classList.contains("taken"), mine: s.classList.contains("mine") })),
      count: tr.querySelector(".count").textContent,
      buttons: [...tr.querySelectorAll("button")].map((b) => ({ id: b.id, text: b.textContent, off: b.disabled })),
    })),
  };
}

// Every sheet a tab shows, also between the looks: a MutationObserver keeps each distinct one.
function RECORD() {
  window.__sheets = [];
  const keep = () => {
    const sheet = JSON.stringify([...document.querySelectorAll(".shifts tbody tr")].map((tr) => [...tr.querySelectorAll(".seat.taken")].map((s) => s.textContent)));
    if (window.__sheets[window.__sheets.length - 1] !== sheet) window.__sheets.push(sheet);
  };
  new MutationObserver(keep).observe(document.querySelector("#app"), { subtree: true, childList: true, characterData: true });
  keep();
}

const says = (tab, sentence) => tab.page.evaluate((s) => document.querySelector("#me")?.textContent === s, sentence);
// A tab has joined when it says who it is; from then on the test knows its number.
async function joined(tab) {
  await until(`${tab.label} to join`, () => tab.page.evaluate(() => /^You are Visitor \d+\.$/.test(document.querySelector("#me")?.textContent ?? "")));
  Object.assign(tab, { id: Number((await tab.page.textContent("#me")).match(/\d+/)[0]), asked: null, sent: [] });
}

// A new tab in a browser context of its own. `hold`: its `join` request waits for this promise.
// `clock`: the page's clock is Playwright's, which the test can run forward. The window shows the
// whole app without scrolling: what a pointer would hit can be asked only inside the window (`LOOK`).
async function open(label, { hold, clock, width = 1280, height = 1400 } = {}) {
  const page = await (await browser.newContext({ viewport: { width, height } })).newPage();
  // the shift its last click asked for, what its clicks wrote, and the POST requests it made; where
  // its controls were, by the seats it showed; and whether its clock has run three minutes on (`wrong`)
  const tab = { label, page, id: null, asked: null, sent: [], posts: { join: 0, sync: 0, other: [] }, places: {}, stopped: false };
  opened.push(tab);
  // Errors: an uncaught exception, always; an error in the console, and a request of the page that
  // fails or is answered with an error, until the test stops the server. From then on the browser
  // may write about the requests that fail, so only the runtime's own console errors count.
  page.on("pageerror", (e) => errors.push(`${label} page error: ${e.message}`));
  page.on("console", (m) => { if (m.type() === "error" && (!expectFailures || m.text().includes("LeanUI"))) errors.push(`${label} console: ${m.text()}`); });
  page.on("requestfailed", (r) => { if (!expectFailures && r.url().startsWith(BASE)) errors.push(`${label} request failed: ${r.method()} ${r.url()}`); });
  page.on("response", (r) => { if (!expectFailures && r.url().startsWith(BASE) && r.status() >= 400) errors.push(`${label}: ${r.status()} for ${r.url()}`); });
  page.on("request", (r) => {
    if (r.method() !== "POST") return;
    const name = r.url().slice(BASE.length);
    if (name === "join" || name === "sync") tab.posts[name]++; else tab.posts.other.push(r.url());
  });
  await page.addInitScript(`window.__look = ${LOOK}`);
  if (clock) await page.clock.install();
  if (hold) await page.route("**/together/join", async (route) => { await hold; await route.continue(); });
  await page.goto(BASE);
  // the page sets it to its clock's time when the app has started: any value will do
  await until("the app to start", () => page.evaluate(() => window.__ready !== undefined));
  await page.evaluate(RECORD);
  // the looks read the DOM; that the sheet is painted at all is asked here, once for each tab
  if (!(await page.isVisible("#app .shifts"))) violations.push(`${label}: its sheet is not visible`);
  if (!hold) await joined(tab);
  return tab;
}

// What is wrong with what a tab shows; and the sheet it shows, as visitor numbers per shift.
function wrong(tab, v) {
  const out = [], sheet = [];
  const lost = v.me === SAYS.gone;
  if (!lost && v.me !== (tab.id === null ? SAYS.unjoined : `You are Visitor ${tab.id}.`)) out.push(`it says ${JSON.stringify(v.me)}, and is Visitor ${tab.id}`);
  // the program queues what a button sends only in a tab that has joined, with its log not lost and room in its queue
  const canSend = tab.id !== null && !lost && v.pending < QUEUE;
  if (v.rows.length !== SHIFTS.length) return { out: [`it shows ${v.rows.length} shifts`], sheet };
  v.rows.forEach((row, k) => {
    const [label, cap] = SHIFTS[k], who = [];
    for (const seat of row.seats.filter((s) => s.taken)) {
      const m = /^Visitor (\d+)( \(you\))?$/.exec(seat.text);
      if (!m) { out.push(`shift ${k}: a seat reads ${JSON.stringify(seat.text)}`); continue; }
      who.push(Number(m[1]));
      const own = Number(m[1]) === tab.id;
      if (!!m[2] !== own || seat.mine !== own) out.push(`shift ${k}: ${JSON.stringify(seat)} in the tab of Visitor ${tab.id}`);
    }
    sheet.push(who);
    if (row.label !== label) out.push(`shift ${k} is called ${JSON.stringify(row.label)}`);
    if (who.length > cap) out.push(`shift ${k} shows ${who.length} visitors on ${cap} seats`);
    if (row.count !== `${who.length} of ${cap}`) out.push(`shift ${k} counts ${JSON.stringify(row.count)} with ${who.length} of ${cap} taken`);
    const free = row.seats.slice(who.length);
    if (row.seats.slice(0, who.length).some((s) => !s.taken) || free.length !== Math.max(0, cap - who.length) || free.some((s) => s.taken || s.text !== "free"))
      out.push(`shift ${k}: its seats are ${JSON.stringify(row.seats)}`);
  });
  const all = sheet.flat(), seated = all.includes(tab.id);
  if (new Set(all).size !== all.length) out.push(`a visitor is in two seats: ${JSON.stringify(sheet)}`);
  // the two buttons of a shift: "Take a seat" ("Full" in a full shift), on only with a free seat, a
  // visitor without a seat and a tab that can send; "Leave", on only where the visitor holds a seat
  v.rows.forEach((row, k) => {
    const cap = SHIFTS[k][1], who = sheet[k];
    const want = [{ id: `take-${k}`, text: who.length < cap ? "Take a seat" : "Full", off: !(canSend && who.length < cap && !seated) },
      { id: `leave-${k}`, text: "Leave", off: !(canSend && who.includes(tab.id)) }];
    if (!same(row.buttons, want)) out.push(`shift ${k}: its buttons are ${JSON.stringify(row.buttons)}, not ${JSON.stringify(want)}`);
  });
  // "Clear the sheet": on only in a tab that can send and shows a seat that is taken
  if (!same(v.clear, { text: "Clear the sheet", off: !(canSend && all.length > 0) })) out.push(`its clear button is ${JSON.stringify(v.clear)}`);
  // every control is shown and is what a pointer at its middle would hit; and it is where it was
  // when the tab first showed these seats. Seats that wrap onto another line move what is below
  // them, and whether they wrap is the font's business; nothing else may move a control.
  const covered = v.controls.filter((c) => !c.hit).map((c) => c.id);
  if (covered.length > 0) out.push(`not shown, or covered: ${covered.join(", ")}`);
  const places = (tab.places[JSON.stringify(v.rows.map((row) => row.seats.map((s) => s.text)))] ??= {});
  for (const c of v.controls)
    if (!same((places[c.id] ??= c.at), c.at)) out.push(`${c.id} has moved: it is at ${c.at}, and was at ${places[c.id]} when the tab first showed these seats`);
  // the sentences: the rule and the last line always; the switch unless the log is lost; that it
  // has not joined, and what has become of its sheet, exactly in those states; offline exactly
  // while the switch is off; that it has stopped asking exactly when the scripted case has run
  // the tab's clock three minutes on without input (`stopped`: no tab on the real clock is that
  // long without input here), and only while the switch is on; that its queue is full exactly
  // when it is
  const sentences = {
    rule: SAYS.rule, status: SAYS.status(v.seen, v.pending, lost),
    online: lost ? null : !!v.online,
    waiting: tab.id === null ? SAYS.waiting : null,
    lost: lost ? SAYS.lost : null,
    offline: v.online === false ? SAYS.offline : null,
    paused: tab.stopped && v.online === true ? SAYS.paused : null,
    full: !lost && v.pending >= QUEUE ? SAYS.full(v.pending) : null,
    // the request that left its visitor without the seat: the tab's last click was a take, nothing
    // of the tab is unconfirmed, and its visitor holds no seat in that shift
    missed: tab.asked !== null && tab.id !== null && !lost && v.pending === 0 && !sheet[tab.asked].includes(tab.id) ? SAYS.missed(tab.asked) : null,
  };
  for (const [name, want] of Object.entries(sentences))
    if (v[name] !== want) out.push(`${name}: it shows ${JSON.stringify(v[name])}, not ${JSON.stringify(want)} (it last asked for ${tab.asked}, and has ${v.pending} unconfirmed)`);
  return { out, sheet };
}

// Look at a tab: everything it shows is checked, every time.
function judge(tab, v, when) {
  looks++;
  const { out, sheet } = wrong(tab, v);
  for (const what of out) violations.push(`${tab.label}, ${when}: ${what}`);
  return { ...v, sheet };
}
const see = async (tab, when) => judge(tab, await tab.page.evaluate(() => window.__look()), when);

// What the test knows of a click: what it wrote, and the shift its tab last asked for.
function note(tab, id) {
  tab.sent.push(written(id));
  tab.asked = id.startsWith("take-") ? Number(id.slice(5)) : null;
}

// Click a button of the tab and look at the tab, in one step in the page: the click is queued and
// shows at once. `pick` chooses among the enabled buttons that match; nothing enabled, no click.
async function click(tab, selector, pick = 0) {
  const done = await tab.page.evaluate(([selector, pick]) => {
    const buttons = [...document.querySelectorAll(selector)].filter((b) => !b.disabled);
    if (buttons.length === 0) return null;
    const button = buttons[pick % buttons.length], before = Number(document.querySelector("#pending").textContent);
    button.click();
    return { id: button.id, before, v: window.__look() };
  }, [selector, pick]);
  if (!done) return null;
  note(tab, done.id);
  const v = judge(tab, done.v, `right after its click on ${done.id}`);
  const shown = done.id === "clear" ? v.sheet.flat().length === 0
    : tab.asked === null ? !v.sheet.flat().includes(tab.id) : v.sheet[tab.asked].includes(tab.id);
  if (v.pending !== done.before + 1 || !shown)
    violations.push(`${tab.label}: a click on ${done.id} left ${v.pending} unconfirmed after ${done.before}, and the sheet ${JSON.stringify(v.sheet)}`);
  return { id: done.id, ...v };
}

// Click a control with the pointer, once or twice in a row at the same place, and look at the tab.
// Playwright scrolls the control into view and waits until it is visible, enabled and what the
// pointer hits. The second click of a double click must do nothing (a take, a leave or a clear
// has disabled its button) or undo the first (the switch): the test notes one click.
async function point(tab, id, twice = false) {
  await tab.page[twice ? "dblclick" : "click"](`#${id}`);
  if (id !== "online" && id !== "resume") note(tab, id);
  return see(tab, `after a ${twice ? "double " : ""}click on ${id} with the pointer`);
}

// Hold the tab's `sync` requests from now on: each waits until it is let through, or until all are.
async function hold(tab) {
  const waiting = [], held = { arrived: 0, released: false };
  await tab.page.route("**/together/sync", async (route) => {
    held.arrived++;
    if (!held.released) await new Promise((go) => waiting.push(go));
    await route.continue().catch(() => {});   // the tab may be closed by then
  });
  held.pass = () => waiting.shift()();
  held.release = () => { held.released = true; waiting.splice(0).forEach((go) => go()); };
  return held;
}

// The tab's offline switch, set in the page.
const setOnline = (tab, on) => tab.page.evaluate((on) => { const box = document.querySelector("#online"); if (box.checked !== on) box.click(); }, on);

// Wait until every one of the tabs is online, has read the whole log and has nothing unconfirmed.
async function settled(tabs, when) {
  for (const deadline = Date.now() + 60000; ; await sleep(50)) {
    const length = (await probe.read()).length;
    const views = [];
    for (const tab of tabs) views.push(await see(tab, when));
    if (views.every((v) => v.online && v.pending === 0 && v.seen === length) && (await probe.read()).length === length)
      return { log: (await probe.read()).slice(), views };
    if (Date.now() > deadline)
      throw new Error(`${when}: the tabs did not catch up with a log of ${length}: ${JSON.stringify(views.map((v) => [v.me, v.online, v.seen, v.pending]))}`);
  }
}

// Then they show the same sheet: the replay of the log. And the log holds each tab's clicks, once
// and in order.
let checkpoints = 0;
async function checkpoint(when, tabs) {
  const { log, views } = await settled(tabs, when);
  const sheet = replay(log);
  checkpoints++;
  check(`${when}: every tab that is online, has read the whole log and has nothing unconfirmed shows the same sheet, the replay of the log`,
    views.every((v) => same(v.sheet, sheet)), { log: log.length, sheet, tabs: views.map((v) => v.sheet) });
  check(`${when}: the log holds each tab's clicks, once and in order`,
    tabs.every((tab) => same(log.filter(([who]) => who === tab.id).map(([, text]) => text), tab.sent)),
    tabs.map((tab) => [tab.label, tab.sent.length, log.filter(([who]) => who === tab.id).length]));
  return sheet;
}

let failure = null;
const results = { engine: null, seed: SEED };
try {
  await startServer();
  browser = await pw[engine].launch({ headless: true });
  results.engine = `${engine} ${browser.version()}`;
  probe = await newProbe();

  // ---- three tabs, three visitors, an empty sheet ----
  const A = await open("A"), B = await open("B"), C = await open("C");
  const tabs = [A, B, C];
  check("three tabs are three visitors", new Set([probe.id, A.id, B.id, C.id]).size === 4, [probe.id, A.id, B.id, C.id]);
  let sheet = await checkpoint("at the start", tabs);
  check("the sheet starts empty", sheet.flat().length === 0, sheet);

  // ---- what no button sends: a visitor asks for a seat in a shift that does not exist, for a
  // seat, and for a second one. It holds the one in the middle, on every tab ----
  check("the room takes the three requests", (await probe.send(["t 9", "t 1", "t 2"])) === 200);
  sheet = await checkpoint("a visitor asked for three seats", tabs);
  check("it holds the first one that exists, and no other", same(sheet, [[], [probe.id], [], []]), sheet);

  // ---- a take shows in the other tabs, after the seat that was taken before it. A double-clicks
  // "Take a seat" with the pointer: it holds the seat, and the log has one take of it ----
  await point(A, "take-1", true);
  sheet = await checkpoint("A took a seat, with a double click", tabs);
  check("A's seat is on every tab, behind the one taken before it", same(sheet, [[], [probe.id, A.id], [], []]), sheet);
  await probe.send(["l"]);
  sheet = await checkpoint("the visitor left its seat", tabs);
  check("only A's seat is left", same(sheet, [[], [A.id], [], []]), sheet);

  // ---- the offline switch. A double click with the pointer leaves the tab online with nothing to
  // send. Switched off with the keyboard, it keeps the focus when the sentence appears. B's change
  // then waits in B, B reads nothing, and the change is sent when B is back. Meanwhile A
  // double-clicks "Leave": it holds no seat, and the log has one leave of it ----
  const twice = await point(B, "online", true);
  check("a double click on the switch leaves the tab online, and nothing waits in it", twice.online === true && twice.pending === 0, [twice.online, twice.pending]);
  await B.page.focus("#online");
  await B.page.keyboard.press("Space");
  const before = await see(B, "switched offline with the keyboard");
  check("switched off with the keyboard, the tab says that it is offline, and the switch has kept the focus",
    before.offline !== null && await B.page.evaluate(() => document.activeElement?.id === "online"), before.offline);
  await click(B, "#take-2");
  await point(A, "leave-1", true);
  sheet = await checkpoint("A left, with a double click, while B was offline", [A, C]);
  check("neither A's old seat nor B's unsent one is on the tabs that are online", sheet.flat().length === 0, sheet);
  const offline = await see(B, "offline");
  check("offline, B shows its own seat and one unconfirmed change, and has read nothing since: it still shows the seat A left",
    offline.pending === 1 && same(offline.sheet, [[], [A.id], [B.id], []]) && offline.seen === before.seen,
    { ...offline, rows: undefined, before: before.seen });
  await point(B, "online");
  sheet = await checkpoint("B is back online", tabs);
  check("B's seat reached every tab", same(sheet, [[], [], [B.id], []]), sheet);

  // ---- the last seat: A and C both ask for the Door's one seat before either request is in the log ----
  await setOnline(A, false); await setOnline(C, false);
  const asked = [await click(A, "#take-0"), await click(C, "#take-0")];
  check("each of the two shows itself in the seat it asked for", same(asked.map((v) => v?.sheet[0]), [[A.id], [C.id]]), asked.map((v) => v?.sheet));
  await setOnline(A, true); await setOnline(C, true);
  sheet = await checkpoint("A and C asked for the last seat of a shift", tabs);
  const winner = [A, C].find((t) => t.id === sheet[0][0]), loser = winner === A ? C : A;
  if (!winner) throw new Error(`neither A nor C holds the seat both asked for: ${JSON.stringify(sheet)}`);
  check("exactly one of them holds it", sheet[0].length === 1 && sheet.flat().length === 2, sheet);
  const [won, lost] = [await see(winner, "holds the last seat"), await see(loser, "did not get the last seat")];
  check("the other one is told that its request left it without the seat, and the one who holds it is not",
    lost.missed === SAYS.missed(0) && won.missed === null, [lost.missed, won.missed]);
  await click(loser, "#take-3");
  sheet = await checkpoint("the one without the seat took another", tabs);
  check("and is no longer told so", (await see(loser, "took another seat")).missed === null && sheet[3][0] === loser.id, sheet);

  // ---- a clear empties every tab's sheet, and the two who had asked for their seats are told. B
  // double-clicks "Clear the sheet" with the pointer: the log has one clear of it ----
  await point(B, "clear", true);
  sheet = await checkpoint("B cleared the sheet, with a double click", tabs);
  const cleared = [await see(winner, "after the clear"), await see(loser, "after the clear"), await see(B, "after its clear")];
  check("a clear empties every tab's sheet", sheet.flat().length === 0 && cleared.every((v) => v.sheet.flat().length === 0), sheet);
  check("the tabs whose last click asked for a seat say that they do not hold it; the tab that cleared says nothing",
    same(cleared.map((v) => v.missed), [SAYS.missed(0), SAYS.missed(3), null]), cleared.map((v) => v.missed));

  // ---- a request is not called missed while it is unconfirmed. C's requests are held. A takes the
  // Door; C, which has not read that, asks for the Door too. C's request from before its click is
  // let through: its reply brings A's seat, and C's own request, sent at once, is held ----
  const held = await hold(C);
  await until("C's next request", () => held.arrived === 1);
  await click(A, "#take-0");
  await checkpoint("A took the last seat while C's requests were held", [A, B]);
  const unread = await click(C, "#take-0"), length = (await probe.read()).length;
  held.pass();
  let unconfirmed;
  await until("C to read the log up to A's seat", async () => (unconfirmed = await see(C, "its request is unconfirmed")).seen === length);
  check("a tab that asked for a seat another tab had taken shows that tab in it, counts its request as unconfirmed, and is not told that it missed the seat yet",
    same(unread?.sheet[0], [C.id]) && same(unconfirmed.sheet[0], [A.id]) && unconfirmed.pending === 1 && unconfirmed.missed === null,
    { before: unread?.sheet, sheet: unconfirmed.sheet, pending: unconfirmed.pending, missed: unconfirmed.missed });
  held.release();
  await checkpoint("C's request reached the log", tabs);
  check("once the request is confirmed, it is told", (await see(C, "its request is confirmed")).missed === SAYS.missed(0));

  // ---- seeded random clicks; A's and B's offline switches flap at different paces ----
  let state = SEED >>> 0;
  const random = (n) => {
    state = (state + 0x6D2B79F5) >>> 0;
    let t = state; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) % n;
  };
  const count = { clicks: 0, clears: 0, whileOffline: 0, told: 0, checkpoints: 0, seatsAtCheckpoints: 0 };
  for (let i = 0; i < CLICKS; i++) {
    if (i % 37 === 5) await setOnline(A, false);
    if (i % 37 === 20) await setOnline(A, true);
    if (i % 53 === 11) await setOnline(B, false);
    if (i % 53 === 40) await setOnline(B, true);
    const tab = tabs[random(3)];
    const v = await click(tab, random(30) === 0 ? "#clear" : ".shifts button", random(1000));
    if (v) {
      count.clicks++;
      if (v.id === "clear") count.clears++;
      if (!v.online) count.whileOffline++;
    }
    if (random(3) === 0) await sleep(random(80));
    for (const t of tabs) if ((await see(t, `after ${i + 1} random clicks`)).missed !== null) count.told++;
    if (i % 60 === 59 || i === CLICKS - 1) {
      await setOnline(A, true); await setOnline(B, true);
      sheet = await checkpoint(`after ${i + 1} random clicks`, tabs);
      count.checkpoints++; count.seatsAtCheckpoints += sheet.flat().length;
    }
  }
  // which clicks fall while a switch is off follows from the seed. How many are clears (a tab can
  // clear only a sheet that shows a seat), how often a tab was told that it had missed a seat, and
  // what the checkpoints saw, also from the timing: those are reported, not required
  check("of the random clicks, some fell while their tab was switched offline", count.clicks > CLICKS / 2 && count.whileOffline > 0, count);
  results.random = count;

  // ---- a fourth tab joins at the end, replays the whole log from the start, and shows the same
  // sheet. First A and B take seats in two shifts, if they hold none: whatever the random clicks
  // left, each of the two shifts has a free seat for them, or two seats are held already ----
  if (!sheet.flat().includes(A.id)) await click(A, "#take-1");
  if (!sheet.flat().includes(B.id)) await click(B, "#take-2");
  sheet = await checkpoint("before the fourth tab", tabs);
  check("there is something to show: two seats are held", sheet.flat().length >= 2, sheet);
  const D = await open("D");
  tabs.push(D);
  check("the fourth tab joined at the end, read the whole log from the start, and shows the same sheet as the three",
    same(await checkpoint("with a fourth tab", tabs), sheet) && (await see(D, "caught up")).seen === (await probe.read()).length, sheet);

  // ---- a tab in a narrow window (360 px: the page's narrow layout), whose `join` is held. Before
  // it has joined it says so, and every button is off. When it joins, no control moves: its first
  // `sync` request is held too, so it still shows the empty sheet it showed before. Then it reads
  // the log and takes a seat with the pointer ----
  let release;
  const E = await open("E", { hold: new Promise((r) => (release = r)), width: 360, height: 2400 });
  const waiting = await see(E, "not joined yet");
  check("a tab that has not joined yet says so, and every button is off",
    waiting.me === SAYS.unjoined && waiting.waiting === SAYS.waiting && waiting.clear.off && waiting.rows.every((r) => r.buttons.every((b) => b.off)),
    [waiting.me, waiting.waiting]);
  const first = await hold(E);
  release();
  await joined(E);
  const entered = await see(E, "joined, with its first request held");
  check("when the tab joins it says who it is, and no control moves",
    entered.seen === 0 && entered.waiting === null && same(entered.controls.map((c) => [c.id, c.at]), waiting.controls.map((c) => [c.id, c.at])),
    { before: waiting.controls, after: entered.controls });
  first.release();
  tabs.push(E);
  await checkpoint("the tab in the narrow window joined", tabs);
  await point(E, await E.page.evaluate(() => document.querySelector("[id^=take-]:not(:disabled)").id));
  sheet = await checkpoint("the tab in the narrow window took a seat with the pointer", tabs);
  check("it holds the seat it pointed at", sheet[E.asked].includes(E.id), sheet);

  // ---- the queue of unconfirmed changes is bounded: offline, E clicks until nothing is enabled ----
  await setOnline(E, false);
  const queued = await E.page.evaluate(() => {
    const ids = [];
    for (let b; ids.length < 600 && (b = document.querySelector(".shifts button:not(:disabled)")); b.click()) ids.push(b.id);
    return ids;
  });
  for (const id of queued) note(E, id);
  const full = await see(E, "its queue is full");
  check("offline, a tab queues 500 changes, then says that it takes no more, and every button is off",
    queued.length === QUEUE && full.pending === QUEUE && full.full !== null && full.clear.off && full.rows.every((r) => r.buttons.every((b) => b.off)),
    { queued: queued.length, pending: full.pending, full: full.full });
  await setOnline(E, true);
  await checkpoint("the tab with the full queue is back online", tabs);
  check("and back online, all 500 are confirmed: the log holds them after the take it made before",
    (await see(E, "back online")).full === null && (await probe.read()).filter(([who]) => who === E.id).length === 1 + QUEUE);

  // ---- three minutes without input: the tab stops asking and says so. The page's clock is
  // Playwright's, run forward here. It also runs on by itself (seen in Chromium), so the looks are
  // well before and well after the three minutes. First F asks for a seat and B clears the sheet:
  // from then on F is told that it holds no seat there, whatever it does below ----
  const F = await open("F", { clock: true });
  tabs.push(F);
  await click(F, "[id^=take-]");
  await point(B, "clear");
  await checkpoint("B cleared the sheet after F had asked for a seat", tabs);
  await F.page.clock.runFor(150000);
  const awake = await see(F, "150 s without input");
  await F.page.clock.runFor(40000);
  F.stopped = true;
  const paused = await see(F, "190 s without input");
  let asks = F.posts.sync;
  await F.page.clock.runFor(10000);
  check("after three minutes without input a tab says that it has stopped asking, and asks nothing in the next ten seconds",
    awake.paused === null && paused.paused === SAYS.paused && F.posts.sync === asks,
    { awake: awake.paused, paused: paused.paused, asked: F.posts.sync - asks });
  // one click on its switch does not make it ask: the tab is offline then, and says that
  await setOnline(F, false);
  F.stopped = false;
  const dark = await see(F, "stopped, then switched off");
  await F.page.clock.runFor(190000);
  const still = await see(F, "switched off for 190 s");
  check("one click on the switch of a tab that has stopped asking takes it offline: it says that, and asks nothing, also three minutes later",
    dark.offline !== null && dark.paused === null && still.paused === null && F.posts.sync === asks,
    { offline: dark.offline, paused: [dark.paused, still.paused], asked: F.posts.sync - asks });
  // switched back on it asks again; three minutes later it has stopped again, and "Resume" makes it ask
  await setOnline(F, true);
  await until("the tab that is switched back on to ask", () => F.posts.sync > asks);
  await F.page.clock.runFor(190000);
  F.stopped = true;
  const again = await see(F, "190 s without input, again");
  asks = F.posts.sync;
  F.stopped = false;
  const resumed = await point(F, "resume");
  await until("the resumed tab to ask", () => F.posts.sync > asks);
  check("switched back on, the tab asks again and stops again three minutes later; a click on Resume makes it ask, and it no longer says that it has stopped",
    again.paused === SAYS.paused && resumed.paused === null, [again.paused, resumed.paused]);

  // ---- every sheet any tab showed, also between the looks ----
  let shown = 0;
  for (const tab of tabs) {
    const sheets = (await tab.page.evaluate(() => window.__sheets)).map((s) => JSON.parse(s).map((names) => names.map((n) => Number(n.match(/\d+/)[0]))));
    shown += sheets.length;
    const bad = sheets.filter((s) => s.some((who, k) => who.length > SHIFTS[k][1]) || new Set(s.flat()).size !== s.flat().length);
    check(`${tab.label}: none of the ${sheets.length} different sheets it showed has a shift over its seats or a visitor in two seats`, bad.length === 0, bad.slice(0, 3));
  }
  results.sheetsShown = shown;

  // ---- what the page says is known: every link into the repository leads to a file that is there
  // and that declares, or at least holds, every name quoted with the link ----
  const REPO = "https://github.com/FawadHa1der/leanui/blob/main/";
  const cited = await A.page.$$eval("#known a", (links) => links.map((a) => ({ href: a.href, names: [...a.querySelectorAll("code")].map((c) => c.textContent) })));
  const stale = cited.filter(({ href, names }) => {
    const file = path.join(ROOT, href.slice(REPO.length));
    if (!href.startsWith(REPO) || !fs.existsSync(file)) return true;
    const source = fs.readFileSync(file, "utf8");
    return !names.every((name) => new RegExp(file.endsWith(".lean") ? `\\b(theorem|def|structure)\\s+([\\w.]+\\.)?${name.split(".").at(-1)}\\b` : `\\b${name}\\b`).test(source));
  });
  const unbacked = await A.page.$$eval("#known li, #known p", (items) => items.filter((e) => !e.querySelector("a")).map((e) => e.textContent.trim().slice(0, 60)));
  check("the page's panel: every link leads to a file of the repository that has the names quoted, and every paragraph and item has a link", cited.length > 10 && stale.length === 0 && unbacked.length === 0, { stale, unbacked });
  check("the page links back to the site and to its source", await A.page.evaluate((repo) =>
    document.querySelector("a.brand")?.getAttribute("href") === "/" && !!document.querySelector(`nav a[href="${repo}examples/Together.lean"]`), REPO));

  check("every tab asked `join` once, then `sync`, and nothing else", opened.every((t) => t.posts.join === 1 && t.posts.sync > 0 && t.posts.other.length === 0), opened.map((t) => t.posts));
  check("before the server was stopped: no console error, no page error, and no request of the page that failed or was answered with an error", errors.length === 0, errors.slice(0, 5));
  results.requests = { join: opened.length, sync: opened.reduce((n, t) => n + t.posts.sync, 0) };
  results.log = (await probe.read()).length;

  // ---- the server is restarted: its log is gone, and every tab says so at its next request (all
  // of them are asking) ----
  expectFailures = true;
  await stopServer();
  await startServer();
  for (const tab of tabs) await until(`${tab.label} to say that its sheet is gone`, () => says(tab, SAYS.gone));
  const gone = [];
  for (const tab of tabs) gone.push(await see(tab, "after the server was restarted"));
  check("after a restart of the server every tab, all of which are asking, says that its sheet is gone and what to do, has no switch, and every button is off",
    gone.every((v) => v.me === SAYS.gone && v.lost === SAYS.lost && v.online === null && v.clear.off && v.rows.every((r) => r.buttons.every((b) => b.off))), gone.map((v) => [v.me, v.lost]));
  const fresh = await newProbe();
  check("the new server's log is empty: nothing of the old tabs reached it", fresh.epoch !== probe.epoch && (await fresh.read()).length === 0);
  // a reload joins the new sheet, as the sentence says
  await A.page.reload();
  await joined(A);
  const reloaded = await see(A, "reloaded");
  check("a reload joins the new, empty sheet as a new visitor", reloaded.sheet.flat().length === 0 && A.id !== fresh.id && reloaded.online === true, reloaded.me);

  // ---- the limits the page and docs/DEPLOY.md name, which are the room's defaults
  // (LeanUI.Sync.Limits). A log takes 10,000 entries, and a reply carries 500 of them: the full log
  // is read in 20 replies, of which all but the last say that the log goes on. The next entry is
  // refused and starts the sheet over, and the tab that had joined it says that it is gone. A
  // sheet has 1,000 visitors: the join after them starts a new one ----
  const filled = [], replies = [];
  for (let i = 0; i < 50; i++) filled.push(await fresh.send(Array(200).fill("l")));
  await fresh.read(replies);
  check("a full log is read in 20 replies of 500 entries, of which all but the last say that the log goes on, and one more that brings nothing",
    same(replies, [...Array(19).fill(["1", 500]), ["0", 500], ["0", 0]]), [replies.length, ...replies.slice(0, 2), ...replies.slice(-2)]);
  filled.push(await fresh.send(["l"]));
  await until("the reloaded tab to say that its sheet is gone", () => says(A, SAYS.gone));
  check("a log takes 10,000 entries; the next one is answered 409 and starts the sheet over, and the tab says that its sheet is gone",
    same(filled, [...Array(50).fill(200), 409]), filled);
  const visitors = [];
  for (let i = 0; i < 1001; i++) visitors.push((await post("join", "")).text.split(" "));
  check("a sheet has 1,000 visitors: the join after the 1,000th is the first visitor of a new sheet",
    visitors[999][0] === "1000" && visitors[999][2] === visitors[0][2] && visitors[1000][0] === "1" && visitors[1000][2] !== visitors[0][2],
    [0, 999, 1000].map((i) => [visitors[i][0], visitors[i][2]]));
  check("after the restart: no page error, and no error of the runtime's own in the console", errors.length === 0, errors.slice(0, 5));

  check(`every look at a tab (${looks}): a valid sheet, the tab's own seat marked, every button and every sentence that depends on the tab's state as the sheet it shows requires, and every control shown, under the pointer and in its place`,
    violations.length === 0, violations.slice(0, 8));
  Object.assign(results, { looks, checkpoints });
} catch (e) {
  failure = e;
} finally {
  await browser?.close();
  await stopServer();
}

const failed = checks.filter((c) => !c.ok);
const ok = !failure && failed.length === 0;
console.log(JSON.stringify({ ...results, serversKilled: killed, passed: checks.length - failed.length, failed, violations: violations.slice(0, 8), errors: errors.slice(0, 8), threw: failure?.stack }, null, 1));
console.log(ok ? "PASS" : "FAIL");
process.exit(ok ? 0 : 1);
