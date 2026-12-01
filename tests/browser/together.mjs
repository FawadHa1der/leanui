// The shared sheet at /together/ (examples/Together.lean, mounted by examples/SiteServer.lean) in a
// real browser: tabs in separate browser contexts against a leanui-site that this test starts on
// port 5381, restarts once, and stops (by its PID).
//   tools/build-app.sh TogetherApp together && lake build leanui-site
//   node tests/browser/together.mjs [chromium|firefox] [--seed N] [--clicks N]
// Run it under the host browser lock.
//
// Every time the test looks at a tab it reads the whole sheet from the DOM and checks it (`wrong`):
// no shift over its seats, nobody in two seats, the tab's own seat marked, every button and every
// sentence as the sheet the tab shows and the tab's own clicks require. A click and the look after it
// are one step in the page, so what a click changes is seen before any reply can arrive.
//
// The test is also a visitor of the room (`probe`): it reads the whole log, so it knows when a tab
// has read all of it, and it replays the log with the sheet's rules written a second time, here in
// JavaScript (`replay`). Whenever every tab is online, has read the whole log and has nothing
// unconfirmed, every tab must show that replay, and the log must hold each tab's clicks once and in
// order (`checkpoint`). Once the test's visitor sends what no button of the page sends: a second take.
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
const LOST = "This sheet is gone: the server has started a new one, because it was restarted or the sheet reached one of its limits. Reload this page to join the new one.";
const missedSentence = (k) => `You asked for a seat in “${SHIFTS[k][0]}” and do not hold one there: when your request reached the log the shift was full or you already held a seat, or the sheet was cleared after it.`;

// ---- the server ----
let server;
async function startServer() {
  server = spawn(path.join(ROOT, ".lake/build/bin/leanui-site"), ["--port", String(PORT), "--quiet"], { cwd: ROOT, stdio: ["ignore", "ignore", "inherit"] });
  // ready when it answers (its stdout is block-buffered in a pipe, so no banner to wait for)
  for (let i = 0; ; i++) {
    try { if ((await fetch(BASE)).ok) return; } catch {}
    if (i > 200 || server.exitCode !== null) throw new Error("leanui-site did not start");
    await sleep(100);
  }
}
async function stopServer() {
  if (!server || server.exitCode !== null || server.signalCode !== null) return;
  const gone = new Promise((r) => server.once("exit", r));
  server.kill("SIGTERM");
  await gone;
}
process.on("exit", () => { try { server?.kill("SIGKILL"); } catch {} });

// ---- the test's own visitor: it reads the log, and sends the messages it is told to ----
async function post(url, body) {
  const r = await fetch(BASE + url, { method: "POST", body });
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
  // its next messages, numbered from the ones it has sent
  const send = async (...texts) => {
    const r = await post("sync", [`${epoch} ${id} ${secret} ${log.length} ${sent}`, ...texts.map(escape)].join("\n"));
    if (r.status !== 200) throw new Error(`the probe's messages were answered ${r.status} ${r.text}`);
    sent += texts.length;
  };
  // the log from where the probe is, until a reply brings nothing more
  const read = async () => {
    for (;;) {
      const r = await post("sync", `${epoch} ${id} ${secret} ${log.length} 0`);
      if (r.status !== 200) throw new Error(`the probe's sync was answered ${r.status} ${r.text}`);
      const rows = r.text.split("\n").slice(1);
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
  const text = (sel) => document.querySelector(sel)?.textContent ?? null;
  return {
    me: text("#me"), offline: text("#offline"), paused: text("#paused"), full: text("#full"), missed: text("#missed"),
    hint: text("#seated") !== null,
    online: document.querySelector("#online")?.checked ?? null,
    clearOff: document.querySelector("#clear").disabled,
    seen: Number(text("#seen")), pending: Number(text("#pending")),
    rows: [...document.querySelectorAll(".shifts tbody tr")].map((tr) => ({
      label: tr.querySelector("th").textContent,
      seats: [...tr.querySelectorAll(".seat")].map((s) => ({ text: s.textContent, taken: s.classList.contains("taken"), mine: s.classList.contains("mine") })),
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

const joined = (page) => until("a tab to join", () => page.evaluate(() => /^You are Visitor \d+\.$/.test(document.querySelector("#me")?.textContent ?? "")));

// A new tab in a browser context of its own. `hold`: its `join` request waits for this promise.
// `clock`: the page's clock is Playwright's, which the test can run forward.
async function open(label, { hold, clock } = {}) {
  const page = await (await browser.newContext()).newPage();
  // the shift its last click asked for, what its clicks wrote, and the POST requests it made
  const tab = { label, page, id: null, asked: null, sent: [], posts: { join: 0, sync: 0, other: [] } };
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
  if (!hold) { await joined(page); tab.id = Number((await page.textContent("#me")).match(/\d+/)[0]); }
  return tab;
}

// What is wrong with what a tab shows; and the sheet it shows, as visitor numbers per shift.
function wrong(tab, v) {
  const out = [], sheet = [];
  const lost = v.me === LOST, me = /^You are Visitor (\d+)\.$/.exec(v.me);
  if (!lost && (me ? Number(me[1]) : null) !== tab.id) out.push(`it says ${JSON.stringify(v.me)}, and is Visitor ${tab.id}`);
  // the program queues what a button sends only in a tab that has joined, with its log not lost and room in its queue
  const canSend = tab.id !== null && !lost && v.full === null;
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
  // one button per shift: "Leave" where the visitor holds a seat, enabled if the tab can send; else
  // "Take a seat", enabled only with a free seat, a visitor without a seat and a tab that can send
  v.rows.forEach((row, k) => {
    const cap = SHIFTS[k][1], who = sheet[k];
    const want = who.includes(tab.id)
      ? { id: `leave-${k}`, text: "Leave", off: !canSend }
      : { id: `take-${k}`, text: who.length < cap ? "Take a seat" : "Full", off: !(canSend && who.length < cap && !seated) };
    if (!same(row.buttons, [want])) out.push(`shift ${k}: its button is ${JSON.stringify(row.buttons)}, not ${JSON.stringify(want)}`);
  });
  if (v.clearOff !== !canSend) out.push(`"Clear the sheet" is ${v.clearOff ? "off" : "on"}`);
  if (v.hint !== (canSend && seated)) out.push(`the hint about holding a seat is ${v.hint ? "there" : "missing"}`);
  // the sentences: offline exactly while the switch is off, and no switch once the log is lost
  if (lost ? v.online !== null || v.offline !== null || v.full !== null || v.paused !== null : (v.offline !== null) !== (v.online === false))
    out.push(`the switch is ${v.online}, and it says ${JSON.stringify([v.offline, v.full, v.paused])}`);
  if (v.full !== null && v.full !== `This tab holds ${v.pending} changes that are not confirmed yet, and takes no more until some are.`) out.push(`it says ${JSON.stringify(v.full)}`);
  // the request that left its visitor without the seat: the tab's last click was a take, nothing
  // of the tab is unconfirmed, and its visitor holds no seat in that shift
  const missed = tab.asked !== null && tab.id !== null && !lost && v.pending === 0 && !sheet[tab.asked].includes(tab.id);
  if (v.missed !== (missed ? missedSentence(tab.asked) : null)) out.push(`after asking for ${tab.asked}, with ${v.pending} unconfirmed, it says ${JSON.stringify(v.missed)}`);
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

// Click a button of the tab and look at the tab, in one step in the page: the click is queued and
// shows at once. `pick` chooses among the enabled buttons that match; nothing enabled, no click.
async function click(tab, selector, pick = 0) {
  const done = await tab.page.evaluate(([selector, pick]) => {
    const buttons = [...document.querySelectorAll(selector)].filter((b) => !b.disabled);
    if (buttons.length === 0) return null;
    // the id is read before the click: the app may make this very element the shift's other button
    const button = buttons[pick % buttons.length], id = button.id, before = Number(document.querySelector("#pending").textContent);
    button.click();
    return { id, before, v: window.__look() };
  }, [selector, pick]);
  if (!done) return null;
  tab.sent.push(written(done.id));
  tab.asked = done.id.startsWith("take-") ? Number(done.id.slice(5)) : null;
  const v = judge(tab, done.v, `right after its click on ${done.id}`);
  const shown = done.id === "clear" ? v.sheet.flat().length === 0
    : tab.asked === null ? !v.sheet.flat().includes(tab.id) : v.sheet[tab.asked].includes(tab.id);
  if (v.pending !== done.before + 1 || !shown)
    violations.push(`${tab.label}: a click on ${done.id} left ${v.pending} unconfirmed after ${done.before}, and the sheet ${JSON.stringify(v.sheet)}`);
  return { id: done.id, ...v };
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

// The tab's offline switch.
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
async function checkpoint(when, tabs) {
  const { log, views } = await settled(tabs, when);
  const sheet = replay(log);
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

  // ---- what no button sends: a visitor asks for a seat, for a second one, and for one in a shift
  // that does not exist. It holds the first one, on every tab ----
  await probe.send("t 1", "t 2", "t 9");
  sheet = await checkpoint("a visitor asked for three seats", tabs);
  check("it holds the first of them, and no other", same(sheet, [[], [probe.id], [], []]), sheet);

  // ---- a take shows in the other tabs, after the seat that was taken before it ----
  await click(A, "#take-1");
  sheet = await checkpoint("A took a seat", tabs);
  check("A's seat is on every tab, behind the one taken before it", same(sheet, [[], [probe.id, A.id], [], []]), sheet);
  await probe.send("l");
  sheet = await checkpoint("the visitor left its seat", tabs);
  check("only A's seat is left", same(sheet, [[], [A.id], [], []]), sheet);

  // ---- the offline switch: B's change waits in B, B reads nothing, and the change is sent when B is back ----
  await B.page.evaluate(() => { document.querySelector("#online").__kept = document.querySelector(".shifts").__kept = true; });
  await setOnline(B, false);
  const before = await see(B, "switched offline");
  check("the sentence that appears above them leaves the switch and the table the elements they were (a control keeps the focus)",
    await B.page.evaluate(() => document.querySelector("#online").__kept === true && document.querySelector(".shifts").__kept === true));
  await click(B, "#take-2");
  await click(A, "#leave-1");
  sheet = await checkpoint("A left while B was offline", [A, C]);
  check("neither A's old seat nor B's unsent one is on the tabs that are online", sheet.flat().length === 0, sheet);
  const offline = await see(B, "offline");
  check("offline, B says so, shows its own seat and one unconfirmed change, and has read nothing since: it still shows the seat A left",
    offline.offline !== null && offline.pending === 1 && same(offline.sheet, [[], [A.id], [B.id], []]) && offline.seen === before.seen,
    { ...offline, rows: undefined, before: before.seen });
  await setOnline(B, true);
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
    lost.missed === missedSentence(0) && won.missed === null, [lost.missed, won.missed]);
  await click(loser, "#take-3");
  sheet = await checkpoint("the one without the seat took another", tabs);
  check("and is no longer told so", (await see(loser, "took another seat")).missed === null && sheet[3][0] === loser.id, sheet);

  // ---- a clear empties every tab's sheet; the two who had asked for their seats are told ----
  await click(B, "#clear");
  sheet = await checkpoint("B cleared the sheet", tabs);
  const cleared = [await see(winner, "after the clear"), await see(loser, "after the clear"), await see(B, "after its clear")];
  check("a clear empties every tab's sheet", sheet.flat().length === 0 && cleared.every((v) => v.sheet.flat().length === 0), sheet);
  check("the tabs whose last click asked for a seat say that they do not hold it; the tab that cleared says nothing",
    same(cleared.map((v) => v.missed), [missedSentence(0), missedSentence(3), null]), cleared.map((v) => v.missed));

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
  check("once the request is confirmed, it is told", (await see(C, "its request is confirmed")).missed === missedSentence(0));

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
  // which clicks fall while a switch is off, and which are clears, follows from the seed; how often a
  // tab was told that it had missed a seat, and what the checkpoints saw, also from the timing
  check("of the random clicks, some fell while their tab was switched offline, and some were clears",
    count.clicks > CLICKS / 2 && count.whileOffline > 0 && count.clears > 0, count);
  results.random = count;

  // ---- a fourth tab joins at the end, replays the whole log from the start, and shows the same sheet ----
  for (const tab of [A, B]) if (!sheet.flat().includes(tab.id)) await click(tab, ".shifts button");
  sheet = await checkpoint("before the fourth tab", tabs);
  check("there is something to show: two seats are held", sheet.flat().length >= 2, sheet);
  const D = await open("D");
  tabs.push(D);
  check("the fourth tab joined at the end, read the whole log from the start, and shows the same sheet as the three",
    same(await checkpoint("with a fourth tab", tabs), sheet) && (await see(D, "caught up")).seen === (await probe.read()).length, sheet);

  // ---- before a tab has joined: it says so, and every button is off ----
  let release;
  const E = await open("E", { hold: new Promise((r) => (release = r)) });
  const waiting = await see(E, "not joined yet");
  check("a tab that has not joined yet says so, and every button is off",
    waiting.me === "This tab has not joined the sheet yet: its buttons are off until the server has given it a visitor number." &&
      waiting.clearOff && waiting.rows.every((r) => r.buttons.every((b) => b.off)), waiting.me);
  release();
  await joined(E.page);
  E.id = Number((await E.page.textContent("#me")).match(/\d+/)[0]);
  tabs.push(E);

  // ---- the queue of unconfirmed changes is bounded: offline, E clicks until nothing is enabled ----
  await setOnline(E, false);
  const queued = await E.page.evaluate(() => {
    const ids = [];
    for (let b; ids.length < 600 && (b = document.querySelector(".shifts button:not(:disabled)")); b.click()) ids.push(b.id);
    return ids;
  });
  E.sent.push(...queued.map(written));
  E.asked = queued.at(-1).startsWith("take-") ? Number(queued.at(-1).slice(5)) : null;
  const full = await see(E, "its queue is full");
  check("offline, a tab queues 500 changes, then says that it takes no more, and every button is off",
    queued.length === 500 && full.pending === 500 && full.full !== null && full.clearOff && full.rows.every((r) => r.buttons.every((b) => b.off)),
    { queued: queued.length, pending: full.pending, full: full.full });
  await setOnline(E, true);
  await checkpoint("the tab with the full queue is back online", tabs);
  check("and back online, all 500 are confirmed", (await see(E, "back online")).full === null && (await probe.read()).filter(([who]) => who === E.id).length === 500);

  // ---- three minutes without input: the tab stops asking and says so; "Resume" makes it ask again.
  // The page's clock is run forward, which takes about a second. That clock also runs on by itself
  // (seen in Chromium), so the two looks are half a minute before the three minutes and ten seconds
  // after them ----
  const F = await open("F", { clock: true });
  await F.page.clock.runFor(150000);
  const awake = await see(F, "150 s without input");
  await F.page.clock.runFor(40000);
  const paused = await see(F, "190 s without input"), asks = F.posts.sync;
  await F.page.clock.runFor(10000);
  check("after three minutes without input a tab says that it has stopped asking, and asks nothing in the next ten seconds",
    awake.paused === null && F.posts.sync === asks &&
      paused.paused === "This tab has stopped asking the server, after 3 minutes without input. Resume Any other button here, or the switch below, resumes it too.",
    { awake: awake.paused, paused: paused.paused, asked: F.posts.sync - asks });
  await F.page.evaluate(() => document.querySelector("#resume").click());
  await until("the resumed tab to ask", () => F.posts.sync > asks);
  // its timer starts again with the click, so the next tick is a second away
  check("a click on Resume makes it ask again, at once", F.posts.sync === asks + 1 && (await see(F, "resumed")).paused === null, F.posts.sync - asks);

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
    return !names.every((name) => new RegExp(file.endsWith(".lean") ? `\\b(theorem|def)\\s+([\\w.]+\\.)?${name.split(".").at(-1)}\\b` : `\\b${name}\\b`).test(source));
  });
  const unbacked = await A.page.$$eval("#known li, #known p", (items) => items.filter((e) => !e.querySelector("a")).map((e) => e.textContent.trim().slice(0, 60)));
  check("the page's panel: every link leads to a file of the repository that has the names quoted, and every paragraph and item has a link", cited.length > 10 && stale.length === 0 && unbacked.length === 0, { stale, unbacked });
  check("the page links back to the site and to its source", await A.page.evaluate((repo) =>
    document.querySelector("a.brand")?.getAttribute("href") === "/" && !!document.querySelector(`nav a[href="${repo}examples/Together.lean"]`), REPO));

  check("every tab asked `join` once, then `sync`, and nothing else", opened.every((t) => t.posts.join === 1 && t.posts.sync > 0 && t.posts.other.length === 0), opened.map((t) => t.posts));
  check("before the server was stopped: no console error, no page error, and no request of the page that failed or was answered with an error", errors.length === 0, errors.slice(0, 5));
  results.requests = { join: opened.length, sync: opened.reduce((n, t) => n + t.posts.sync, 0) };
  results.log = (await probe.read()).length;

  // ---- the server is restarted: its log is gone, and every tab says so at its next request ----
  expectFailures = true;
  await stopServer();
  await startServer();
  for (const tab of tabs) await until(`${tab.label} to say that its sheet is gone`, () => tab.page.evaluate((lost) => document.querySelector("#me").textContent === lost, LOST));
  const gone = [];
  for (const tab of tabs) gone.push(await see(tab, "after the server was restarted"));
  check("after a restart of the server every tab says that its sheet is gone, has no switch, and every button is off",
    gone.every((v) => v.me === LOST && v.online === null && v.clearOff && v.rows.every((r) => r.buttons.every((b) => b.off))), gone.map((v) => v.me));
  const fresh = await newProbe();
  check("the new server's log is empty: nothing of the old tabs reached it", fresh.epoch !== probe.epoch && (await fresh.read()).length === 0);
  // a reload joins the new sheet, as the sentence says
  await A.page.reload();
  await joined(A.page);
  Object.assign(A, { id: Number((await A.page.textContent("#me")).match(/\d+/)[0]), asked: null, sent: [] });
  const again = await see(A, "reloaded");
  check("a reload joins the new, empty sheet as a new visitor", again.sheet.flat().length === 0 && A.id !== fresh.id && again.online === true, again.me);
  check("after the restart: no page error, and no error of the runtime's own in the console", errors.length === 0, errors.slice(0, 5));

  check(`every look at a tab (${looks}): a valid sheet, the tab's own seat marked, every button and every sentence as the sheet it shows requires`,
    violations.length === 0, violations.slice(0, 8));
  results.looks = looks;
} catch (e) {
  failure = e;
} finally {
  await browser?.close();
  await stopServer();
}

const failed = checks.filter((c) => !c.ok);
const ok = !failure && failed.length === 0;
console.log(JSON.stringify({ ...results, passed: checks.length - failed.length, failed, violations: violations.slice(0, 8), errors: errors.slice(0, 8), threw: failure?.stack }, null, 1));
console.log(ok ? "PASS" : "FAIL");
process.exit(ok ? 0 : 1);
