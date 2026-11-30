// The same sequencer as examples/TogetherServer.lean, as a Durable Object (spike, local workerd only).
// It does not run the app and does not know it: it orders opaque lines. The log is the truth and
// lives in Durable Object storage (one key per entry); the per-client counters are rebuilt from it.
// This file is trusted, not proved: it restates LeanUI.Sync.Server.submit in JavaScript.
import { DurableObject } from "cloudflare:workers";
const key = (n) => "l:" + String(n).padStart(9, "0");
const reply = (epoch, start, ops) => [`${epoch} ${start}`, ...ops.map(([c, s, m]) => `${c} ${s} ${m}`)].join("\n");
export class Room extends DurableObject {
  async load() {
    if (this.log) return;
    const log = [], next = new Map();
    for (const op of (await this.ctx.storage.list({ prefix: "l:" })).values()) { log.push(op); next.set(op[0], op[1] + 1); }
    this.clients = (await this.ctx.storage.get("clients")) ?? 0;
    this.epoch = await this.ctx.storage.get("epoch");
    if (!this.epoch) { this.epoch = 1 + Math.floor(Math.random() * 1e9); await this.ctx.storage.put("epoch", this.epoch); }
    this.log = log; this.next = next;
  }
  async fetch(req) {
    await this.load();
    const path = new URL(req.url).pathname;
    if (path.endsWith("/join")) { this.clients++; await this.ctx.storage.put("clients", this.clients); return new Response(`${this.clients} ${this.epoch}`); }
    if (path.endsWith("/log")) return new Response(reply(this.epoch, 0, this.log));
    const lines = (await req.text()).split("\n");
    const head = lines[0].split(" ");
    if (head.length !== 4 || !head.every((x) => /^\d+$/.test(x))) return new Response("malformed request", { status: 400 });
    const [c, start, first, epoch] = head.map(Number);
    if (epoch !== this.epoch || c < 1 || c > this.clients) return new Response("unknown epoch or client", { status: 409 });
    // no await between reading the counters and appending: one request at a time (the single writer)
    const puts = {};
    lines.slice(1, 129).forEach((msg, k) => {
      if (first + k === (this.next.get(c) ?? 0)) { const op = [c, first + k, msg]; puts[key(this.log.length)] = op; this.log.push(op); this.next.set(c, first + k + 1); }
    });
    if (Object.keys(puts).length) await this.ctx.storage.put(puts);      // the response waits for the write
    return new Response(reply(this.epoch, start, this.log.slice(start, start + 5000)));
  }
}
const types = { html: "text/html; charset=utf-8", js: "text/javascript", wasm: "application/wasm" };
export default { async fetch(req, env) {
  const url = new URL(req.url);
  if (!url.pathname.startsWith("/together/")) return new Response("not found", { status: 404 });
  const name = url.pathname.slice("/together/".length);
  if (name === "join" || name === "sync" || name === "log") return env.ROOM.get(env.ROOM.idFromName("main")).fetch(req);
  const file = name === "" ? "index.html" : name;
  const r = await env.STATIC.fetch("http://static/" + file);
  if (!r.ok) return new Response("not found", { status: 404 });
  return new Response(r.body, { headers: { "content-type": types[file.split(".").pop()] ?? "application/octet-stream" } });
} };
