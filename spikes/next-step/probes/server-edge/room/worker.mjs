// Probe: one Durable Object = one LeanUI program instance acting as the single writer ("authority")
// for several clients, with the Lean heap persisted to Durable Object storage as dirty 64 KiB pages.
//   POST /room/<id>            body "h\n<flags>"                 -> boot (or restore) ; reply = hydration buffer
//   POST /room/<id>            body "e\n<seq>\n<slot>\n<payload>" -> accepted iff seq == room.seq (else 409 + current seq)
//   POST /room/<id>            body "c\n<seq>\n<cb>\n<payload>"   -> same, for a callback
//   GET  /room/<id>?since=n    -> JSON log of accepted events n.. (what a broadcast would carry)
import { DurableObject } from "cloudflare:workers";
import appWasm from "./app.wasm";
import { instantiate, encodeFlush } from "./loader3.mjs";
const PAGE = 65536;
const key = (p) => "p:" + String(p).padStart(5, "0");
export class Room extends DurableObject {
  app = null; flushes = []; seq = 0; shadow = null; how = "";
  async ensure(flags) {
    if (this.app) { this.how = "warm"; return; }
    const meta = await this.ctx.storage.get("meta");
    const onFlush = (...x) => this.flushes.push(encodeFlush(...x));
    if (meta) {
      const snap = new Uint8Array(meta.bytes);
      for (const [k, v] of await this.ctx.storage.list({ prefix: "p:" })) snap.set(new Uint8Array(v), Number(k.slice(2)) * PAGE);
      this.app = await instantiate(appWasm, { onFlush, log: () => {}, restore: snap });
      this.seq = meta.seq; this.shadow = snap; this.how = "restored";
    } else {
      this.app = await instantiate(appWasm, { onFlush, log: () => {} });
      if (!this.app.boot(flags ?? "/", "#app", true)) throw new Error("boot failed");
      this.shadow = new Uint8Array(0); this.how = "booted";
    }
  }
  async persist(entry) {
    const mem = new Uint8Array(this.app.memory().buffer);
    if (this.shadow.length !== mem.length) { const s = new Uint8Array(mem.length); s.set(this.shadow.subarray(0, Math.min(this.shadow.length, mem.length))); this.shadow = s; }
    const a = new BigUint64Array(mem.buffer), b = new BigUint64Array(this.shadow.buffer), W = PAGE / 8;
    const puts = {}; let dirty = 0;
    for (let p = 0; p * PAGE < mem.length; p++) {
      let d = false; for (let i = p * W, e = i + W; i < e; i++) if (a[i] !== b[i]) { d = true; break; }
      if (d) { const pg = mem.slice(p * PAGE, (p + 1) * PAGE); puts[key(p)] = pg; this.shadow.set(pg, p * PAGE); dirty++; }
    }
    puts.meta = { bytes: mem.length, seq: this.seq };
    if (entry) puts["l:" + String(this.seq - 1).padStart(8, "0")] = entry;
    await this.ctx.storage.put(puts);
    return dirty;
  }
  async fetch(req) {
    const url = new URL(req.url);
    if (req.method === "GET") {
      const since = Number(url.searchParams.get("since") ?? 0);
      const log = [...(await this.ctx.storage.list({ prefix: "l:", start: "l:" + String(since).padStart(8, "0") })).values()];
      return Response.json({ seq: (await this.ctx.storage.get("meta"))?.seq ?? 0, log });
    }
    const body = await req.text();
    const [k, a, b, ...rest] = body.split("\n");
    await this.ensure(k === "h" ? a : undefined);
    let entry = null;
    if (k === "e" || k === "c") {
      if (Number(a) !== this.seq) return new Response(String(this.seq), { status: 409, headers: { "x-seq": String(this.seq) } });
      const payload = rest.join("\n");
      if (k === "e") this.app.event(Number(b), payload); else this.app.callback(Number(b), true, payload);
      this.seq++; entry = [k, Number(b), payload];
    } else if (k !== "h") return new Response("bad", { status: 400 });
    const f = this.flushes; this.flushes = [];
    const dirty = await this.persist(entry);
    return new Response(f[0] ?? new Uint8Array(0), { headers: { "x-seq": String(this.seq), "x-how": this.how, "x-dirty-pages": String(dirty) } });
  }
}
export default { async fetch(req, env) {
  const m = new URL(req.url).pathname.match(/^\/room\/([a-z0-9]+)$/);
  if (!m) return new Response("not found", { status: 404 });
  return env.ROOM.get(env.ROOM.idFromName(m[1])).fetch(req);
} };
