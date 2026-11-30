// A minimal, hand-written replacement for Emscripten's app.js, for LeanUI's wasm64 app.wasm.
// Implements the 16 imports the production build declares (no FS, no TTY, no environment).
// Works where a WebAssembly.Module is given (browser: compileStreaming; workerd: the module binding).
// The import letters are Emscripten's minified names for this build; a real loader would get them
// from the build (or the build would use -sMINIFY_WASM_IMPORTED_MODULES=0 / names kept).
export async function instantiate(module, { onFlush, onBlob, log = console.log, trace = null, restore = null, clock = null, rand = null } = {}) {
  let mem, u8, dv;
  const views = () => { if (u8?.buffer !== mem.buffer) { u8 = new Uint8Array(mem.buffer); dv = new DataView(mem.buffer); } };
  const N = (x) => Number(x);
  const dec = new TextDecoder();
  const str = (p) => { views(); p = N(p); let e = p; while (u8[e]) e++; return dec.decode(u8.subarray(p, e)); };
  const out = { 1: "", 2: "" };
  const t = (name, f) => trace ? (...a) => { trace(name, a); return f(...a); } : f;
  const imports = { a: {
    a: t("exit", (code) => { throw new Error("exit(" + code + ")"); }),
    g: t("abort", () => { throw new Error("abort"); }),
    n: t("clock_time_get", (clk, _prec, ptime) => { views(); const ms = clock ? clock(clk) : (clk === 0 ? Date.now() : performance.now()); dv.setBigUint64(N(ptime), BigInt(Math.round(ms * 1e6)), true); return 0; }),
    f: t("asm_const", (code) => { log("[asm_const " + code + "] (debug assertion in the runtime)"); return 0; }),
    b: t("get_now", () => clock ? clock(1) : performance.now()),
    j: t("resize_heap", (req) => { const need = N(req) - mem.buffer.byteLength; try { mem.grow(BigInt(Math.ceil(need / 65536))); views(); return 1; } catch { return 0; } }),
    h: t("environ_get", () => 0),
    i: t("environ_sizes_get", (pcount, psize) => { views(); dv.setBigUint64(N(pcount), 0n, true); dv.setBigUint64(N(psize), 0n, true); return 0; }),
    e: t("fd_close", () => 0),
    l: t("fd_fdstat_get", (fd, p) => { views(); p = N(p); u8.fill(0, p, p + 24); u8[p] = fd <= 2 ? 2 : 4; return 0; }),
    d: t("fd_read", (fd, iov, n, pnum) => { views(); let total = 0; iov = N(iov);
      // the one file Lean's runtime opens: /dev/urandom (IO.getRandomBytes, the stdgen seed)
      if (fd === 3) for (let i = 0; i < n; i++) { const p = N(dv.getBigUint64(iov + 16 * i, true)), l = N(dv.getBigUint64(iov + 16 * i + 8, true));
        for (let o = 0; o < l; o += 65536) { const sub = u8.subarray(p + o, p + Math.min(l, o + 65536)); if (rand) rand(sub); else crypto.getRandomValues(sub); } total += l; }
      dv.setBigUint64(N(pnum), BigInt(total), true); return 0; }),
    k: t("fd_seek", () => 70 /* ESPIPE */),
    c: t("fd_write", (fd, iov, n, pnum) => { views(); let total = 0; iov = N(iov);
      for (let i = 0; i < n; i++) { const p = N(dv.getBigUint64(iov + 16 * i, true)), l = N(dv.getBigUint64(iov + 16 * i + 8, true));
        out[fd] = (out[fd] ?? "") + dec.decode(u8.subarray(p, p + l)); total += l; }
      for (const k of [1, 2]) { let j; while ((j = out[k].indexOf("\n")) >= 0) { log("[fd " + k + "] " + out[k].slice(0, j)); out[k] = out[k].slice(j + 1); } }
      dv.setBigUint64(N(pnum), BigInt(total), true); return 0; }),
    m: t("openat", (_dirfd, path) => { const p = str(path); if (p === "/dev/urandom") return 3; log("[openat " + p + "] -> ENOENT"); return -44; }),
    o: t("leanui_js_blob", (i, p, len) => { views(); onBlob?.(N(i), u8, N(p), N(len)); }),
    p: t("leanui_js_flush", (ops, opsLen, strs, strsLen) => { views(); onFlush(u8, N(ops), N(opsLen), N(strs), N(strsLen)); }),
  } };
  const inst = await WebAssembly.instantiate(module, imports);
  const x = inst.exports; mem = x.q; views();
  if (restore) { const need = restore.byteLength - mem.buffer.byteLength; if (need > 0) mem.grow(BigInt(Math.ceil(need / 65536))); views(); u8.set(restore); } else x.r(); // __wasm_call_ctors (skipped when restoring a snapshot)
  const enc = new TextEncoder();
  const cstr = (s) => { const b = enc.encode(s); const p = x.s(BigInt(b.length + 1)); views(); u8.set(b, N(p)); u8[N(p) + b.length] = 0; return [p, BigInt(b.length)]; };
  return {
    exports: x, memory: () => mem,
    boot(flags, selector, hydrate) { const [fp, fl] = cstr(flags), [sp, sl] = cstr(selector); return x.v(fp, fl, sp, sl, hydrate ? 1 : 0); },
    event(slot, payload) { const [p, l] = cstr(payload); x.x(slot, p, l); },
    callback(cb, ok, payload) { const [p, l] = cstr(payload); x.y(cb, ok ? 1 : 0, p, l); },
  };
}
// [u32 opsBytes][ops][strs]: the bytes a LeanUI server session sends for one flush.
export function encodeFlush(u8, ops, opsLen, strs, strsLen) {
  const b = new Uint8Array(4 + opsLen + strsLen);
  new DataView(b.buffer).setUint32(0, opsLen, true);
  b.set(u8.subarray(ops, ops + opsLen), 4); b.set(u8.subarray(strs, strs + strsLen), 4 + opsLen);
  return b;
}
