# The LeanUI toolchain

A LeanUI app is ordinary Lean 4.34 compiled twice: natively by `lake` (tests, the server, the C
the browser build starts from), and from that C to **single-threaded wasm64** by Emscripten. This
page says what the wasm64 side is built from, why it is single-threaded, and how to rebuild it.

## What an app links

| piece | from | notes |
|---|---|---|
| `libleanrt.a`, `libInit.a`, `libStd.a`, `libuv.a` | the QED64 wasm64 fork of Lean, `toolchain/fork.lock` | built by `toolchain/build-archives.sh` into `.toolchain/wasm64/` |
| `libleanui.a` | every LeanUI module except tests, CLI, `Testing`, `Server` | archived per app, so the linker keeps only what the app reaches |
| the app module | `lake build <Module>`'s C | the one object linked directly |
| `runtime/leanui_wasm.c` | the C shim | `leanui_boot`, `leanui_event`, `leanui_callback`, and the flush import |
| `runtime/leanui.js` | the browser runtime | dependency-free, about 6 KB brotli |

Compile flags for every object: `-O3 -m64 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1
-D LEAN_EMSCRIPTEN`. Link: `-sMALLOC=dlmalloc -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=16MiB
-sMAXIMUM_MEMORY=4GiB -sSTACK_SIZE=1MiB -sMODULARIZE=1 -sENVIRONMENT=web` (the filesystem layer
stays: without it libuv's startup calls fail with `ENOSYS`). `tools/build-app.sh` documents the
environment variables that change these.

## Why single-threaded

The fork's published runtime is built with `-pthread`, which makes the module's memory a
`SharedArrayBuffer`. A page can only create one when it is cross-origin isolated (served with
`Cross-Origin-Opener-Policy` and `Cross-Origin-Embedder-Policy` headers), which most hosting
setups and most embedding contexts cannot promise. A UI does not need Lean's task threads: the
update loop is sequential, and Lean's `Task` API still works single-threaded (tasks run when
forced). So LeanUI builds the runtime with `MULTI_THREAD=OFF` and without `-pthread`: the page
loads from any static host, and no worker pool or shared memory is involved.

The switch costs no speed. Reference counting no longer needs atomic operations for objects
shared between threads, and the runtime's thread-local counters (the allocation heartbeat, for
one) become plain globals; on native macOS, by comparison, the thread-local lookup alone
(`_tlv_get_addr`) is about 2.5% of a diff.

## The patch, and the proposal to upstream it

`toolchain/lean-wasm-threads.patch` is the whole difference from the fork: a 9-line CMake option,
`LEAN_WASM_THREADS` (default `ON`, so the fork's own builds are unchanged), that drops `-pthread`
from the Emscripten settings when `OFF`. `build-archives.sh` applies it to a clean checkout of the
pinned commit, builds stage 1 with `-DMULTI_THREAD=OFF -DLEAN_WASM_THREADS=OFF`, checks that no
compile command mentions `-pthread`, and reverts the patch on exit.

Proposed for the fork's maintainers (LeanUI does not modify the fork):

1. Land the option as is. With the default `ON` it changes nothing for existing consumers.
2. Publish single-threaded archives next to the threaded ones for each runtime release (the four
   `.a` files and `include/lean`, with `SHA256SUMS`), so applications need neither Docker nor a
   10-minute build. Archives must match the release's runtime commit exactly: archives from
   different runtime commits must never be mixed.

Until then, `toolchain/build-archives.sh` reproduces them: about ten minutes cold, a few minutes
with a warm ccache.

## Inline C

`pushU32` and `appendUtf8` (`LeanUI/Patch.lean`) and the photo editor's `get32`, `set32` and
`histAdd` (`examples/Editor/Image.lean`, `Adjust.lean`) are hand-written C that the Lean compiler
pastes at each call site (`@[extern c inline]`). One rule for such C: it reads bytes, and it writes
the bytes of an array it has just found exclusive. Every other case (an array that is shared, or
has no room) calls the Lean body, compiled as an ordinary function with `@[export]` and
`@[noinline]` (`pushU32Slow`, `appendUtf8Slow`, `set32Slow`, `histAddSlow`). Apart from `lean.h`'s
inline accessors and `lean_inc`, the C calls nothing of the Lean runtime.

The reason: the runtime's functions change between Lean releases, and C written for one release
may still compile for the next. Two changes broke the C that used to call them itself.
`lean_string_to_utf8` borrowed its string up to Lean 4.35 and consumes it from 4.36, so
`appendUtf8`, for a shared or full array, released a string that its caller still held; and
`lean_copy_byte_array` is not in `lean.h` after 4.34, so the editor's C no longer compiled. An
exported Lean function owns all its arguments (the compiler rejects `@&` on one and infers no
borrowing for it), so the C hands over the reference it owns, takes one first (`lean_inc`) for
an argument it only borrows, and need not know what the body compiles to. Each of the four
computes what the function it stands in for specifies, which the kernel checks next to it. That
the C's own stores write the same bytes is tested, not proved.

Status (2026-12-01): `testInlineC` in `leanui-tests` and in `leanui-editor-tests` compares the C
with the Lean bodies on arrays and strings built at run time, exclusive and shared, in bytes and in
reference counts. The header of the test in `tests/Main.lean` says what it cannot see: the
reference count of an exclusive array that grows (a reference kept to it, or released once too
often), and whether the C's own stores or the Lean body wrote an array in place. The test reads
two fields of the objects itself, each with one line of inline C of its own in `tests/Main.lean`:
the count field (`m_rc` in `lean.h`) of an array and a string shared between threads
(`countField`), and an array's capacity (`capacityField`: after a single call the result must not
hold more bytes than that). The rule above is for the C that the library and the editor run. CI
runs the test with Lean 4.34.0, the release this repository builds with. In scratch copies of the
sources it also passed with Lean 4.35.0, 4.36.0-rc1, 4.36.0 and 4.37.0-rc1. With the earlier C the
editor does not compile from 4.35.0 on, and with 4.36.0-rc1, 4.36.0 and 4.37.0-rc1 `leanui-tests`
fails this test (a string loses a reference). This does not move the repository to a newer Lean:
the wasm side needs the fork's runtime at that release (`toolchain/fork.lock`), which nobody has
looked at, and with 4.36.0-rc1, 4.36.0 and 4.37.0-rc1 `leanui-tests` stops at another check
(`testLoopPairs`, an allocation count in which this C does not run).

## Rebuilding

```bash
toolchain/build-archives.sh            # once: .toolchain/wasm64/{lib,include}
tools/build-app.sh CounterApp counter  # an app: dist/counter/{index.html,leanui.js,app.js,app.wasm}
```

Never run a bare `lean` or `lake` in this repository's tooling: `lean-toolchain` pins
`leanprover/lean4:v4.34.0`, and the scripts call that toolchain's binaries by path. The separate
`vir/` project pins Lean 4.36.0-rc1 (`vir/lean-toolchain`) to run the benchmarked apps on lean-vir
instead of wasm64 ([vir/README.md](../vir/README.md)); `vir/build.sh` calls it by path too.
The Roster demo's notary and verify page retain their own Lean 4.35.0 toolchain
(`roster/notary/lean-toolchain`, `roster/verify/build.sh`), while its Mathlib project
(`roster/hall/`) uses the main build's release ([roster/README.md](../roster/README.md)).
The race's QED64 lane also uses Lean 4.35.0 for its native reference (`qed64/lean-toolchain`,
[qed64/README.md](../qed64/README.md)). Everything else in that lane runs in QED64's own build of
that release, `lean.wasm`, under the Node 24 that `qed64/tools/node.sh` downloads, both pinned in
`qed64/qed64.lock.json`.
