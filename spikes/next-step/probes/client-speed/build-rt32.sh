#!/bin/bash
set -euo pipefail
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/client-speed; LT=$S/iris/lean-threads
source $LT/ext/emsdk/emsdk_env.sh >/dev/null 2>&1
cd $W
emcmake cmake $LT/ext/fork/src -B rt32 -DSTAGE=1 -DPREV_STAGE=/root/.elan/toolchains/leanprover--lean4---v4.34.0 -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_AR=$LT/ext/emsdk/upstream/emscripten/emar -DUSE_GMP=OFF -DMMAP=OFF -DUSE_MIMALLOC=OFF -DCHECK_OLEAN_VERSION=OFF -DUSE_GITHASH=OFF \
  -DLEAN_PLATFORM_TARGET=wasm32-unknown-emscripten -DEMSCRIPTEN_INITIAL_MEMORY=134217728 -DEMSCRIPTEN_MAXIMUM_MEMORY=4294967296 \
  -DMULTI_THREAD=OFF -DLEAN_WASM_THREADS=OFF > cfg32.log 2>&1
make -C rt32 libuv leanrt -j4 > make32.log 2>&1
ls -la rt32/lib/lean/libleanrt.a rt32/libuv/src/libuv/libuv.a
$W/cc-std.sh $W/std32-ndebug -O3 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -D LEAN_EMSCRIPTEN -DNDEBUG
