#!/bin/bash
# build-sim-wasm.sh: tests/SyncSim.lean -> $W/out/sim64/sim.js (wasm64, a Node program), same C as the native build.
set -euo pipefail
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/spike-shared-state-replay; LT=$S/iris/lean-threads
source $LT/ext/emsdk/emsdk_env.sh >/dev/null 2>&1
RT=$LT/build/rt-st; STD=${STD:-$S/next-step/client-speed/std64-ndebug/libstd.a}
IR=$W/repo/.lake/build/ir
CG="-O3 -m64 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -D LEAN_EMSCRIPTEN"
export OUT=$W/out/sim64; rm -rf $OUT; mkdir -p $OUT/obj
export CCF="$CG -I $RT/include"
cc1() { f=$1; o=$OUT/obj/$(echo $f | md5sum | cut -c1-12).o; emcc $CCF -c $f -o $o; }
export -f cc1
ls $IR/LeanUI.c $IR/LeanUI/{App,Diff,Effect,Html,Input,Keyed,Patch,Render,Sync}.c $IR/LeanUI/Sync/App.c $IR/Together.c | xargs -P 4 -I{} bash -c 'cc1 {}'
emcc $CCF -c $IR/tests/SyncSim.c -o $OUT/sim.o
rm -f $OUT/libleanui.a; emar rcs $OUT/libleanui.a $OUT/obj/*.o
emcc $CG $OUT/sim.o $OUT/libleanui.a $STD $RT/lib/lean/libleanrt.a $RT/libuv/src/libuv/libuv.a \
  -sMALLOC=dlmalloc -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=16777216 -sMAXIMUM_MEMORY=4294967296 -sSTACK_SIZE=4194304 \
  -sENVIRONMENT=node -sEXIT_RUNTIME=1 -o $OUT/sim.js
ls -la $OUT/sim.wasm
