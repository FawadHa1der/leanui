#!/bin/bash
# build-perf.sh <name> <bits: 64|32> <stdarchive> <rtdir> "<app cflags>" "<extra link>"
# leanui-perf (tests/Perf.lean: update+view+diff+encode, no DOM) as a Node wasm program.
set -euo pipefail
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/client-speed; LT=$S/iris/lean-threads
source $LT/ext/emsdk/emsdk_env.sh >/dev/null 2>&1
NAME=$1; BITS=$2; STD=$3; RT=$4; APPF=$5; XL=${6:-}
M=""; [ "$BITS" = 64 ] && M="-m64"
CG="-O3 $M -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -D LEAN_EMSCRIPTEN"
export OUT=$W/out/$NAME; mkdir -p $OUT/obj
export CCF="$CG $APPF -I $RT/include"
cd $W/src
cc1() { f=$1; o=$OUT/obj/$(echo $f | tr / _).o; emcc $CCF -c $f -o $o; }
export -f cc1
find . -name '*.c' ! -name 'leanui_wasm.c' ! -name 'BenchApp.c' ! -path './LeanUI/Host/*' ! -name 'Perf.c' | sed 's|^\./||' | xargs -P 4 -I{} bash -c 'cc1 {}'
emcc $CCF -c tests/Perf.c -o $OUT/perf.o
rm -f $OUT/libleanui.a; emar rcs $OUT/libleanui.a $OUT/obj/*.o
XO=""; if echo "$XL" | grep -q wrap; then emcc $CG -DNDEBUG -c $W/fastalloc.c -o $OUT/fastalloc.o; XO=$OUT/fastalloc.o; fi
emcc $CG $OUT/perf.o $XO $OUT/libleanui.a $STD $RT/lib/lean/libleanrt.a $RT/libuv/src/libuv/libuv.a \
  -sMALLOC=dlmalloc -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=16777216 -sMAXIMUM_MEMORY=4294967296 -sSTACK_SIZE=1048576 \
  -sENVIRONMENT=node,web -sEXIT_RUNTIME=1 $XL -o $OUT/perf.js
ls -la $OUT/perf.wasm
