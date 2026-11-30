#!/bin/bash
# build-app.sh <name> <bits> <stdarchive> <rtdir> "<app cflags>" "<extra link>"   BenchApp -> $W/repo/dist/<name>/ (mirrors tools/build-app.sh's link line)
set -euo pipefail
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/client-speed; LT=$S/iris/lean-threads
source $LT/ext/emsdk/emsdk_env.sh >/dev/null 2>&1
NAME=$1; BITS=$2; STD=$3; RT=$4; APPF=$5; XL=${6:-}
M=""; [ "$BITS" = 64 ] && M="-m64"
CG="-O3 $M -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -D LEAN_EMSCRIPTEN"
export OUT=$W/out/app-$NAME; mkdir -p $OUT/obj $W/repo/dist/$NAME
export CCF="$CG $APPF -I $RT/include"
cd $W/src
cc1() { f=$1; o=$OUT/obj/$(echo $f | tr / _).o; emcc $CCF -c $f -o $o; }
export -f cc1
find . -name '*.c' ! -name 'leanui_wasm.c' ! -name 'BenchApp.c' ! -path './LeanUI/Testing/*' ! -name 'Perf.c' | sed 's|^\./||' | xargs -P 4 -I{} bash -c 'cc1 {}'
emcc $CCF -c BenchApp.c -o $OUT/app.o
emcc $CCF -c leanui_wasm.c -o $OUT/shim.o
SYM=$(grep -o 'LEAN_EXPORT lean_object\* runtime_initialize_[A-Za-z0-9_]*' BenchApp.c | head -1 | sed 's/.*runtime_initialize_/runtime_initialize_/')
printf '#include <lean/lean.h>\nextern lean_object *%s(uint8_t builtin);\nlean_object *leanui_initialize_app(void) { return %s(1); }\n' $SYM $SYM > $OUT/init.c
emcc $CCF -c $OUT/init.c -o $OUT/init.o
rm -f $OUT/libleanui.a; emar rcs $OUT/libleanui.a $OUT/obj/*.o
XO=""; if echo "$XL" | grep -q wrap; then emcc $CG -DNDEBUG -c $W/fastalloc.c -o $OUT/fastalloc.o; XO=$OUT/fastalloc.o; fi
emcc $CG $OUT/shim.o $OUT/init.o $XO $OUT/app.o $OUT/libleanui.a $STD $RT/lib/lean/libleanrt.a $RT/libuv/src/libuv/libuv.a \
  -sMALLOC=dlmalloc -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=16777216 -sMAXIMUM_MEMORY=4294967296 -sSTACK_SIZE=1048576 \
  -sMODULARIZE=1 -sEXPORT_NAME=LeanUIApp -sENVIRONMENT=web \
  -sEXPORTED_FUNCTIONS=_leanui_boot,_leanui_event,_leanui_callback,_leanui_callback_bytes,_leanui_bytes_alloc,_leanui_bytes_data${MEXP:-,_malloc,_free} -sEXPORTED_RUNTIME_METHODS=lengthBytesUTF8,stringToUTF8,HEAPU8 \
  $XL -o $W/repo/dist/$NAME/app.js
cp $W/repo/runtime/leanui.js $W/repo/dist/$NAME/leanui.js; cp /home/user/leanui/examples/bench.html $W/repo/dist/$NAME/index.html
node -e 'const fs=require("fs"),z=require("zlib"),f=process.argv[1]+"/app.wasm",b=fs.readFileSync(f);console.log("app.wasm raw",b.length,"brotli",z.brotliCompressSync(b,{params:{[z.constants.BROTLI_PARAM_QUALITY]:11}}).length)' $W/repo/dist/$NAME
