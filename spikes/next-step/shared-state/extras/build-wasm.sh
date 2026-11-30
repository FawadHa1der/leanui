#!/bin/bash
# build-wasm.sh: TogetherApp -> $W/repo/dist/together/ (wasm64), without Docker.
# Mirrors tools/build-app.sh's compile and link lines, with the scratch emsdk, the single-threaded
# wasm64 runtime built earlier from the QED64 fork (iris/lean-threads/build/rt-st) and the Init+Std
# archive of the client-speed spike (compiled with -DNDEBUG, unlike today's production build).
set -euo pipefail
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/spike-shared-state-replay; LT=$S/iris/lean-threads
source $LT/ext/emsdk/emsdk_env.sh >/dev/null 2>&1
RT=$LT/build/rt-st; STD=${STD:-$S/next-step/client-speed/std64-ndebug/libstd.a}
IR=$W/repo/.lake/build/ir; NAME=together; APP=TogetherApp
CG="-O3 -m64 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -D LEAN_EMSCRIPTEN"
export OUT=$W/out/wasm; rm -rf $OUT; mkdir -p $OUT/obj $W/repo/dist/$NAME
export CCF="$CG -I $RT/include"
cc1() { f=$1; o=$OUT/obj/$(echo $f | md5sum | cut -c1-12).o; emcc $CCF -c $f -o $o; }
export -f cc1
ls $IR/LeanUI.c $IR/LeanUI/{App,Diff,Effect,Html,Input,Keyed,Patch,Render,Sync}.c $IR/LeanUI/Sync/App.c $IR/LeanUI/Host/Wasm.c $IR/Together.c | xargs -P 4 -I{} bash -c 'cc1 {}'
emcc $CCF -c $IR/$APP.c -o $OUT/app.o
emcc $CCF -c $W/repo/runtime/leanui_wasm.c -o $OUT/shim.o
SYM=$(grep -o 'LEAN_EXPORT lean_object\* runtime_initialize_[A-Za-z0-9_]*' $IR/$APP.c | head -1 | sed 's/.*runtime_initialize_/runtime_initialize_/')
printf '#include <lean/lean.h>\nextern lean_object *%s(uint8_t builtin);\nlean_object *leanui_initialize_app(void) { return %s(1); }\n' $SYM $SYM > $OUT/init.c
emcc $CCF -c $OUT/init.c -o $OUT/init.o
rm -f $OUT/libleanui.a; emar rcs $OUT/libleanui.a $OUT/obj/*.o
emcc $CG $OUT/shim.o $OUT/init.o $OUT/app.o $OUT/libleanui.a $STD $RT/lib/lean/libleanrt.a $RT/libuv/src/libuv/libuv.a \
  -sMALLOC=dlmalloc -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=16777216 -sMAXIMUM_MEMORY=4294967296 -sSTACK_SIZE=1048576 \
  -sMODULARIZE=1 -sEXPORT_NAME=LeanUIApp -sENVIRONMENT=web \
  -sEXPORTED_FUNCTIONS=_leanui_boot,_leanui_event,_leanui_callback,_leanui_callback_bytes,_leanui_bytes_alloc,_leanui_bytes_data,_malloc,_free -sEXPORTED_RUNTIME_METHODS=lengthBytesUTF8,stringToUTF8,HEAPU8 \
  -o $W/repo/dist/$NAME/app.js
cp $W/repo/runtime/leanui.js $W/repo/dist/$NAME/leanui.js
cp $W/repo/examples/together.html $W/repo/dist/$NAME/index.html
node -e 'const fs=require("fs"),z=require("zlib"),d=process.argv[1];for(const f of ["app.wasm","app.js","leanui.js"]){const b=fs.readFileSync(d+"/"+f);console.log(f.padEnd(10),"raw",b.length,"gzip",z.gzipSync(b,{level:9}).length,"brotli",z.brotliCompressSync(b,{params:{[z.constants.BROTLI_PARAM_QUALITY]:11}}).length)}' $W/repo/dist/$NAME
