#!/bin/bash
# The counter example through the same Docker-free build, for a size baseline.
set -euo pipefail
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/spike-shared-state-replay; LT=$S/iris/lean-threads
source $LT/ext/emsdk/emsdk_env.sh >/dev/null 2>&1
RT=$LT/build/rt-st; STD=$S/next-step/client-speed/std64-ndebug/libstd.a; IR=$W/repo/.lake/build/ir
CG="-O3 -m64 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -D LEAN_EMSCRIPTEN"
export OUT=$W/out/wasm-counter; rm -rf $OUT; mkdir -p $OUT/obj $OUT/dist
export CCF="$CG -I $RT/include"
cc1() { f=$1; o=$OUT/obj/$(echo $f | md5sum | cut -c1-12).o; emcc $CCF -c $f -o $o; }
export -f cc1
ls $IR/LeanUI.c $IR/LeanUI/{App,Diff,Effect,Html,Input,Keyed,Patch,Render}.c $IR/LeanUI/Host/Wasm.c $IR/Counter.c | xargs -P 4 -I{} bash -c 'cc1 {}'
emcc $CCF -c $IR/CounterApp.c -o $OUT/app.o; emcc $CCF -c $W/repo/runtime/leanui_wasm.c -o $OUT/shim.o
SYM=$(grep -o 'LEAN_EXPORT lean_object\* runtime_initialize_[A-Za-z0-9_]*' $IR/CounterApp.c | head -1 | sed 's/.*runtime_initialize_/runtime_initialize_/')
printf '#include <lean/lean.h>\nextern lean_object *%s(uint8_t builtin);\nlean_object *leanui_initialize_app(void) { return %s(1); }\n' $SYM $SYM > $OUT/init.c
emcc $CCF -c $OUT/init.c -o $OUT/init.o; emar rcs $OUT/libleanui.a $OUT/obj/*.o
emcc $CG $OUT/shim.o $OUT/init.o $OUT/app.o $OUT/libleanui.a $STD $RT/lib/lean/libleanrt.a $RT/libuv/src/libuv/libuv.a \
  -sMALLOC=dlmalloc -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=16777216 -sMAXIMUM_MEMORY=4294967296 -sSTACK_SIZE=1048576 \
  -sMODULARIZE=1 -sEXPORT_NAME=LeanUIApp -sENVIRONMENT=web \
  -sEXPORTED_FUNCTIONS=_leanui_boot,_leanui_event,_leanui_callback,_leanui_callback_bytes,_leanui_bytes_alloc,_leanui_bytes_data,_malloc,_free -sEXPORTED_RUNTIME_METHODS=lengthBytesUTF8,stringToUTF8,HEAPU8 \
  -o $OUT/dist/app.js
node -e 'const fs=require("fs"),z=require("zlib");for(const d of process.argv.slice(1)){const b=fs.readFileSync(d+"/app.wasm");console.log(d.split("/").slice(-2).join("/").padEnd(24),"app.wasm raw",b.length,"brotli",z.brotliCompressSync(b,{params:{[z.constants.BROTLI_PARAM_QUALITY]:11}}).length)}' $OUT/dist $W/repo/dist/together
