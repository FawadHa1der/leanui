#!/bin/bash
# Docker-free mirror of tools/build-app.sh's link line (single-threaded wasm64), plus -sENVIRONMENT=web,worker
# so the same module can also be instantiated inside a Worker. Reads C from /home/user/leanui/.lake/build/ir (read-only).
set -euo pipefail
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/threads-in-app; LT=$S/iris/lean-threads
IR=/home/user/leanui/.lake/build/ir; RT=$LT/build/rt-st
source $LT/ext/emsdk/emsdk_env.sh >/dev/null 2>&1
CG="-O3 -m64 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -D LEAN_EMSCRIPTEN"
export OBJ=$W/build/obj; mkdir -p $OBJ
export CCF="$CG -I $RT/include" IR
cc1() { f=$1; o=$OBJ/$(echo $f | tr / _).o; [ -f $o ] || emcc $CCF -c $IR/$f -o $o; }
export -f cc1
( cd $IR; ls LeanUI.c LeanUI/*.c LeanUI/Host/Wasm.c LeanUI/Json/*.c LeanUI/Proofs/*.c Editor.c Editor/*.c Video.c EditorBench.c Bench.c TodoMVC.c ) | xargs -P 4 -I{} bash -c 'cc1 {}'
rm -f $W/build/libleanui.a; emar rcs $W/build/libleanui.a $OBJ/*.o
emcc $CCF -c /home/user/leanui/runtime/leanui_wasm.c -o $W/build/shim.o
for APP in "$@"; do
  MOD=${APP%%:*}; NAME=${APP##*:}
  SYM=$(grep -o 'LEAN_EXPORT lean_object\* runtime_initialize_[A-Za-z0-9_]*' $IR/$MOD.c | head -1 | sed 's/.*runtime_initialize_/runtime_initialize_/')
  printf '#include <lean/lean.h>\nextern lean_object *%s(uint8_t builtin);\nlean_object *leanui_initialize_app(void) { return %s(1); }\n' $SYM $SYM > $W/build/init-$NAME.c
  emcc $CCF -c $W/build/init-$NAME.c -o $W/build/init-$NAME.o
  emcc $CCF -c $IR/$MOD.c -o $W/build/app-$NAME.o
  mkdir -p $W/dist/$NAME
  emcc $CG $W/build/shim.o $W/build/init-$NAME.o $W/build/app-$NAME.o $W/build/libleanui.a $W/build/libstd.a $RT/lib/lean/libleanrt.a $RT/libuv/src/libuv/libuv.a \
    -sMALLOC=dlmalloc -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=16777216 -sMAXIMUM_MEMORY=4294967296 -sSTACK_SIZE=1048576 \
    -sMODULARIZE=1 -sEXPORT_NAME=LeanUIApp -sENVIRONMENT=web,worker \
    -sEXPORTED_FUNCTIONS=_leanui_boot,_leanui_event,_leanui_callback,_leanui_callback_bytes,_leanui_bytes_alloc,_leanui_bytes_data,_malloc,_free -sEXPORTED_RUNTIME_METHODS=lengthBytesUTF8,stringToUTF8,HEAPU8 \
    -o $W/dist/$NAME/app.js
  cp /home/user/leanui/runtime/leanui.js $W/dist/$NAME/leanui.js
  ls -la $W/dist/$NAME/app.wasm
done
echo BUILD-DONE
