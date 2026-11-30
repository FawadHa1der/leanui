#!/bin/bash
# compile the Init+Std closure C for one variant:  cc-std.sh <outdir> <flags...>
set -euo pipefail
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/client-speed; LT=$S/iris/lean-threads
source $LT/ext/emsdk/emsdk_env.sh >/dev/null 2>&1
OUT=$1; shift; export FLAGS="$*"; export OUT INC="-I ${RTINC:-$LT/build/rt-st/include}"
mkdir -p $OUT
( cd $LT/build/stdlib-c && find . -name '*.c' | sed "s|^\./|$LT/build/stdlib-c/|" ; cd $W/stdc && find . -name '*.c' | sed "s|^\./|$W/stdc/|" ) > $OUT/list.txt
cc1() { f=$1; o=$OUT/$(echo $f | md5sum | cut -c1-16).o; [ -f $o ] || emcc $FLAGS $INC -c $f -o $o; }
export -f cc1
cat $OUT/list.txt | xargs -P 4 -I{} bash -c 'cc1 {}'
rm -f $OUT/libstd.a; emar rcs $OUT/libstd.a $OUT/*.o
echo done $(ls $OUT/*.o | wc -l)
