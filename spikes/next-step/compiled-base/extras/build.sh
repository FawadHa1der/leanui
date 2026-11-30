#!/bin/bash
# build.sh <dir> <src: base|fix> <lean version> <targets...> : copy a source tree and build targets with that toolchain
W=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-compiled-base
D=$1; SRC=$2; V=$3; shift 3
L=$HOME/.elan/toolchains/leanprover--lean4---v$V/bin
if [ ! -d $W/$D ]; then cp -a $W/src-$SRC $W/$D; echo "leanprover/lean4:v$V" > $W/$D/lean-toolchain; fi
cd $W/$D && ( time $L/lake build "$@" ) > build.log 2>&1; echo "$D rc=$?" >> build.log; tail -4 build.log
