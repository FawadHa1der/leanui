#!/bin/bash
# Run leanui-server-tests N times alternating A (unpatched) and B (lean_inc before lean_string_to_utf8), each from its own source copy.
J=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/judge-skeptic
N=${1:-8}
for i in $(seq 1 $N); do
  for v in A B; do
    ( cd $J/crash/src$v && timeout 300 $J/crash/p$v/.lake/build/bin/leanui-server-tests > $J/crash/run_${v}_$i.log 2>&1; echo "$v $i exit $?" )
  done
done
