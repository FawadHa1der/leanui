#!/bin/bash
# suites.sh: run the native suites of each build from its own tree; one line per run: tree, test, run, exit status, seconds
W=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-compiled-base
mkdir -p $W/suite-logs
run() { d=$1; t=$2; i=$3; ( cd $W/$d && s=$(date +%s.%N); timeout 600 ./.lake/build/bin/$t > $W/suite-logs/$d.$t.$i.log 2>&1; rc=$?; e=$(date +%s.%N); echo "$d $t run$i exit=$rc secs=$(echo "$e - $s" | bc | cut -c1-6) last='$(tail -1 $W/suite-logs/$d.$t.$i.log | cut -c1-60)'" ); }
for i in 1 2 3 4 5 6 7 8 9 10 11 12; do for d in b36-base b36-fix b34-fix; do run $d leanui-server-tests $i; done; done
for d in b34-fix b36-fix b36-base b34-base; do for t in leanui-tests leanui-todomvc-tests leanui-kit-tests leanui-props; do run $d $t 1; done; done
run b34-fix leanui-editor-tests 1
