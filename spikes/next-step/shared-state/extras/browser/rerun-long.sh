#!/bin/bash
W=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay
export PLAYWRIGHT_BROWSERS_PATH=/opt/pw-browsers; cd $W/browser; mkdir -p $W/out/final-rerun-long
for seed in 6 7 10; do LONG=1 /opt/node22/bin/node three-tabs.cjs 5386 $seed 600 > $W/out/final-rerun-long/lean-long.seed$seed.log 2>&1; echo "lean-long (fixed wait) seed $seed exit $? checks $(grep -c '^ok' $W/out/final-rerun-long/lean-long.seed$seed.log) failed $(grep -c '^FAIL' $W/out/final-rerun-long/lean-long.seed$seed.log)"; done
echo done
