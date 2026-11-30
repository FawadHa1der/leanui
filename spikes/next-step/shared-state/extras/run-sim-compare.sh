#!/bin/bash
# native vs wasm64 (Node 24) on the same seeds: same output, hash included?
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/spike-shared-state-replay
N24=$S/iris/lean-threads/ext/emsdk/node/24.19.0_64bit/bin/node
for seed in 1 2 3; do
  t0=$(date +%s.%N); $W/repo/.lake/build/bin/leanui-sync-sim 1000 1000 $seed > $W/out/sim-native-seed$seed.txt; e1=$?; t1=$(date +%s.%N)
  (cd $W/out/sim64 && $N24 sim.js 1000 1000 $seed > $W/out/sim-wasm64-seed$seed.txt); e2=$?; t2=$(date +%s.%N)
  same=$(cmp -s $W/out/sim-native-seed$seed.txt $W/out/sim-wasm64-seed$seed.txt && echo identical || echo DIFFERENT)
  echo "seed $seed native exit $e1 $(echo "$t1 - $t0" | bc) s; wasm64 exit $e2 $(echo "$t2 - $t1" | bc) s; outputs $same; $(tail -1 $W/out/sim-native-seed$seed.txt)"
done
