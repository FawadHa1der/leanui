#!/bin/bash
# The browser tests with the final build: Lean sequencer (300 ms poll) x 3 seeds, Lean sequencer (long poll) x 2 seeds,
# Durable Object sequencer under local workerd x 2 seeds.
W=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-shared-state-replay
export PLAYWRIGHT_BROWSERS_PATH=/opt/pw-browsers
cd $W/browser; mkdir -p $W/out/final
for seed in 1 2 3; do /opt/node22/bin/node three-tabs.cjs 5381 $seed 600 > $W/out/final/lean-poll.seed$seed.log 2>&1; echo "lean-poll seed $seed exit $? checks $(grep -c '^ok' $W/out/final/lean-poll.seed$seed.log) failed $(grep -c '^FAIL' $W/out/final/lean-poll.seed$seed.log)"; done
for seed in 6 7 10; do LONG=1 /opt/node22/bin/node three-tabs.cjs 5386 $seed 600 > $W/out/final/lean-long.seed$seed.log 2>&1; echo "lean-long seed $seed exit $? checks $(grep -c '^ok' $W/out/final/lean-long.seed$seed.log) failed $(grep -c '^FAIL' $W/out/final/lean-long.seed$seed.log)"; done
for seed in 5 8; do rm -rf $W/edge/do; mkdir -p $W/edge/do; MODE=workerd /opt/node22/bin/node three-tabs.cjs 5385 $seed 600 > $W/out/final/workerd-poll.seed$seed.log 2>&1; echo "workerd-poll seed $seed exit $? checks $(grep -c '^ok' $W/out/final/workerd-poll.seed$seed.log) failed $(grep -c '^FAIL' $W/out/final/workerd-poll.seed$seed.log)"; done
for seed in 9; do MODE=fast /opt/node22/bin/node three-tabs.cjs 5387 $seed 600 > $W/out/final/lean-fast-poll.seed$seed.log 2>&1; echo "lean-fast-poll seed $seed exit $? checks $(grep -c '^ok' $W/out/final/lean-fast-poll.seed$seed.log) failed $(grep -c '^FAIL' $W/out/final/lean-fast-poll.seed$seed.log)"; done
echo done
