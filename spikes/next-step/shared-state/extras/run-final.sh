#!/bin/bash
# Everything measured, once, with the final build, one thing at a time.
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/spike-shared-state-replay
date
$W/browser/run-all.sh
for BIN in leanui-together leanui-together-fast; do export BIN
echo "--- load $BIN"; (cd $W/load && /opt/node22/bin/node load.cjs 5390)
echo "--- stress $BIN"; (cd $W/load && /opt/node22/bin/node stress.cjs 32 400; echo "stress exit $?")
done; unset BIN
echo "--- parked"; (cd $W/load && /opt/node22/bin/node parked.cjs)
echo "--- sim"; $W/run-sim-compare.sh
date; echo ALL-DONE
