#!/bin/bash
# interleaved rounds of the repo's own tests/browser/bench.mjs (copied to scratch) over the build variants
S=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad; W=$S/next-step/client-speed
export LEANUI_PLAYWRIGHT_FROM=/opt/node22/lib/package.json PLAYWRIGHT_BROWSERS_PATH=/opt/pw-browsers
cd $W/repo; mkdir -p $W/browser
for r in 1 2 3; do
  for v in bench-today bench-ndebug bench-ndebug-fa bench32-ndebug bench32-ndebug-fa; do
    impls=leanui; [ $v = bench-today ] && impls=leanui,vanilla
    /opt/node22/bin/node tests/browser/bench.mjs --cpu-only --impls $impls --leanui-dir dist/$v --runs 7 --json $W/browser/$v.$r.json > $W/browser/$v.$r.log 2>&1 || echo "FAIL $v $r"
  done
  echo "round $r done $(date +%T)"
done
