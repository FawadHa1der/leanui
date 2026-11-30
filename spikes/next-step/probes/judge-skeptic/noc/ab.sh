#!/bin/bash
# Interleaved A/B of leanui-perf: main build (inline C) vs scratch build (Lean bodies). Lazy-rows table only.
A=/home/user/leanui/.lake/build/bin/leanui-perf
B=$1
R=${2:-7}
for i in $(seq 1 $R); do
  taskset -c 2 $A | sed -n 2,10p | awk -v r=$i '{print "C", r, $1, $2}'
  taskset -c 2 $B | sed -n 2,10p | awk -v r=$i '{print "L", r, $1, $2}'
done
