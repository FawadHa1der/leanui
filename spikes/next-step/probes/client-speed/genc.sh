#!/bin/bash
# generate C for missing Std modules with the native lean 4.34.0
W="$1"; TC=~/.elan/toolchains/leanprover--lean4---v4.34.0
cd $TC/src/lean
gen() { m=$1; f=$(echo $m | tr . /).lean; o=$W/stdc/$(echo $m | tr . /).c; mkdir -p $(dirname $o); [ -f $o ] || $TC/bin/lean -Ddebug.proofAsSorry=true -c $o $f > $W/stdc/$m.log 2>&1 || echo "FAIL $m"; }
export -f gen; export W TC
cat $W/missing.txt | xargs -P 4 -I{} bash -c 'gen {}'
echo done
