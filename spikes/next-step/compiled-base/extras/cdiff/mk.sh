#!/bin/bash
# mk.sh <base|fix|inc> <lean version>: build the differential test against that source tree's LeanUI/Patch.lean
W=/tmp/claude-0/-home-user-leanui/7771372d-547e-5cc1-a748-4c311414ae82/scratchpad/next-step/spike-compiled-base
SRC=$1; V=$2; D=$W/cdiff/$SRC-$V; L=$HOME/.elan/toolchains/leanprover--lean4---v$V/bin
mkdir -p $D && cd $D
echo "leanprover/lean4:v$V" > lean-toolchain
cat > lakefile.toml <<T
name = "cdiff"
defaultTargets = ["cdiff"]
[[lean_lib]]
name = "LeanUIPatch"
srcDir = "$W/src-$SRC"
roots = ["LeanUI.Patch", "LeanUI.Html"]
[[lean_exe]]
name = "cdiff"
srcDir = "$W/cdiff/src"
root = "CDiff"
T
$L/lake build > build.log 2>&1; echo "$SRC-$V build rc=$?"; grep -E "error|warning" -A4 build.log | head -30
