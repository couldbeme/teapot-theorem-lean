#!/bin/zsh
# Rebuild of this copy without lake: compiles every file with `lean` against an existing Mathlib build.
# Usage: MATHLIB_LEAN_PATH=<colon-separated lib dirs of a built Mathlib v4.35.0> ./build_local.sh
# Writes build/ and logs/. The supported route for a fresh clone is `lake exe cache get && lake build`.
cd "$(dirname "$0")"; P=$PWD
LEAN=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
export LEAN_PATH="$MATHLIB_LEAN_PATH:$P/build"
mkdir -p build/RouchePort build/TeapotBridge build/KC logs; : > logs/build.txt
c() { m=$1; f=${m//.//}; s=$(date +%s); $LEAN --root=$P -o build/$f.olean -i build/$f.ilean $f.lean > logs/${m}.out 2>&1; rc=$?
      echo "$m exit=$rc seconds=$(( $(date +%s)-s ))" >> logs/build.txt; return $rc; }
for m in RouchePort.AnalyticDiskZeroCount RouchePort.AnalyticRouche RouchePort TeapotBridge.UpperCore TeapotBridge.Bridge TeapotBridge.ArcCheck TeapotBridge.Winding TeapotBridge.Count TeapotBridge.Composed TeapotBridge.Walk TeapotBridge.Segment TeapotBridge.Upper TeapotBridge.UpperCert; do
  c $m || { echo "STOPPED at $m" >> logs/build.txt; exit 1; }
done
for b in B01 B02 B03 B04 B05 B06 B07 B08 B09 B10 B11; do
  while [ $(jobs -r | wc -l) -ge 8 ]; do sleep 5; done
  c KC.$b &
done
wait
c KC.Assembly; echo "BUILD-DONE" >> logs/build.txt
