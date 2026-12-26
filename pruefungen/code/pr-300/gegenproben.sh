#!/usr/bin/env bash
# Counter-checks for pull request 300. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.AgeStructure.LevelStartsMain`. Works on copies in a temporary folder.
# Each line changes the statement by a perl script, then compiles statement and proof.
# "unchanged" must pass, all others must fail. (Same method as code/pr-273/gegenproben.sh.)
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/AgeStructure; F=LevelStartsStatement
run() {
  local name=$1 script=$2 d=$T/$1 r="" m
  mkdir -p "$d/src/$A" "$d/lib/$A"; cp "$L/.lake/build/lib/lean/$A"/* "$d/lib/$A/"
  export LEAN_PATH=$d/lib:$PKG
  cp "$A"/LevelStarts{Statement,Main}.lean "$d/src/$A/"; rm -f "$d/lib/$A"/LevelStarts*
  [ -z "$script" ] || perl -0pi -e "$script" "$d/src/$A/$F.lean"
  if [ -n "$script" ] && cmp -s "$A/$F.lean" "$d/src/$A/$F.lean"; then echo "$name: CHANGED NOTHING"; return; fi
  for m in $F LevelStartsMain; do
    if lean -R "$d/src" -o "$d/lib/$A/$m.olean" -i "$d/lib/$A/$m.ilean" "$d/src/$A/$m.lean" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110)"; break; fi
  done
  echo "$name:$r"
}
( run unchanged ''
  run bound-attained 's/ε < 1 \/ 1100/ε ≤ 1 \/ 1100/' ) &
( run high-bound-larger 's/ε < 1 \/ 7/ε < 1 \/ 6/'
  run distance-0-allowed 's/∀ ε > 0, ε < 1 \/ 7/∀ ε ≥ 0, ε < 1 \/ 7/' ) &
( run infected-not-compared 's/ ∧ \|I₀ a - I\x27 a\| ≤ ε \* P\.pop a//'
  run low-start-tends-to-high-level 's/ε < 1 \/ 1100 →\n        \(levelRates B\)\.AttractsStarts ε S₁ I₁ R₁/ε < 1 \/ 1100 →\n        (levelRates B).AttractsStarts ε S₂ I₂ R₂/' ) &
wait
