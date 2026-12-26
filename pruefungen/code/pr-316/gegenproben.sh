#!/usr/bin/env bash
# Counter-checks for pull request 316. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.AgeStructure.SharpMain`. Works on copies in a temporary folder.
# "unchanged" must pass, "gap" must compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/AgeStructure
# run NAME PERL_SCRIPT CHANGED_FILE "FILES TO COMPILE, IN ORDER"
run() {
  local name=$1 script=$2 file=$3 order=$4 d=$T/$1 r="" m src o
  mkdir -p "$d/src/$A" "$d/lib/$A"; cp "$L/.lake/build/lib/lean/$A"/* "$d/lib/$A/"
  export LEAN_PATH=$d/lib:$PKG
  for m in $order; do cp "$A/$m.lean" "$d/src/$A/"; rm -f "$d/lib/$A/$m".*; done
  if [ -n "$script" ]; then
    perl -0pi -e "$script" "$d/src/$A/$file.lean"
    if cmp -s "$A/$file.lean" "$d/src/$A/$file.lean"; then echo "$name: CHANGED NOTHING"; return; fi
  fi
  for m in $order; do
    src=$d/src/$A/$m.lean; o=$d/lib/$A/$m
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [ "$name" = gap ]; then
    lean --run scripts/AxiomAudit.lean $(ls "$A"/*.lean | sed 's/\.lean$//; s#/#.#g') > "$d/audit" 2>&1
    echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit" | head -20
  fi
}
S=SharpStatement; M=SharpMain
( run unchanged '' '' "SharpStatement SharpCohort SharpBalance SharpRates SharpMain"
  run factor-2-itself 's/∀ c > 2, ∀ δ₀/∀ c ≥ 2, ∀ δ₀/' $S "$S $M"
  run births-too-few 's|m _ := 2 / \(T|m _ := 1 / (T|' SharpRates "SharpRates $M" ) &
( run gap 's/(theorem stage_two .*?:= by\n).*?(\n\/-! ### The third step)/$1  sorry\n$2/s' SharpCohort "SharpCohort SharpRates $M"
  run threshold-3 's/UniquenessClaimUpTo c ↔ c ≤ 2/UniquenessClaimUpTo c ↔ c ≤ 3/' $S "$S $M"
  run threshold-below-2 's/UniquenessClaimUpTo c ↔ c ≤ 2/UniquenessClaimUpTo c ↔ c < 2/' $S "$S $M" ) &
( run lifespan-prescribed 's/P\.B = B ∧/P.ω = B ∧/' $S "$S $M"
  run immunity-never-lost 's/∀ δ₀ > 0/∀ δ₀ ≥ 0/' $S "$S $M"
  run R0-above-2 's/1 < r\) ∧ P\.Three/2 < r) ∧ P.Three/' $S "$S $M"
  run third-step-without-2w 's/(theorem stage_three .*?)2 \* w < g/$1w < g/s' SharpCohort "SharpCohort" ) &
wait
