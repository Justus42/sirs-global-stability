#!/usr/bin/env bash
# Counter-checks for pull request 350. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.AgeStructure.ShortMain`. Works on copies in a temporary folder.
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
S=ShortStatement; M=ShortMain
( run unchanged '' '' "ShortStatement ShortCohort ShortMain"
  run gap 's/(theorem Cohort\.lt_of_fast .*?:= by\n).*?(\n\/-- The same without a condition)/$1  sorry\n$2/s' ShortCohort "ShortCohort $M"
  run fast-without-w 's/\(1 \+ c\) \* w t \+ \(1 \+ c⁻¹\)/(1 + c⁻¹)/' ShortCohort "ShortCohort" ) &
( run order-of-the-bounds-dropped 's/∀ γ₀ δ₀ : ℝ, δ₀ ≤ γ₀ →/∀ γ₀ δ₀ : ℝ,/' $S "$S $M"
  run plus-instead-of-minus 's/ForceAtMost I \(\(√γ₀ - √δ₀\) \^ 2\) → P\.ForceAtMost I\x27 \(\(√γ₀ - √δ₀\) \^ 2\)/ForceAtMost I ((√γ₀ + √δ₀) ^ 2) → P.ForceAtMost I\x27 ((√γ₀ + √δ₀) ^ 2)/' $S "$S $M"
  run no-bound-for-one-level 's/P\.ForceAtMost I 13 → P\.ForceAtMost I\x27 13/P.ForceAtMost I 13/' $S "$S $M" ) &
( run fourteen 's/P\.ForceAtMost I 13 → P\.ForceAtMost I\x27 13/P.ForceAtMost I 14 → P.ForceAtMost I\x27 14/' $S "$S $M"
  run twice-gamma 's|P\.pop \(3 / 2 \* γ₀\)|P.pop (2 * γ₀)|' $S "$S $M"
  run R0-equal-1-allowed 's/\(∃ r, P\.HasR0 r ∧ 1 < r\) →\n      ∃ S I R/(∃ r, P.HasR0 r ∧ 1 ≤ r) →\n      ∃ S I R/' $S "$S $M"
  run older-more-susceptible 's/P\.β a\x27 σ < P\.β a σ/P.β a σ < P.β a\x27 σ/' $S "$S $M" ) &
wait
