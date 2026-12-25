#!/usr/bin/env bash
# Counter-checks for pull request 271. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.AgeStructure.Main`. Works on copies in a temporary folder.
# Each line changes one place in one file and compiles the six files up to the first error.
# "unchanged" must pass, "sorry" must compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
D=AgeStructure

# run NAME CHANGED_FILE PERL_SCRIPT
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m src o
  mkdir -p "$d/src/SIRS/$D" "$d/lib/SIRS/$D"
  export LEAN_PATH=$d/lib:$PKG
  for m in Statement Cohort Pressure Assumptions Reproduction Main; do
    src=$d/src/SIRS/$D/$m.lean; o=$d/lib/SIRS/$D/$m
    cp "SIRS/$D/$m.lean" "$src"
    if [ "$m" = "$file" ]; then
      perl -0pi -e "$script" "$src"
      if cmp -s "SIRS/$D/$m.lean" "$src"; then echo "$name: CHANGED NOTHING"; return; fi
    fi
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [ "$name" = sorry ]; then
    lean --run scripts/AxiomAudit.lean SIRS.$D.{Statement,Cohort,Pressure,Assumptions,Reproduction,Main} \
      > "$d/audit" 2>&1; echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit" | grep -E 'counterexample|not_uniq|r0_lt'
  fi
}

S=Statement
( run unchanged '' ''
  run no-loss-of-immunity $S 's/(δ a := if 21 ≤ a ∧ a < 22 then )10/${1}0/'
  run equal-susceptibility $S 's/then 2000 else 1\)/then 1 else 1)/'
  run R0-above-10.1 $S 's/10 < r ∧ r < 10\.001/10.1 < r ∧ r < 10.2/'
  run R0-below-10.00001 $S 's/r < 10\.001/r < 10.00001/' ) &
( run sorry Reproduction 's/(theorem r0_lt : r0 < 10\.001 := by\n).*?\n\n/$1  sorry\n\n/s'
  run no-deaths $S 's/else 1 \/ \(27 - a\)/else 0/'
  run wrong-birth-rate $S 's/m _ := 2 \/ 51/m _ := 2 \/ 50/'
  run everybody-infects $S 's/∀ σ ∈ Ioo \(P\.ω - d\) P\.ω, c ≤/∀ σ ∈ Ioo 0 P.ω, c ≤/'
  run no-exempt-ages $S 's/F\.Finite ∧ ∀ a ∈/F = ∅ ∧ ∀ a ∈/'
  run claim-only-without-loss $S 's/(def UniquenessClaim : Prop :=\n  ∀ P : Params, )/$1(∀ a, P.δ a = 0) → /' ) &
( run survival-one-at-the-end $S 's/if a < P\.ω then (Real\.exp \(-∫ σ in 0\.\.a, P\.μ σ\)) else 0/$1/'
  run second-pressure-1-1000 Pressure 's/1 \/ 400/1 \/ 1000/g'
  run fourth-pressure-one-half Pressure 's/pressure 8 < 8/pressure (1 \/ 2) < 1 \/ 2/'
  run pressures-in-wrong-order $S 's/P\.force I₂ a < P\.force I₃ a/P.force I₃ a < P.force I₂ a/'
  run claim-only-equal-births $S 's/EqOn S S\x27 \(Icc 0 P\.ω\) ∧ EqOn I I\x27 \(Icc 0 P\.ω\) ∧ EqOn R R\x27 \(Icc 0 P\.ω\)/S 0 = S\x27 0/' ) &
wait
