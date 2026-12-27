#!/usr/bin/env bash
# Counter-checks for pull request 371. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.InfectionAge.Controls`. Works on copies in a temporary folder.
# "unchanged" must pass, "gap" and "axiom" must compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/InfectionAge
ALL="Statement Inequality Energy Core Kernel Existence Convergence Main Controls"
# run NAME PERL_SCRIPT CHANGED_FILE   (compiles from the changed file on)
run() {
  local name=$1 script=$2 file=$3 d=$T/$1 r="" m src o order
  order=$(echo "$ALL" | sed "s/.*\b$file\b/$file/")
  mkdir -p "$d/src/$A" "$d/lib/$A" "$d/lib/SIRS/AgeStructure"
  cp "$L/.lake/build/lib/lean/$A"/* "$d/lib/$A/"
  cp "$L/.lake/build/lib/lean/SIRS/AgeStructure/AEDeriv".* "$d/lib/SIRS/AgeStructure/"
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
  case $name in unchanged|gap|axiom)
    lean --run scripts/AxiomAudit.lean SIRS.AgeStructure.AEDeriv $(ls "$A"/*.lean | sed 's/\.lean$//; s#/#.#g') > "$d/audit" 2>&1
    echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit" | cut -c1-160 | head -12 ;;
  esac
}
S=Statement
( run unchanged '' Statement
  run gap 's/(theorem gap_nonneg .*?:= by\n).*?(\ntheorem gap_eq_zero)/$1  sorry\n$2/s' Inequality
  run axiom 's/theorem gap_nonneg (.*?) := by\n.*?(\ntheorem gap_eq_zero)/axiom gap_nonneg $1\n$2/s' Inequality
  run start-without-infection 's/A\.Valid → A\.Infected → ∀ y z F/A.Valid → ∀ y z F/' $S
  run lemma-A-other-constant 's/\(1 - ρ\) \* Real\.log \(S \/ ρ\) \+ \(1 - ρ\)/(1 - ρ) * Real.log (S \/ ρ) + 2 * (1 - ρ)/g' Inequality ) > "$T/1" 2>&1 &
( run R0-equal-1-allowed 's/1 < P\.R0 →\n    IsEquilibrium/1 ≤ P.R0 →\n    IsEquilibrium/' $S
  run other-susceptible-limit 's/\(𝓝 \(1 \/ P\.R0\)\)/(𝓝 (2 \/ P.R0))/' $S
  run second-equilibrium-without-F-nonzero 's/IsEquilibrium P y z F → F ≠ 0 →/IsEquilibrium P y z F →/' $S
  run duration-wrong 's/\(P\.c \+ P\.d \+ P\.m\) \/ \(\(P\.c/(P.c + P.d) \/ ((P.c/' $S
  run lifelong-protection-allowed 's/d_pos : 0 < P\.d/d_pos : 0 ≤ P.d/' $S ) > "$T/2" 2>&1 &
( run deaths-missing-in-kernel 's/Real\.exp \(-P\.m \* a\) \* P\.lam a/P.lam a/' $S
  run deaths-missing-in-first-stage 's/\* F s - \(P\.c \+ P\.m\) \* y s/* F s - P.c * y s/' $S
  run infected-means-first-stage 's/¬ ∀ᵐ t ∂volume\.restrict \(Ioi 0\), A\.F₀ t = 0/0 < A.y₀/' $S
  run second-stage-missing-in-stillProtected 's/P\.c \* Real\.exp \(-P\.c \* s\) \* Real\.exp \(-P\.d \* \(a - s\)\)/0/' $S
  run infectivity-unbounded 's/P\.lam a ≤ C \* P\.stillProtected a/P.lam a ≤ C * P.stillProtected a + P.lam a/' $S ) > "$T/3" 2>&1 &
wait; cat "$T/1" "$T/2" "$T/3"
