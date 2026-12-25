#!/usr/bin/env bash
# Counter-checks for pull request 248. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.ImmuneBirths.Example`. Works on copies in a temporary folder.
# Each line changes one place in one file and compiles all eight files up to the first error.
# "unchanged" must pass, "sorry" must compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
D=ImmuneBirths

# run NAME CHANGED_FILE PERL_SCRIPT
run() {
  local name=$1 file=$2 script=$3 d=$T/$1 r="" m src o
  mkdir -p "$d/src/SIRS/$D" "$d/lib"; cp -rs "$L/.lake/build/lib/lean/." "$d/lib"; rm -rf "$d/lib/SIRS/$D"; mkdir "$d/lib/SIRS/$D"
  export LEAN_PATH=$d/lib:$PKG
  for m in Statement Reduction Dynamics LyapunovV WeakV Endemic Main Example; do
    src=$d/src/SIRS/$D/$m.lean; o=$d/lib/SIRS/$D/$m
    cp "SIRS/$D/$m.lean" "$src"
    if [ "$m" = "$file" ]; then
      perl -0pi -e "$script" "$src"
      if cmp -s "SIRS/$D/$m.lean" "$src"; then echo "$name: CHANGED NOTHING"; return; fi
    fi
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-90)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [ "$name" = sorry ]; then
    lean --run scripts/AxiomAudit.lean $(cd "$d/lib" && find SIRS \( -type f -o -type l \) -name '*.olean' | sed 's/\.olean$//; s#/#.#g' | sort) \
      > "$d/audit" 2>&1; echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit"
  fi
}

S=Statement
( run unchanged '' ''
  run no-loss-condition $S 's/0 < P\.δ₂ i \+ P\.μ i/0 ≤ P.δ₂ i + P.μ i/'
  run delta1-may-be-zero $S 's/δ₁_pos : ∀ i, 0 < P/δ₁_pos : ∀ i, 0 ≤ P/'
  run without-irreducibility $S 's/P\.W\.IsIrreducible/∀ i j, 0 ≤ P.W i j/'
  run V-weight-of-x-without-births LyapunovV 's/\(P\.γ (i|k\.1) \+ P\.μ \1\) \* \(e\.z₁ \1 \+ e\.z₂ \1\)(\s*)\/ \(P\.γ/P.γ $1 * (e.z₁ $1 + e.z₂ $1)$2\/ (P.γ/g' ) &
( run sorry LyapunovV 's/(theorem mixLoss_nonneg .*?≤ mixLoss P e s i :=\n).*?\n\n/$1  sorry\n\n/s'
  run R0-without-deaths $S 's/P\.W i j \/ \(P\.γ j \+ P\.μ j\)/P.W i j \/ P.γ j/'
  run every-start-to-endemic $S 's/\(ImmuneStages\.infected \(Fin n\)\)/Set.univ/'
  run second-stage-without-deaths $S 's/P\.δ₁ i \* s\.z₁ i - \(P\.δ₂ i \+ P\.μ i\) \* s\.z₂ i/P.δ₁ i * s.z₁ i - P.δ₂ i * s.z₂ i/'
  run y-fixed-also-for-lifelong LyapunovV 's/\(0 < P\.δ₂ i → s\.y i = e\.y i\) := by/(0 ≤ P.δ₂ i → s.y i = e.y i) := by/' ) &
( run every-state-admissible $S 's/\(ImmuneStages\.admissible \(Fin n\)\)/Set.univ/'
  run weak-convergence-without-stability WeakV 's/    \(hstab : StableIn F C\.adm e\)\n//'
  run V-may-increase WeakV 's/\(hle : ∀ s ∈ C\.inner, C\.Vdot F w e s ≤ 0\)\n    \(hstab/(hle : ∀ s ∈ C.inner, C.Vdot F w e s ≤ 1)\n    (hstab/'
  run extinction-any-R0 Main 's/\(hR : P\.R0 ≤ 1\) :\n    StableIn/(hR : P.R0 ≤ 2) :\n    StableIn/' ) &
wait
