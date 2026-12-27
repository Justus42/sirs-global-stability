#!/usr/bin/env bash
# Counter-checks for SIRS.ProtectionSpread. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.ProtectionSpread.Main`. Works on copies in a temporary folder.
# "unchanged" must pass, "gap" and "axiom" must compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/ProtectionSpread
ALL="Sequence Transform Infectivity Solve Variation Sharp Gamma Statement Protection Wave Main"
# run NAME PERL_SCRIPT CHANGED_FILE   (compiles from the changed file on)
run() {
  local name=$1 script=$2 file=$3 d=$T/$1 r="" m src o order
  order=$(echo "$ALL" | sed "s/.*\b$file\b/$file/")
  mkdir -p "$d/src/$A" "$d/lib/SIRS/AgeStructure"
  cp -r "$L/.lake/build/lib/lean/$A" "$L/.lake/build/lib/lean/SIRS/InfectionAge" "$L/.lake/build/lib/lean/SIRS/FixedProtection" "$d/lib/SIRS/"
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
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110);"; break; fi
  done
  echo "$name:$r"
  case $name in unchanged|gap|axiom)
    lean --run scripts/AxiomAudit.lean \
      $(ls SIRS/InfectionAge/Statement.lean SIRS/FixedProtection/Statement.lean "$A"/*.lean | sed 's/\.lean$//; s#/#.#g') > "$d/audit" 2>&1
    echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit" | cut -c1-160 | head -12 ;;
  esac
}
S=Statement
( run unchanged '' Sequence
  run gap 's/(theorem exists_wave .*?:= by\n).*?(\nend Coeffs)/$1  sorry\n$2/s' Solve
  run axiom 's/theorem second_moment (.*?) := by\n.*?(\nend SIRS\.ProtectionSpread)/axiom second_moment $1\n$2/s' Variation
  run bound-0.4835 's/0\.4834 < √/0.4835 < √/' $S
  run variation-up-to-0.49 's/variation μ ≤ 0\.4834/variation μ ≤ 0.49/' $S
  run gamma-shape-2 's/∀ k > 2, ∀ r > 0/∀ k ≥ 2, ∀ r > 0/' $S ) > "$T/1" 2>&1 &
( run gamma-other-variation 's/variation \(gammaMeasure k r\) = 1 \/ √k/variation (gammaMeasure k r) = 1 \/ k/' $S
  run larger-wave-bound 's/1 \+ 2 \* ω \* mean μ/1 + 3 * ω * mean μ/' $S
  run half-period 's/HasWave μ R \(2 \* Real\.pi \/ ω\)\n\n\/-- \*\*Little/HasWave μ R (Real.pi \/ ω)\n\n\/-- **Little/' $S
  run bound-without-sine-condition 's/SineCondition μ → √/√/' $S
  run infinite-variance-allowed 's/Integrable \(fun x => x \^ 2\) μ → variation/variation/' $S
  run R0-equal-1 's/∀ R, 1 < R → R < waveBound/∀ R, 1 ≤ R → R < waveBound/' $S ) > "$T/2" 2>&1 &
( run infectivity-below-protection 's/∃ C, ∀ a, 0 ≤ a → lam a ≤ C \* Q a/∀ a, 0 ≤ a → lam a ≤ Q a/' $S
  run past-of-other-phase 's/J₀ u = S \(u \+ p\) \* F \(u \+ p\)/J₀ u = S (u + p \/ 2) * F (u + p \/ 2)/' $S
  run protection-reversed 's/μ\.real \(Ioi a\)/μ.real (Iio a)/' $S
  run sharp-below-bound 's/variation μ = √\(Real\.pi \^ 2 \/ 8 - 1\)/variation μ < √(Real.pi ^ 2 \/ 8 - 1)/' $S
  run waves-without-negative-sine 's/∀ ω > 0, ∫ x, Real\.sin \(ω \* x\) ∂μ < 0 →/∀ ω > 0,/' $S ) > "$T/3" 2>&1 &
wait; cat "$T/1" "$T/2" "$T/3"
