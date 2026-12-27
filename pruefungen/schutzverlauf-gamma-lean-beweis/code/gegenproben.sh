#!/usr/bin/env bash
# Counter-checks for SIRS.GammaProtection. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.GammaProtection.Border`. Works on copies in a temporary folder.
# "unchanged" must pass, "gap" and "axiom" must compile and be reported by the axiom audit, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/GammaProtection
ALL="Kaluza Law Existence Core Convergence SmallShape MiddleShape GammaLaw Statement Bridge Main Border"
# run NAME PERL_SCRIPT CHANGED_FILE   (compiles from the changed file on)
run() {
  local name=$1 script=$2 file=$3 d=$T/$1 r="" m src o order
  order=$(echo "$ALL" | sed "s/.*\b$file\b/$file/")
  mkdir -p "$d/src/$A" "$d/lib/SIRS/AgeStructure"
  for m in GammaProtection ProtectionSpread FixedProtection InfectionAge; do cp -r "$L/.lake/build/lib/lean/SIRS/$m" "$d/lib/SIRS/"; done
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
    lean --run scripts/AxiomAudit.lean $(ls "$A"/*.lean SIRS/ProtectionSpread/*.lean SIRS/FixedProtection/{Statement,Compare}.lean \
      SIRS/InfectionAge/*.lean SIRS/AgeStructure/AEDeriv.lean | sed 's/\.lean$//; s#/#.#g') > "$d/audit" 2>&1
    echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit" | cut -c1-160 | head -12 ;;
  esac
  rm -rf "$d"
}
S=Statement; G=GammaLaw
( run unchanged '' Kaluza
  run gap 's/(theorem memory_falling .*?:= by\n).*?(\ntheorem dens_cont)/$1  sorry\n$2/s' $G
  run axiom 's/theorem memory_falling (.*?) := by\n.*?(\ntheorem dens_cont)/axiom memory_falling $1\n$2/s' $G
  run settling-up-to-shape-3 's/(def Settling : Prop :=\n  ∀ k > 0, )k ≤ 2/$1k ≤ 3/' $S
  run no-wave-up-to-shape-3 's/(def NoWave : Prop := ∀ k > 0, )k ≤ 2/$1k ≤ 3/' $S
  run settling-without-infection 's/ → Infected lam J₀ →\n/ →\n/' $S ) > "$T/1" 2>&1 &
( run settling-for-small-R0 's/(def Settling.*?)1 < R0 lam/$1 0 < R0 lam/s' $S
  run other-limit-of-F 's/\(R0 lam - 1\) \/ \(k \/ r\)\)\)/(R0 lam - 1) \/ (k * r)))/' $S
  run other-limit-of-S 's/𝓝 \(1 \/ R0 lam\)/𝓝 (1 - 1 \/ R0 lam)/' $S
  run other-variation 's/variation \(gammaMeasure k r\) = 1 \/ √k/variation (gammaMeasure k r) = 1 \/ k/' $S
  run other-border-of-variation 's/k ≤ 2 ↔ 1 \/ √2/k ≤ 2 ↔ 1 \/ 2/' $S
  run equilibrium-without-F-nonzero 's/ ∧ F ≠ 0\) ↔/) ↔/' $S ) > "$T/2" 2>&1 &
( run always-S-below-1 's/S t ≤ 1 ∧ 0 ≤ F t/S t < 1 ∧ 0 ≤ F t/' $S
  run shape-2-with-half-rate 's/stillProtected \(gammaMeasure 2 r\) a =/stillProtected (gammaMeasure 2 (r \/ 2)) a =/' $S
  run example-more-protected 's/J₀ u < 1/J₀ u < 0/' $S
  run other-memory 's/- 2 \/ r \* still/- 1 \/ r * still/' $G
  run quotients-up-to-shape-2 's/(theorem gamma_quotients \(hk : 0 < k\) \(hk1 : k ≤ )1/$1 2/' $G
  run weights-without-error 's/-\(3 \* A \* ∑/-(0 * A * ∑/' Kaluza
  run border-below-2 's/\(k ≤ 2 ↔ ∀ R/(k < 2 ↔ ∀ R/' Border
  run border-other-variation 's/↔ 1 \/ √2 ≤/↔ 1 \/ 2 ≤/' Border ) > "$T/3" 2>&1 &
wait; cat "$T/1" "$T/2" "$T/3"
