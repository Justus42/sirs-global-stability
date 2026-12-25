#!/usr/bin/env bash
# Counter-checks for pull request 273. Usage: gegenproben.sh PATH/TO/lean
# Needs a finished `lake build SIRS.AgeStructure.ConvergenceMain`. Works on copies in a temporary folder.
# Each line changes the files by one perl script, then compiles the listed modules in order until one fails.
# "unchanged" must pass, "gap" and "gap2" must compile and be reported by the axiom audit, "PASSES-..." must
# compile, all others must fail.
set -uo pipefail
L=$(cd "$1" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$L"
PKG=$(ls -d "$L"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)
A=SIRS/AgeStructure

# run NAME PERL_SCRIPT "CHANGED FILES" MODULE...
run() {
  local name=$1 script=$2 files=$3 d=$T/$1 r="" m src o; shift 3
  mkdir -p "$d/src/$A" "$d/lib/$A"; cp "$L/.lake/build/lib/lean/$A"/* "$d/lib/$A/"
  export LEAN_PATH=$d/lib:$PKG
  for m in $files; do
    cp "$A/$m.lean" "$d/src/$A/"; perl -0pi -e "$script" "$d/src/$A/$m.lean"
    if cmp -s "$A/$m.lean" "$d/src/$A/$m.lean"; then echo "$name: CHANGED NOTHING in $m"; return; fi
  done
  for m in "$@"; do rm -f "$d/lib/$A/$m".*; done
  for m in "$@"; do
    src=$d/src/$A/$m.lean; o=$d/lib/$A/$m; [ -e "$src" ] || cp "$A/$m.lean" "$src"
    if lean -R "$d/src" -o "$o.olean" -i "$o.ilean" "$src" > "$d/out" 2>&1; then r+=" $m ok;"
    else r+=" $m FAILS: $(grep -m1 error "$d/out" | sed 's#.*/##' | cut -c1-110)"; break; fi
  done
  echo "$name:$r"
  if [ "$name" = unchanged ] || [[ "$name" = gap* ]]; then
    lean --run scripts/AxiomAudit.lean SIRS.AgeStructure.{Statement,UniqueStatement,AEDeriv,Response,Compare,Balance,Operator,Equilibrium,UniqueMain,Main,Cohort,Pressure,Assumptions,Reproduction,ConvergenceStatement,Flow,Solution,ConvergenceMain} \
      > "$d/audit" 2>&1; echo "$name: audit exit $?"; grep -v 'axioms used' "$d/audit"
  fi
}

U=UniqueStatement
ALL="$U AEDeriv Response Compare Balance Operator Equilibrium UniqueMain"
C=ConvergenceStatement
REST="$C Solution ConvergenceMain"
( run unchanged '' '' $ALL $C Flow Solution ConvergenceMain
  run gap 's/(theorem abs_lt [^\n]*\n[^\n]*:= by\n).*?(\nend Response)/$1  sorry\n$2/s' Response Response Compare Balance Operator Equilibrium UniqueMain
  run no-rate-condition 's/P\.γ a ≤ 2 \* P\.δ a/P.γ a ≤ P.γ a + 0 * P.δ a/' $U $U Equilibrium UniqueMain
  run three-instead-of-two-statement 's/P\.γ a ≤ 2 \* P\.δ a/P.γ a ≤ 3 * P.δ a/' $U $U Equilibrium UniqueMain ) &
( run three-instead-of-two-lemma 's/slow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 \* w t/slow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 3 * w t/' Response Response
  run no-extinction-up-to-two 's/\(r ≤ 1 → ∀ S I R/(r ≤ 2 → ∀ S I R/' $U $U Equilibrium UniqueMain
  run existence-at-R0-equal-1 's/\(1 < r → ∃ S I R/(1 ≤ r → ∃ S I R/' $U $U Equilibrium UniqueMain
  run not-absolutely-continuous 's/AbsolutelyContinuousOnInterval ([SIR]) 0 a/ContinuousOn $1 (Icc 0 a)/g' $U $U Equilibrium UniqueMain
  run newborn-may-be-immune 's/newborn : I 0 = 0 ∧ R 0 = 0/newborn : I 0 = 0 ∧ 0 ≤ R 0/' $U $U Equilibrium UniqueMain ) &
( run helper-forcing-unbounded 's/\(hD : ∀ t, \|φ t\| ≤ D\)/(hD : ∀ t, 0 ≤ |φ t| + 0 * D)/' AEDeriv AEDeriv
  run helper-forcing-not-measurable 's/\(hφ : Measurable φ\)/(hφ : φ = φ)/' AEDeriv AEDeriv
  run helper-only-derivative 's/AbsolutelyContinuousOnInterval f a b ∧ ∀ᵐ/ContinuousOn f (Icc a b) ∧ ∀ᵐ/' AEDeriv AEDeriv
  run helper-rate-unbounded 's/le : ∀ t, f t ≤ C/le : ∀ t, f t ≤ C + f t/' AEDeriv AEDeriv
  run pressure-without-lower-bound 's/\(hℓ : 0 < ℓ\)/(hℓ : 0 ≤ ℓ)/' Response Response ) &
wait
# second statement, every solution settles
( run gap2 's/(theorem log_small .*?\|Real\.log \(J t \/ J₀\)\| ≤ η := by\n).*?(\n\/-- )/$1  sorry\n$2/s' Flow Flow Solution ConvergenceMain
  run PASSES-without-continuity-in-age 's/  continuous : ∀ t > 0.*?(  absolutelyContinuous)/$1/s; s/\/-- Check of the definitions.*?(end Params)/$1/s' $C $REST
  run settle-without-rate-condition 's/P\.Separable → P\.SlowRecovery →/P.Separable → True →/' $C $REST ) &
( run settle-for-every-R0 's/1 < r\)/0 < r)/' $C $REST
  run settle-without-infection 's/\(∃ t > 0, 0 < ∫ a in 0\.\.P\.ω, I t a\)/True/' $C $REST
  run settle-not-measurable 's/AEMeasurable \(([SIR]) t\) \(volume\.restrict \(Ioo 0 P\.ω\)\)/$1 t = $1 t/g; s/\/-- Check of the definitions.*?(end Params)/$1/s' $C $REST ) &
( run settle-not-absolutely-continuous 's/AbsolutelyContinuousOnInterval \((fun x => [SIR] \(c \+ x\) x)\) a b/ContinuousOn ($1) (Icc a b)/g; s/\/-- Check of the definitions.*?(end Params)/$1/s' $C $REST
  run settle-newborn-may-be-infected 's/newborn : ∀ t > 0, I t 0 = 0 ∧ R t 0 = 0/newborn : ∀ t > 0, 0 ≤ I t 0 ∧ R t 0 = 0/; s/\/-- Check of the definitions.*?(end Params)/$1/s' $C $REST
  run settle-pressure-positive-too-long 's/ht : t ∈ Ioo t₀ \(t₀ \+ T\)\) : 0 < J t/ht : t ∈ Ioo t₀ (t₀ + 2 * T)) : 0 < J t/' Flow Flow
  run settle-window-three-instead-of-two 's/(theorem compare_window.*?)g t ≤ 2 \* w t/$1g t ≤ 3 * w t/s' Flow Flow ) &
wait
