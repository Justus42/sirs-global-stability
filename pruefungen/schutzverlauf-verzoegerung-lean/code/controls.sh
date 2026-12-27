#!/usr/bin/env bash
# Changed statements or a changed reduction must make the proofs fail. Usage: controls.sh LEAN_DIR (with everything built) WORK_DIR
# Every control changes one file of SIRS/InfectionDelay, in a copy, and builds SIRS.InfectionDelay.Main.
src="$1"; w="$2"; D=SIRS/InfectionDelay
rm -rf "$w"; mkdir -p "$w/.lake" "$w/orig"
cp -r "$src"/{SIRS,SIRS.lean,lakefile.toml,lake-manifest.json,lean-toolchain} "$w/"; cp -a "$src/.lake/build" "$w/.lake/"
ln -s "$(readlink -f "$src/.lake/packages")" "$w/.lake/packages"; cd "$w"; cp $D/*.lean orig/
try() { # try accept|reject file name old new
  cp orig/*.lean $D/
  python3 -I - "$D/$2.lean" "$4" "$5" <<'P' || { echo "CONTROL BROKEN: $3"; return; }
import sys
f, old, new = sys.argv[1:]
t = open(f).read()
if t.count(old) != 1: sys.exit(1)
open(f, 'w').write(t.replace(old, new))
P
  if out=$(lake build SIRS.InfectionDelay.Main 2>&1); then r=accept; else r=reject; fi
  [ $r = "$1" ] && ok=ok || ok="UNEXPECTED"
  echo "$ok, ${r}ed: $2: $3 | $(grep -m1 -E 'error: SIRS' <<<"$out" | cut -c1-150)"
}
S=Statement; R=Reduction
try accept $S 'control of the controls: only a comment changed' 'The data of the model, in the letters of the paper.' 'The data of the model, in the letters of the paper!'
try reject $S 'the population may start with any size' 'size : A.S₀ + A.I₀ 0 + A.R₀ = P.B / P.μ' 'size : True'
try reject $S 'Settling without 0 < δ' $'def Settling : Prop :=\n  ∀ P : Params, P.Valid → 0 < P.δ →' $'def Settling : Prop :=\n  ∀ P : Params, P.Valid → True →'
try reject $S 'EndemicLevel without 1 < R0' $'def EndemicLevel : Prop :=\n  ∀ P : Params, P.Valid → 1 < P.R0 →' $'def EndemicLevel : Prop :=\n  ∀ P : Params, P.Valid → True →'
try reject $S 'Settling without 1 < R0' '0 < P.δ → 1 < P.R0 → ∀ S₁' '0 < P.δ → True → ∀ S₁'
try reject $S 'infection in the start need not be positive' '∃ θ ∈ Icc (-P.h) 0, 0 < A.I₀ θ' '∃ θ ∈ Icc (-P.h) 0, 0 ≤ A.I₀ θ'
try reject $S 'I without delay in the equation of I' '(P.β * S t * P.G (I (t - P.h)) - (P.μ + P.γ) * I t)' '(P.β * S t * P.G (I t) - (P.μ + P.γ) * I t)'
try reject $S 'I without delay in the equation of S' 'P.β * S t * P.G (I (t - P.h)) + P.δ * R t' 'P.β * S t * P.G (I t) + P.δ * R t'
try reject $S 'S with delay in the equation of I' '(P.β * S t * P.G (I (t - P.h)) - (P.μ + P.γ) * I t)' '(P.β * S (t - P.h) * P.G (I (t - P.h)) - (P.μ + P.γ) * I t)'
try reject $S 'history given at time 0 only' 'I_start : ∀ θ ∈ Icc (-P.h) 0, I θ = A.I₀ θ' 'I_start : I 0 = A.I₀ 0'
try reject $S 'history need not be continuous' 'I_continuous : ContinuousOn A.I₀ (Icc (-P.h) 0)' 'I_continuous : True'
try reject $S 'history may be negative' 'I_nonneg : ∀ θ ∈ Icc (-P.h) 0, 0 ≤ A.I₀ θ' 'I_nonneg : 0 ≤ A.I₀ 0'
try reject $S 'wrong value of the equilibrium' '1 + P.α * (P.μ + P.γ) / P.β + P.γ / (P.μ + P.δ)' '1 + P.α * (P.μ + P.γ) / P.β + P.γ / P.δ'
try reject $S 'example claims (6.2) instead of its failure' 'P.Valid ∧ 1 < P.R0 ∧ ¬ FastLoss P' 'P.Valid ∧ 1 < P.R0 ∧ FastLoss P'
try reject $R 'infectivity from age 0 on, without the delay' 'fun a => if P.h ≤ a then' 'fun a => if 0 ≤ a then'
try reject $R 'history replaced by its value at time 0' 'fun t => A.past P (t - P.h) / P.size' 'fun t => A.I₀ 0 / P.size'
try reject $R 'the infected of the start never recover' 'Real.exp (-(P.μ + P.γ) * max (t - P.h) 0)⟩' 'Real.exp (-(P.μ + P.γ) * 0)⟩'
try reject $R 'recovery counted from time 0, not from h' 'Real.exp (-(P.μ + P.γ) * max (t - P.h) 0)⟩' 'Real.exp (-(P.μ + P.γ) * max t 0)⟩'
