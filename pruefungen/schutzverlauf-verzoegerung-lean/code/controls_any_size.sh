#!/usr/bin/env bash
# Changed statements or lemmas of the extension must make the proofs fail. Usage: controls_any_size.sh LEAN_DIR (with everything built) WORK_DIR
# Every control changes one file of SIRS/InfectionDelay, in a copy, and builds SIRS.InfectionDelay.Stability.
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
  if out=$(lake build SIRS.InfectionDelay.Stability 2>&1); then r=accept; else r=reject; fi
  [ $r = "$1" ] && ok=ok || ok="UNEXPECTED"
  echo "$ok, ${r}ed: $2: $3 | $(grep -m1 -E 'error: SIRS' <<<"$out" | cut -c1-150)"
}
A=AnySize; C=Core; V=Convergence; T=Stability
try accept $A 'control of the controls: only a comment changed' 'An admissible start, with a population of any size.' 'An admissible start, with a population of any size!'
try reject $A 'stays_near: one distance ζ for all η' $'  stays_near : ∀ η > 0, ∃ ζ > 0, ∀ A' $'  stays_near : ∃ ζ > 0, ∀ η > 0, ∀ A'
try reject $A 'stays_near: I near at time 0 only' '(∀ θ ∈ Icc (-P.h) 0, |A.I₀ θ - I₁| < ζ)' '|A.I₀ 0 - I₁| < ζ'
try reject $A 'stays_near: S need not be near' '|A.S₀ - S₁| < ζ →' 'True →'
try reject $A 'stays_near: R need not be near' '|A.R₀ - R₁| < ζ →' 'True →'
try reject $A 'stays_near: distance at most ζ itself' '|S t - S₁| < η ∧' '|S t - S₁| < min η ζ ∧'
try reject $A 'tends: without infection in the start' 'tends : ∀ A : Start, A.Admissible P → A.Infected P →' 'tends : ∀ A : Start, A.Admissible P → True →'
try reject $A 'StableAnySize without 0 < δ' $'def StableAnySize : Prop :=\n  ∀ P : Params, P.Valid → 0 < P.δ →' $'def StableAnySize : Prop :=\n  ∀ P : Params, P.Valid → True →'
try reject $A 'start: S may be negative' '  S_nonneg : 0 ≤ A.S₀' '  S_nonneg : True'
try reject $A 'start: R may be negative' '  R_nonneg : 0 ≤ A.R₀' '  R_nonneg : True'
try reject $A 'the size tends to B' '(𝓝 (P.B / P.μ))' '(𝓝 P.B)'
try reject $A 'the size stays B / μ from time 0 on' 'Tendsto (fun t => S t + I t + R t) atTop (𝓝 (P.B / P.μ)) ∧' '(∀ t, 0 ≤ t → S t + I t + R t = P.B / P.μ) ∧'
try reject $C 'core: the error need not be integrable' '(he : ∀ i, IntegrableOn (e i) (Ioi a))' '(he : ∀ i, Measurable (e i))'
try reject $C 'core: the error is left out of the bound' 'fun i t => E i t + e i t with' 'fun i t => E i t with'
try reject $C 'core: the error may be negative' '(he0 : ∀ i t, a ≤ t → 0 ≤ e i t)' '(he0 : ∀ i t, a ≤ t → e i t ≤ 0)'
try reject $V 'rate_compare without the error' '(ρ * L / (s₀ / 2) + q / s₀) * d := by' '0 := by'
try reject $V 'rate_compare without the part of the logarithm' '(ρ * L / (s₀ / 2) + q / s₀) * d := by' '(ρ * L / (s₀ / 2)) * d := by'
try reject $V 'rate_compare without the lower bound of S' '(hs : s₀ ≤ s)' '(hs : 0 < s)'
try reject $V 'the error does not decay' '(e := fun _ t => E₀ * |A.excess P| * Real.exp (-P.μ * t))' '(e := fun _ t => E₀ * |A.excess P|)'
try reject $T 'balance without the error' '(P.μ + P.γ) * (I₁ / P.size) / s₀) * |A.excess P| / P.μ := by' '(P.μ + P.γ) * (I₁ / P.size) / s₀) * 0 / P.μ := by'
try reject $T 'balance without the past' '(∫ θ in (-P.h)..0, gap ((P.μ + P.γ) * (I₁ / P.size)) ((P.μ + P.γ) * (infectious P A y θ / P.size))) +' '0 +'
