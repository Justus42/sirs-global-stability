module

public import SIRS.Unified.Statement

@[expose] public section

/-!
# The threshold statement without an order between the death rates

This file contains definitions and one statement, no proofs. The model is that of
`SIRS/Unified/Statement.lean`. There the susceptible may not die faster than the infected and the immune.
Here the three death rates of a city are arbitrary positive numbers (`Valid`).

* `R0 ≤ 1`: the disease dies out from every start, as before.
* `1 < R0`: there is exactly one equilibrium with infection, and it is stable, as before.
* That every solution with infection converges to it is shown if every city satisfies one of two
  conditions, `ConditionZ` or `ConditionB`. Without them it can fail: see `Counterexample/Final.lean`.

`ConditionZ` allows the susceptible to die up to twice as fast as the infected and the immune, if `ν ≤ 2 γ`
or `μR ≤ μI` (`conditionZ_of_double` in `SIRS/Unordered/Main.lean`). It follows from the order that
`Unified.Params.Valid` demands, and it holds in closed cities. The proof of `ThresholdTheorem` is
`Unified.Unordered.thresholdTheorem` in the same file.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

variable {ι : Type*}

/-- The standing assumptions: those of `Unified.Params.Valid` without any order between the death rates.
A city is open, with three positive death rates, or closed, without births and deaths. -/
structure Valid (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  saturating : ∀ i j, IsSaturating (P.g i j)
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i
  ν_nonneg : ∀ i, 0 ≤ P.ν i
  deaths : ∀ i, (0 < P.μS i ∧ 0 < P.μI i ∧ 0 < P.μR i) ∨ (P.μS i = 0 ∧ P.μI i = 0 ∧ P.μR i = 0)

/-- **Condition (Z)** on the rates of city `i`. The quadratic equation for `τ` has exactly one positive
solution. The condition does not mention the equilibrium. -/
def ConditionZ (P : Params ι) (i : ι) : Prop :=
  ∀ τ, 0 < τ → P.γ i * τ ^ 2 - ((P.γ i + P.μI i) - (P.δ i + P.μR i)) * τ - P.δ i = 0 →
    P.μS i + P.ν i - P.ν i * τ ≤ 2 * (P.γ i + P.μI i - P.γ i * τ)

/-- The number `ε` in condition (B), for `a = μS + ν`, `r = γ + μI`, `e = δ + μR`. It is positive in an
open city. -/
noncomputable def margin (a r e γ δ ν : ℝ) : ℝ :=
  min a (min (r * (a * e - δ * ν) / (r * e - γ * δ))
    ((e * (a * e - δ * ν) + a * r ^ 2 + γ * δ * (r + a + e)) / (r ^ 2 + e ^ 2 + 2 * γ * δ)))

/-- Condition (B) for numbers: `F` is the force of infection at the equilibrium, `p = μS / (a x*)`. -/
def BoundB (ε a p F : ℝ) : Prop :=
  (1 ≤ p → F < ε * (1 + p) ∧ F < 2 * (ε - a + a * p)) ∧ (p < 1 → F < 2 * ε * p)

/-- **Condition (B)** on city `i` at the equilibrium `s`: the city is open, and the force of infection is
small compared with the rates at which the susceptible are replaced. -/
def ConditionB [Fintype ι] (P : Params ι) (s : State ι) (i : ι) : Prop :=
  0 < P.μS i ∧
    BoundB (margin (P.μS i + P.ν i) (P.γ i + P.μI i) (P.δ i + P.μR i) (P.γ i) (P.δ i) (P.ν i))
      (P.μS i + P.ν i) (P.μS i / ((P.μS i + P.ν i) * s.x i)) (∑ j, P.W i j * P.g i j (s.y j))

/-- **The threshold theorem without an order between the death rates**, for any number of cities.

* Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
* If `R0 ≤ 1`, there is no equilibrium with infection, the disease-free state is stable, and every
  solution converges to it.
* If `1 < R0`, the disease-free state is not stable, and solutions without infection at time `0` converge
  to it. There is exactly one equilibrium `e` with infection, and `e` is stable. If every city satisfies
  condition (Z) or condition (B), every solution with infection at time `0` converges to `e`. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), Valid P →
    (∀ s ∈ P.admissible, ∃ u : ℝ → State (Fin n), u 0 = s ∧ Solves P.field u ∧
      (∀ t, 0 ≤ t → u t ∈ P.admissible) ∧
      ∀ v : ℝ → State (Fin n), v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t) ∧
    (P.R0 ≤ 1 →
      (∀ e ∈ P.admissible, e ∈ infected (Fin n) → P.field e ≠ 0) ∧
      StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u, Solves P.field u → u 0 ∈ P.admissible → Tendsto u atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.R0 →
      ¬ StableIn P.field P.admissible P.diseaseFree ∧
      (∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∉ infected (Fin n) →
        Tendsto u atTop (𝓝 P.diseaseFree)) ∧
      ∃ e ∈ P.admissible, e ∈ infected (Fin n) ∧ P.field e = 0 ∧
        (∀ e' ∈ P.admissible, e' ∈ infected (Fin n) → P.field e' = 0 → e' = e) ∧
        StableIn P.field P.admissible e ∧
        ((∀ i, ConditionZ P i ∨ ConditionB P e i) →
          ∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ infected (Fin n) →
            Tendsto u atTop (𝓝 e)))

end SIRS.Unified.Unordered
