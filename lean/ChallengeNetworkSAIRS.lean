module

public import Mathlib

/-!
# Networks of cities, two infectious stages, vaccination: global stability under conditions

DRAFT of 23 December 2026. The scope of the statements is still open and may change.

**The question.** An infection runs through two stages, and people can infect others in both. Immunity comes from
recovery or from vaccination, and it fades. Many cities infect each other. Does such an epidemic settle at one level
in every city, or can it swing forever? Here it is proved that it settles **if every city satisfies one of two
conditions**, (d) or (e) below. Whether it always settles is not known to us.

**The model** is the multi-group SAIRS model of S. Ottaviano, M. Sensi and S. Sottile, *Global stability of
multi-group SAIRS epidemic models* (Math. Methods Appl. Sci. 2023, arXiv:2202.02993). `S i`, `A i`, `I i`, `R i` are the
fractions of people in city `i` who are susceptible, in the first stage (in the paper: asymptomatic), in the second
stage (symptomatic) and immune:

  `S i' = μ i - (∑ j, (βA i j * A j + βI i j * I j)) * S i - (μ i + ν i) * S i + γ i * R i`
  `A i' = (∑ j, (βA i j * A j + βI i j * I j)) * S i - (α i + δA i + μ i) * A i`
  `I i' = α i * A i - (δI i + μ i) * I i`
  `R i' = δA i * A i + δI i * I i + ν i * S i - (γ i + μ i) * R i`

**The conditions.** Let `1 / ω` be the mean duration of an infection in a city, both stages together. (d) says:
`δA ≤ δI`; recovery from the two stages does not differ too much, measured against the duration of immunity; and
immunity lasts at least as long as an infection, on average, if vaccination and deaths together are faster than `ω`.
(e) allows shorter immunity, but only for slower vaccination. A simple case of (d) is
`γ ≤ ω` and `δA ≤ δI ≤ α + 2 * δA + μ`, for every vaccination rate.

**The results.**

* `solutions`: every start with fractions has exactly one solution for `t ≥ 0`. No condition is needed.
* `globallyStable`: for `1 < R0` there is an equilibrium with infection. If every city satisfies (d) or (e) there, it is
  the only one, it is stable, and every solution that starts with somebody who can still infect others converges to it.
* `globallyStable_of_rates`, `globallyStable_of_long_immunity`, `globallyStable_of_equal_recovery`: the same under
  conditions that involve only the rates.

**Comparison with the source.** The paper proves global stability for lifelong immunity (Theorem 14) and for equal
recovery rates under a condition on the equilibrium (Theorem 15). It leaves the case `βA ≠ βI`, `δA ≠ δI` as an open
problem. The results here answer a part of it, not all. They are more general in that all rates may differ between
cities, in that only `βA + βI` has to be irreducible, and in that cities without infections inside are allowed.
They are more special in that immunity must fade (`0 < γ`): Theorem 14 is not contained. Theorem 15 is
contained for `0 < γ`, without its condition on the equilibrium.

**Not contained.** `R0 ≤ 1`; `δI < δA`; vaccination of the newborn; deaths from the disease; rates that change with
time; chance; and any statement on how long the convergence takes.

All proofs are gaps in this file, on purpose. They are in `SolutionNetworkSAIRS.lean`. Statements and proofs were
written by an AI model, and no mathematician has read them.
-/

@[expose] public section

open Set Filter Topology

namespace NetworkSAIRS

/-! ## The model -/

/-- The rates of the model with `n` cities. All of them may differ from city to city. -/
structure Rates (n : ℕ) where
  /-- `βA i j` is the infection rate from people in stage `A` in city `j` to people in city `i`. -/
  βA : Matrix (Fin n) (Fin n) ℝ
  /-- `βI i j` is the infection rate from people in stage `I` in city `j` to people in city `i`. -/
  βI : Matrix (Fin n) (Fin n) ℝ
  /-- Rates of the step from stage `A` to stage `I`. -/
  α : Fin n → ℝ
  /-- Recovery rates from stage `A`. -/
  δA : Fin n → ℝ
  /-- Recovery rates from stage `I`. -/
  δI : Fin n → ℝ
  /-- Rates at which immunity is lost. -/
  γ : Fin n → ℝ
  /-- Vaccination rates of the susceptible. -/
  ν : Fin n → ℝ
  /-- Birth rates, equal to the death rates. -/
  μ : Fin n → ℝ

variable {n : ℕ}

namespace Rates

/-- The standing assumptions: no rate is negative, `α i`, `γ i` and `δI i + μ i` are positive, and the network
is connected in the sense that an infection can get from every city to every city, directly or through others,
by people in either stage. For one city this means `0 < βA + βI`. -/
structure Valid (r : Rates n) : Prop where
  βA_nonneg : ∀ i j, 0 ≤ r.βA i j
  βI_nonneg : ∀ i j, 0 ≤ r.βI i j
  irreducible : (r.βA + r.βI).IsIrreducible
  α_pos : ∀ i, 0 < r.α i
  δA_nonneg : ∀ i, 0 ≤ r.δA i
  δI_nonneg : ∀ i, 0 ≤ r.δI i
  γ_pos : ∀ i, 0 < r.γ i
  ν_nonneg : ∀ i, 0 ≤ r.ν i
  μ_nonneg : ∀ i, 0 ≤ r.μ i
  leave_I : ∀ i, 0 < r.δI i + r.μ i

/-- The fraction of susceptible people in city `i` without infection. -/
noncomputable def S₀ (r : Rates n) (i : Fin n) : ℝ :=
  (r.γ i + r.μ i) / (r.γ i + r.μ i + r.ν i)

/-- The next-generation matrix: the expected number of infections in city `i`, where the fraction `S₀ i` is
susceptible, caused by one newly infected person of city `j` during both stages. -/
noncomputable def nextGen (r : Rates n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => r.S₀ i * (r.βA i j / (r.α j + r.δA j + r.μ j)
    + r.βI i j * r.α j / ((r.α j + r.δA j + r.μ j) * (r.δI j + r.μ j)))

/-- The basic reproduction number: the spectral radius of the next-generation matrix. -/
noncomputable def R0 (r : Rates n) : ENNReal :=
  spectralRadius ℂ (r.nextGen.map (algebraMap ℝ ℂ))

/-- New infections in city `i` per susceptible person and unit of time. -/
def force (r : Rates n) (A I : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (r.βA i j * A j + r.βI i j * I j)

/-- Right-hand side of the equation for `S i`, the susceptible of city `i`. -/
def dS (r : Rates n) (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.μ i - r.force A I i * S i - (r.μ i + r.ν i) * S i + r.γ i * R i

/-- Right-hand side of the equation for `A i`, the first stage of the infection. -/
def dA (r : Rates n) (S A I _R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.force A I i * S i - (r.α i + r.δA i + r.μ i) * A i

/-- Right-hand side of the equation for `I i`, the second stage of the infection. -/
def dI (r : Rates n) (_S A I _R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.α i * A i - (r.δI i + r.μ i) * I i

/-- Right-hand side of the equation for `R i`, the immune. -/
def dR (r : Rates n) (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.δA i * A i + r.δI i * I i + r.ν i * S i - (r.γ i + r.μ i) * R i

/-- The functions of time `S A I R` solve the `4 n` equations for all `t ≥ 0`. At `t = 0` the derivative is
one-sided, and values at `t < 0` play no role. -/
def Solves (r : Rates n) (S A I R : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun t => S t i) (r.dS (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => A t i) (r.dA (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => I t i) (r.dI (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => R t i) (r.dR (S t) (A t) (I t) (R t) i) (Ici 0) t

/-- Somebody can still infect others: somebody is in stage `A`, or somebody is in stage `I` in a city whose
stage `I` infects people anywhere. -/
def Infectious (r : Rates n) (A I : Fin n → ℝ) : Prop :=
  ∃ i, 0 < A i ∨ (0 < I i ∧ ∃ k, 0 < r.βI k i)

end Rates

/-- The set `Γ̄` of the paper: in every city four fractions, none negative, with sum `1`. -/
def Admissible (S A I R : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ S i ∧ 0 ≤ A i ∧ 0 ≤ I i ∧ 0 ≤ R i ∧ S i + A i + I i + R i = 1

namespace Rates

/-- An equilibrium with infection: an admissible state in which nothing changes and somebody is infected. -/
def Endemic (r : Rates n) (S A I R : Fin n → ℝ) : Prop :=
  Admissible S A I R ∧
  (∀ i, r.dS S A I R i = 0 ∧ r.dA S A I R i = 0 ∧ r.dI S A I R i = 0 ∧ r.dR S A I R i = 0) ∧
  ∃ i, A i ≠ 0 ∨ I i ≠ 0

/-- **Stability** of the state `(Sₑ, Aₑ, Iₑ, Rₑ)`: a solution that starts in `Γ̄` close enough to this state
stays as close to it as desired at all times `t ≥ 0`. -/
def Stable (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) →
    (∀ i, |S 0 i - Sₑ i| < η ∧ |A 0 i - Aₑ i| < η ∧ |I 0 i - Iₑ i| < η ∧ |R 0 i - Rₑ i| < η) →
    ∀ t, 0 ≤ t → ∀ i,
      |S t i - Sₑ i| < ε ∧ |A t i - Aₑ i| < ε ∧ |I t i - Iₑ i| < ε ∧ |R t i - Rₑ i| < ε

/-- **Attraction**: every solution that starts in `Γ̄` with somebody who can still infect others converges to
the state `(Sₑ, Aₑ, Iₑ, Rₑ)`. All starts in the interior of `Γ̄` are among them, if there is a city. -/
def Attracts (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) → r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ)

/-- **Global stability**: the state is the only equilibrium with infection, it is stable, and every solution
that starts with somebody who can still infect others converges to it. -/
def GloballyStable (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  (∀ S A I R : Fin n → ℝ, r.Endemic S A I R → S = Sₑ ∧ A = Aₑ ∧ I = Iₑ ∧ R = Rₑ) ∧
  r.Stable Sₑ Aₑ Iₑ Rₑ ∧ r.Attracts Sₑ Aₑ Iₑ Rₑ

/-! ## The conditions -/

/-- `1 / ω i` is the mean duration of an infection in city `i`: `1 / (α + δA + μ)` in stage `A`, and then, with
probability `α / (α + δA + μ)`, on average `1 / (δI + μ)` in stage `I`. People who die are included. -/
noncomputable def ω (r : Rates n) (i : Fin n) : ℝ :=
  (r.δI i + r.μ i) * (r.α i + r.δA i + r.μ i) / (r.α i + r.δI i + r.μ i)

/-- The number `Λ i` measures how much the recovery rates differ and how fast immunity is lost. -/
noncomputable def Λ (r : Rates n) (i : Fin n) : ℝ :=
  r.γ i * (r.δI i - r.δA i) / (r.ω i * min (r.α i + r.δA i + r.μ i) (r.δI i + r.μ i))

/-- **Condition (d).** Recovery from stage `I` is at least as fast as from stage `A`, and `Λ i ≤ 1`. If
vaccination and deaths together are faster than `ω i`, immunity must also last at least as long as an infection,
on average. -/
def CondD (r : Rates n) (i : Fin n) : Prop :=
  r.δA i ≤ r.δI i ∧
  r.γ i * (r.δI i - r.δA i) ≤ r.ω i * min (r.α i + r.δA i + r.μ i) (r.δI i + r.μ i) ∧
  (r.ω i < r.ν i + r.μ i → r.γ i ≤ r.ω i)

/-- An auxiliary number for condition (e). -/
noncomputable def m (r : Rates n) (i : Fin n) (ξ : ℝ) : ℝ :=
  (r.ν i + r.μ i) * (r.ω i + r.γ i) * ξ / (r.ω i * (r.ν i + r.μ i + r.γ i) * (1 - ξ))

/-- Another auxiliary number for condition (e). -/
noncomputable def Ξ (r : Rates n) (i : Fin n) (ξ : ℝ) : ℝ :=
  r.Λ i ^ 2 * (1 - ξ) / (1 + r.γ i / r.ω i) ^ 2

/-- **Condition (e)**, for vaccination and deaths together not faster than `ω i`. It allows shorter immunity than
(d). Here `ξ` is `S i / S₀ i` at the equilibrium with infection, so (e) depends on the whole network. -/
def CondE (r : Rates n) (i : Fin n) (ξ : ℝ) : Prop :=
  r.δA i ≤ r.δI i ∧ r.ν i + r.μ i ≤ r.ω i ∧
  r.Ξ i ξ ≤ 2 - (1 + r.m i ξ) * (1 - ξ) ∧
  r.Λ i * r.γ i * ξ / (r.ν i + r.μ i + r.γ i)
    ≤ r.γ i / r.ω i * ((1 + r.m i ξ) * (1 - ξ)) + √((1 + 2 * r.m i ξ) * (1 - r.Ξ i ξ / 2))

/-- **Condition (e')**, a version of (e) that involves only the rates of city `i`. -/
def CondE' (r : Rates n) (i : Fin n) : Prop :=
  r.δA i ≤ r.δI i ∧ r.ν i + r.μ i ≤ r.ω i ∧ r.Λ i ≤ 1 + r.γ i / r.ω i ∧
  r.γ i ^ 2 * (r.ω i + r.γ i) ≤ 4 * r.ω i * (r.ν i + r.μ i) * (r.ν i + r.μ i + r.γ i)

end Rates

/-! ## The results -/

/-- **Solutions.** Every start in `Γ̄` has a solution for all `t ≥ 0`. It stays in `Γ̄`, and it is the only one,
among all solutions of the equations. This holds for every value of `R0` and needs none of the conditions. -/
theorem solutions (r : Rates n) (hr : r.Valid) (s a i q : Fin n → ℝ) (h : Admissible s a i q) :
    ∃ S A I R : ℝ → Fin n → ℝ, (S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = q) ∧ r.Solves S A I R ∧
      (∀ t, 0 ≤ t → Admissible (S t) (A t) (I t) (R t)) ∧
      ∀ S' A' I' R' : ℝ → Fin n → ℝ, S' 0 = s ∧ A' 0 = a ∧ I' 0 = i ∧ R' 0 = q → r.Solves S' A' I' R' →
        ∀ t, 0 ≤ t → S' t = S t ∧ A' t = A t ∧ I' t = I t ∧ R' t = R t := by
  sorry

/-- **Global stability under (d) or (e).** If `1 < R0`, there is an equilibrium with infection. At every such
equilibrium all cities have susceptible people and people in both stages, and immune people if anybody there ever
becomes immune. If moreover every city satisfies (d) or (e) there, the equilibrium is globally stable, and in
particular it is the only one. Different cities may satisfy different conditions. -/
theorem globallyStable (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0) :
    (∃ S A I R : Fin n → ℝ, r.Endemic S A I R) ∧
    ∀ S A I R : Fin n → ℝ, r.Endemic S A I R →
      (∀ i, 0 < S i ∧ S i < r.S₀ i ∧ 0 < A i ∧ 0 < I i ∧
        (0 < r.δA i ∨ 0 < r.δI i ∨ 0 < r.ν i → 0 < R i)) ∧
      ((∀ i, r.CondD i ∨ r.CondE i (S i / r.S₀ i)) → r.GloballyStable S A I R) := by
  sorry

/-- **The same with conditions on the rates alone**, (d) or (e') in every city. -/
theorem globallyStable_of_rates (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0)
    (h : ∀ i, r.CondD i ∨ r.CondE' i) :
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧ r.GloballyStable S A I R := by
  sorry

/-- **A simple case: immunity lasts at least as long as an infection**, on average, in every city (`γ ≤ ω`).
Recovery from stage `I` is at least as fast as from stage `A`, but not too much faster. Vaccination may be as slow
or as fast as one likes. -/
theorem globallyStable_of_long_immunity (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0)
    (h : ∀ i, r.γ i ≤ r.ω i ∧ r.δA i ≤ r.δI i ∧ r.δI i ≤ r.α i + 2 * r.δA i + r.μ i) :
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧ r.GloballyStable S A I R := by
  sorry

/-- **Another simple case: equal recovery rates**, and vaccination not faster than recovery. Immunity may be as
short as one likes. For `0 < γ` this is Theorem 15 of the paper without its condition on the equilibrium. -/
theorem globallyStable_of_equal_recovery (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0)
    (h : ∀ i, r.δA i = r.δI i ∧ r.ν i ≤ r.δI i) :
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧ r.GloballyStable S A I R := by
  sorry

end NetworkSAIRS
