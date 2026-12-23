module

public import Mathlib

/-!
# The global stability conjecture for the SAIRS epidemic model with vaccination

**The question.** An infection runs through two stages, and people can infect others in both. Immunity comes
from recovery or from vaccination, and it may fade. Does such an epidemic always settle at one level, or can
it swing forever? S. Ottaviano, M. Sensi and S. Sottile, *Global stability of SAIRS epidemic models*
(Nonlinear Anal. Real World Appl. 65 (2022) 103501, arXiv:2109.05122), conjectured that it settles. This is
their Conjecture 15. It is proved here for `0 < α`, `0 < δI + μ` and all other rates
nonnegative.

**The model** is system (1) of the paper, for one population. `S`, `A`, `I`, `R` are the fractions of people
who are susceptible, in the first stage of the infection (in the paper: asymptomatic), in the second stage
(symptomatic) and immune, with `S + A + I + R = 1`:

  `S' = μ - (βA * A + βI * I) * S - (μ + ν) * S + γ * R`
  `A' = (βA * A + βI * I) * S - (α + δA + μ) * A`
  `I' = α * A - (δI + μ) * I`
  `R' = δA * A + δI * I + ν * S - (γ + μ) * R`

* `βA`, `βI`: infection rates from people in the first and in the second stage.
* `α`: rate of the step from the first to the second stage.
* `δA`, `δI`: recovery rates from the first and from the second stage.
* `γ`: rate at which immunity is lost. Immunity is lost at the same rate, whether it comes from
  vaccination or from infection.
* `ν`: vaccination rate of the susceptible. `μ`: birth rate, equal to the death rate.

**The assumptions** (`Rates.Valid`): `0 < α`, `0 < δI + μ`, and no rate is negative. The paper does
not state the signs of the rates explicitly; this is our reading. For `α = 0` and `0 < δI + μ`
there is no equilibrium with `0 < I`. For `δI + μ = 0`, and for `ν = γ = μ = 0`, the formula for `R0` divides by zero. In the last case `R0`
is `0` here, and `conjecture15` says nothing. So `conjecture15` covers all nonnegative rates for which the formula is
defined and exceeds `1` and an equilibrium with both stages of the infection can exist.

**The results.**

* `solutions`: every start in `Γ̄`, the set of states with nonnegative fractions and sum `1`, has exactly one
  solution for `t ≥ 0`, and it stays in `Γ̄`.
* `conjecture15`: if `1 < R0`, there is exactly one equilibrium with infection in `Γ̄`. It is stable, and every
  solution that starts in `Γ̄` with somebody who can still infect others converges to it.

**Comparison with the source.** The paper says: "The endemic equilibrium `x*` is globally asymptotically
stable" in the interior of `Γ̄` for system (1) if `R0 > 1`. In the interior all four fractions are positive, so
all these starts are included in `conjecture15`. It says more in three ways:

* It also covers starts on the boundary of `Γ̄` with somebody who can still infect others (`Rates.Infectious`).
* Existence and uniqueness of the equilibrium are part of the statement (Lemma 9 of the paper).
* `γ = 0` (lifelong immunity) is included, as in Theorem 11 of the paper.

`S`, `A` and `I` are positive at the equilibrium, and so is `R` if anybody ever becomes immune
(`0 < δA`, `0 < δI` or `0 < ν`). Otherwise `R = 0`, and the equilibrium lies on the boundary of `Γ̄`,
unlike in Lemma 9 of the paper, which places it in the interior.

**What was known.** The paper treats the cases `γ = 0` (Theorem 11), `βA = βI` with `δA = δI` (Theorem 12) and
`βA < δI` (Theorem 14; we could not verify how its proof applies a criterion, see
`palomar-vermutung-15/EXPLAINER.md`). In a search up to 23 December 2026 we found neither a proof nor a counterexample for
the general case, and a paper of December 2026 still calls it open. The search had gaps: two papers that may
matter are known to us only from excerpts. So it is unknown whether the result is new. Sources and gaps are
listed in `palomar-vermutung-15/formalization.yaml`.

**Example.** `βA = 3`, `βI = 5`, `α = 1`, `δA = 2`, `δI = 1`, `γ = ν = 1/10`, `μ = 1/50` satisfy the assumptions, with
`1 < R0`, and are in none of the three cases above.

**What is not contained.** Several populations, deaths from the disease, rates that change with time, chance,
the long-term behaviour if `R0 ≤ 1` (the conjecture does not concern it), and any statement on how long the convergence takes.

Both proofs are gaps in this file, on purpose. They are in `SolutionSAIRS.lean`. Statements and proofs were
written by an AI model, and no mathematician has read them.
-/

@[expose] public section

open Set Filter Topology

namespace SAIRS

/-! ## The model -/

/-- The rates of system (1). -/
structure Rates where
  /-- Infection rate from people in stage `A`. -/
  βA : ℝ
  /-- Infection rate from people in stage `I`. -/
  βI : ℝ
  /-- Rate of the step from stage `A` to stage `I`. -/
  α : ℝ
  /-- Recovery rate from stage `A`. -/
  δA : ℝ
  /-- Recovery rate from stage `I`. -/
  δI : ℝ
  /-- Rate at which immunity is lost. For `γ = 0` it lasts for life. -/
  γ : ℝ
  /-- Vaccination rate of the susceptible. -/
  ν : ℝ
  /-- Birth rate, equal to the death rate. -/
  μ : ℝ

namespace Rates

/-- The assumptions on the rates: no rate is negative, people in stage `A` can reach stage `I`, and people
leave stage `I`, by recovery or by death. -/
structure Valid (r : Rates) : Prop where
  βA_nonneg : 0 ≤ r.βA
  βI_nonneg : 0 ≤ r.βI
  α_pos : 0 < r.α
  δA_nonneg : 0 ≤ r.δA
  δI_nonneg : 0 ≤ r.δI
  γ_nonneg : 0 ≤ r.γ
  ν_nonneg : 0 ≤ r.ν
  μ_nonneg : 0 ≤ r.μ
  leave_I : 0 < r.δI + r.μ

/-- The basic reproduction number, formula (5) in Lemma 2 of the paper. It is the number of infections caused
by one newly infected person during both stages, when nobody else is infected. The factor
`(γ + μ) / (ν + γ + μ)` is the fraction of susceptible people then.

Division by `0` gives `0` here. It occurs only for `γ = ν = μ = 0`, so `1 < R0` excludes this case. -/
noncomputable def R0 (r : Rates) : ℝ :=
  (r.βA + r.α * r.βI / (r.δI + r.μ)) *
    ((r.γ + r.μ) / ((r.α + r.δA + r.μ) * (r.ν + r.γ + r.μ)))

/-- Right-hand side of the equation for `S`, the susceptible. -/
def dS (r : Rates) (S A I R : ℝ) : ℝ :=
  r.μ - (r.βA * A + r.βI * I) * S - (r.μ + r.ν) * S + r.γ * R

/-- Right-hand side of the equation for `A`, the first stage of the infection. -/
def dA (r : Rates) (S A I _R : ℝ) : ℝ :=
  (r.βA * A + r.βI * I) * S - (r.α + r.δA + r.μ) * A

/-- Right-hand side of the equation for `I`, the second stage of the infection. -/
def dI (r : Rates) (_S A I _R : ℝ) : ℝ :=
  r.α * A - (r.δI + r.μ) * I

/-- Right-hand side of the equation for `R`, the immune. -/
def dR (r : Rates) (S A I R : ℝ) : ℝ :=
  r.δA * A + r.δI * I + r.ν * S - (r.γ + r.μ) * R

/-- The four functions of time `S A I R` solve system (1) for all `t ≥ 0`. At `t = 0` the derivative is
one-sided, and values at `t < 0` play no role. -/
def Solves (r : Rates) (S A I R : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt S (r.dS (S t) (A t) (I t) (R t)) (Ici 0) t ∧
    HasDerivWithinAt A (r.dA (S t) (A t) (I t) (R t)) (Ici 0) t ∧
    HasDerivWithinAt I (r.dI (S t) (A t) (I t) (R t)) (Ici 0) t ∧
    HasDerivWithinAt R (r.dR (S t) (A t) (I t) (R t)) (Ici 0) t

/-- A state in which nothing changes: all four right-hand sides are `0`. -/
def IsEquilibrium (r : Rates) (S A I R : ℝ) : Prop :=
  r.dS S A I R = 0 ∧ r.dA S A I R = 0 ∧ r.dI S A I R = 0 ∧ r.dR S A I R = 0

/-- Somebody can still infect others. The second case asks for `0 < βI`: if stage `I` does not infect and
nobody is in stage `A`, the infection dies out without a single new case. -/
def Infectious (r : Rates) (A I : ℝ) : Prop :=
  0 < A ∨ (0 < I ∧ 0 < r.βI)

end Rates

/-- The set `Γ̄` of the paper: fractions of a population, none negative, with sum `1`. -/
def Admissible (S A I R : ℝ) : Prop :=
  0 ≤ S ∧ 0 ≤ A ∧ 0 ≤ I ∧ 0 ≤ R ∧ S + A + I + R = 1

namespace Rates

/-- **Stability** of the state `(Sₑ, Aₑ, Iₑ, Rₑ)`: a solution that starts in `Γ̄` close enough to this state
stays as close to it as desired at all times `t ≥ 0`. -/
def Stable (r : Rates) (Sₑ Aₑ Iₑ Rₑ : ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ S A I R : ℝ → ℝ, r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) →
    |S 0 - Sₑ| < η → |A 0 - Aₑ| < η → |I 0 - Iₑ| < η → |R 0 - Rₑ| < η →
    ∀ t, 0 ≤ t → |S t - Sₑ| < ε ∧ |A t - Aₑ| < ε ∧ |I t - Iₑ| < ε ∧ |R t - Rₑ| < ε

/-- **Attraction**: every solution that starts in `Γ̄` with somebody who can still infect others converges to
the state `(Sₑ, Aₑ, Iₑ, Rₑ)`. All starts in the interior of `Γ̄` are among them. -/
def Attracts (r : Rates) (Sₑ Aₑ Iₑ Rₑ : ℝ) : Prop :=
  ∀ S A I R : ℝ → ℝ, r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) → r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ)

end Rates

/-! ## The results -/

/-- **Solutions.** Every start in `Γ̄` has a solution of system (1) for all `t ≥ 0`. It stays in `Γ̄`, and it is
the only one, among all solutions of the four equations. This holds for every value of `R0`. -/
theorem solutions (r : Rates) (hr : r.Valid) (s a i q : ℝ) (h : Admissible s a i q) :
    ∃ S A I R : ℝ → ℝ, (S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = q) ∧ r.Solves S A I R ∧
      (∀ t, 0 ≤ t → Admissible (S t) (A t) (I t) (R t)) ∧
      ∀ S' A' I' R' : ℝ → ℝ, S' 0 = s ∧ A' 0 = a ∧ I' 0 = i ∧ R' 0 = q → r.Solves S' A' I' R' →
        ∀ t, 0 ≤ t → S' t = S t ∧ A' t = A t ∧ I' t = I t ∧ R' t = R t := by
  sorry

/-- **Conjecture 15** of Ottaviano, Sensi and Sottile, under the assumptions `Rates.Valid`. If `1 < R0`, there
is a state `(Sₑ, Aₑ, Iₑ, Rₑ)` in `Γ̄` such that

* it is an equilibrium;
* somebody is susceptible, in stage `A` and in stage `I`, and somebody is immune if people ever become immune;
* it is the only equilibrium in `Γ̄` in which anybody is infected;
* it is stable, and every solution that starts in `Γ̄` with somebody who can still infect others, in particular
  every solution that starts in the interior of `Γ̄`, converges to it. -/
theorem conjecture15 (r : Rates) (hr : r.Valid) (hR0 : 1 < r.R0) :
    ∃ Sₑ Aₑ Iₑ Rₑ : ℝ,
      (Admissible Sₑ Aₑ Iₑ Rₑ ∧ r.IsEquilibrium Sₑ Aₑ Iₑ Rₑ) ∧
      (0 < Sₑ ∧ 0 < Aₑ ∧ 0 < Iₑ ∧ (0 < r.δA ∨ 0 < r.δI ∨ 0 < r.ν → 0 < Rₑ)) ∧
      (∀ S A I R : ℝ, Admissible S A I R → r.IsEquilibrium S A I R → A ≠ 0 ∨ I ≠ 0 →
        S = Sₑ ∧ A = Aₑ ∧ I = Iₑ ∧ R = Rₑ) ∧
      r.Stable Sₑ Aₑ Iₑ Rₑ ∧ r.Attracts Sₑ Aₑ Iₑ Rₑ := by
  sorry

end SAIRS
