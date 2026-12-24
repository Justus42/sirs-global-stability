module

public import Mathlib

/-!
# Networks of cities, two infectious stages, vaccination: the epidemic threshold and global stability

**The question.** An infection runs through two stages, and people can infect others in both. Immunity comes from
recovery or from vaccination, and it may fade. Many cities infect each other. Does such an epidemic settle at one level
in every city, or can it swing forever? Here it is proved that it settles in this model.

**The model** is the multi-group SAIRS model of S. Ottaviano, M. Sensi and S. Sottile, *Global stability of
multi-group SAIRS epidemic models* (Math. Methods Appl. Sci. 2023, arXiv:2202.02993). `S i`, `A i`, `I i`, `R i` are the
fractions of people in city `i` who are susceptible, in the first stage (in the paper: asymptomatic), in the second
stage (symptomatic) and immune:

  `S i' = μ i - (∑ j, (βA i j * A j + βI i j * I j)) * S i - (μ i + ν i) * S i + γ i * R i`
  `A i' = (∑ j, (βA i j * A j + βI i j * I j)) * S i - (α i + δA i + μ i) * A i`
  `I i' = α i * A i - (δI i + μ i) * I i`
  `R i' = δA i * A i + δI i * I i + ν i * S i - (γ i + μ i) * R i`

**The assumptions** (`Rates.Valid`): no rate is negative; `α`, `δI + μ` and `γ + μ` are positive in every city; and an
infection can get from every city to every city, directly or through others. There is no further condition on the
rates. All of them may differ between cities. One city is included, `n = 1`. Then the assumption on the network says
`0 < βA + βI`, and the results contain Conjecture 15 of arXiv:2109.05122.

**The basic reproduction number** `R0` is the spectral radius of the matrix `r.nextGen`. Its entry `(i, j)` is the
average number of people in city `i` whom one infected person from city `j` infects over both stages, as long as
nobody else is infected and vaccination has reached its steady state (counted in fractions of the population of each
city, as in the paper; this does not change `R0`).

**The results.**

* `solutions`: every start with fractions has exactly one solution for `t ≥ 0`.
* `extinction`: if `R0 ≤ 1`, the infection dies out from every start.
* `convergence`: if `1 < R0`, there is exactly one equilibrium with infection. It is stable, and every solution that
  starts with somebody who can still infect others converges to it. All other solutions converge to the state without
  infection, which is not stable.

Together these cover every start with fractions: **every solution converges to an equilibrium.** So in this model, with
its constant rates, no solution has waves that go on forever. Waves that die down are not excluded.

**What was known.** The paper takes `α`, `δA`, `δI`, `γ` equal in all groups. For such rates it proves that the
infection dies out if `R0 < 1` (Theorem 5), and without vaccination also if `R0 = 1` (Theorem 6), and that there is
exactly one equilibrium with infection if `1 < R0` (Theorem 9). For `1 < R0` it proves global stability if immunity
lasts for life (Theorem 14), and if `δA = δI`, under the condition `ν i < δI` and another one on the equilibrium
(Theorem 15). It leaves the case `δA ≠ δI` with fading immunity open. With `R0` as defined here, the statements
contain all this for rates allowed by `Rates.Valid`, and that case too. The formula for `R0` printed there differs
from ours if death rates differ between groups; see `palomar-netzsatz/formalization.yaml`. For one city, three others
published proofs before ours. Two more proofs by others, for models with several groups, overlap with the statements
here. We have checked none of them. All are listed there as well.

**Not contained.** Vaccination of the newborn; deaths from the disease; rates that change with time; chance; and any
statement on how long the convergence takes. Waves may come before it.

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
  /-- Rates at which immunity is lost. For `γ i = 0` it lasts for life. -/
  γ : Fin n → ℝ
  /-- Vaccination rates of the susceptible. -/
  ν : Fin n → ℝ
  /-- Birth rates, equal to the death rates. -/
  μ : Fin n → ℝ

variable {n : ℕ}

namespace Rates

/-- The standing assumptions: no rate is negative, `α i`, `δI i + μ i` and `γ i + μ i` are positive, and the network
is connected in the sense that an infection can get from every city to every city, directly or through others,
by people in either stage. For one city this means `0 < βA + βI`. Lifelong immunity, `γ i = 0`, is allowed if there are
births, `0 < μ i`. -/
structure Valid (r : Rates n) : Prop where
  βA_nonneg : ∀ i j, 0 ≤ r.βA i j
  βI_nonneg : ∀ i j, 0 ≤ r.βI i j
  irreducible : (r.βA + r.βI).IsIrreducible
  α_pos : ∀ i, 0 < r.α i
  δA_nonneg : ∀ i, 0 ≤ r.δA i
  δI_nonneg : ∀ i, 0 ≤ r.δI i
  γ_nonneg : ∀ i, 0 ≤ r.γ i
  ν_nonneg : ∀ i, 0 ≤ r.ν i
  μ_nonneg : ∀ i, 0 ≤ r.μ i
  leave_I : ∀ i, 0 < r.δI i + r.μ i
  leave_R : ∀ i, 0 < r.γ i + r.μ i

/-- The fraction of susceptible people in city `i` without infection. -/
noncomputable def S₀ (r : Rates n) (i : Fin n) : ℝ :=
  (r.γ i + r.μ i) / (r.γ i + r.μ i + r.ν i)

/-- The fraction of immune people in city `i` without infection, due to vaccination alone. -/
noncomputable def R₀ (r : Rates n) (i : Fin n) : ℝ :=
  r.ν i / (r.γ i + r.μ i + r.ν i)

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

/-- **The other starts**: every solution that starts in `Γ̄` with nobody who can still infect others converges to the
state without infection. The starts here and in `Attracts` are together all starts in `Γ̄`. -/
def Fades (r : Rates n) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) → ¬ r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 r.S₀) ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 r.R₀)

/-- **Extinction**: every solution that starts in `Γ̄` converges to the state without infection. -/
def DiesOut (r : Rates n) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ, r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) →
    Tendsto S atTop (𝓝 r.S₀) ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 r.R₀)

end Rates

/-! ## The results -/

/-- **Solutions.** Every start in `Γ̄` has a solution for all `t ≥ 0`. It stays in `Γ̄`, and it is the only one,
among all solutions of the equations. -/
theorem solutions (r : Rates n) (hr : r.Valid) (s a i q : Fin n → ℝ) (h : Admissible s a i q) :
    ∃ S A I R : ℝ → Fin n → ℝ, (S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = q) ∧ r.Solves S A I R ∧
      (∀ t, 0 ≤ t → Admissible (S t) (A t) (I t) (R t)) ∧
      ∀ S' A' I' R' : ℝ → Fin n → ℝ, S' 0 = s ∧ A' 0 = a ∧ I' 0 = i ∧ R' 0 = q → r.Solves S' A' I' R' →
        ∀ t, 0 ≤ t → S' t = S t ∧ A' t = A t ∧ I' t = I t ∧ R' t = R t := by
  sorry

/-- **If `R0 ≤ 1`, the infection dies out**, for all rates: there is no equilibrium with infection, the state
without infection is stable, and every solution converges to it. -/
theorem extinction (r : Rates n) (hr : r.Valid) (hR0 : r.R0 ≤ 1) :
    (∀ S A I R : Fin n → ℝ, ¬ r.Endemic S A I R) ∧ r.Stable r.S₀ 0 0 r.R₀ ∧ r.DiesOut := by
  sorry

/-- **If `1 < R0`, the infection settles**, for all rates. The state without infection is not stable. There is exactly
one equilibrium with infection. There all cities have susceptible people and people in both stages, and immune people
if anybody there ever becomes immune. It is stable, and every solution that starts in `Γ̄` with somebody who can still
infect others converges to it. All other solutions that start in `Γ̄` converge to the state without infection. -/
theorem convergence (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0) :
    ¬ r.Stable r.S₀ 0 0 r.R₀ ∧ r.Fades ∧
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧
      (∀ S' A' I' R' : Fin n → ℝ, r.Endemic S' A' I' R' → S' = S ∧ A' = A ∧ I' = I ∧ R' = R) ∧
      (∀ i, 0 < S i ∧ S i < r.S₀ i ∧ 0 < A i ∧ 0 < I i ∧
        (0 < r.δA i ∨ 0 < r.δI i ∨ 0 < r.ν i → 0 < R i)) ∧
      r.Stable S A I R ∧ r.Attracts S A I R := by
  sorry

end NetworkSAIRS
