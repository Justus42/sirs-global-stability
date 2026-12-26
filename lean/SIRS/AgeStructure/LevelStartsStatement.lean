module

public import SIRS.AgeStructure.ExistenceStatement
public import SIRS.AgeStructure.LevelsStatement

@[expose] public section

/-!
# SIRS with age structure: solutions that settle at each of two stable levels (statement)

`TwoLevelsTheorem` speaks about all solutions that are near an equilibrium at some time `t₀ > 0`, but not about
whether there are any besides the equilibria. `ExistenceTheorem` gives a solution for every state at time `0`.
`LevelStartsTheorem` joins the two: every admissible state at time `0` near one of the two equilibria is the start
of exactly one solution, this solution tends to that equilibrium, and there are such states besides the equilibrium.

The bounds are those of `TwoLevelsTheorem`, but not attained: between time `0` and `t₀` the distance may grow a
little.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

namespace Params

/-- The states `(S₀, I₀, R₀)` and `(S', I', R')` differ at every age below `ω` by at most the part `ε` of the
population of this age. Unlike in `Near`, nothing is asked at the age `ω`, as in `IsStart`. -/
def NearStart (P : Params) (ε : ℝ) (S₀ I₀ R₀ S' I' R' : ℝ → ℝ) : Prop :=
  ∀ a ∈ Ico 0 P.ω, |S₀ a - S' a| ≤ ε * P.pop a ∧ |I₀ a - I' a| ≤ ε * P.pop a ∧ |R₀ a - R' a| ≤ ε * P.pop a

/-- For every admissible state at time `0` that differs from `(S', I', R')` by at most the part `ε` of the
population at every age, there is exactly one solution that starts there, and it tends to `(S', I', R')`,
uniformly in age. -/
def AttractsStarts (P : Params) (ε : ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  ∀ S₀ I₀ R₀ : ℝ → ℝ, P.IsStart S₀ I₀ R₀ → P.NearStart ε S₀ I₀ R₀ S' I' R' →
    ∃ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R ∧ P.StartsAt S I R S₀ I₀ R₀ ∧
      (∀ S₁ I₁ R₁ : ℝ → ℝ → ℝ, P.IsSolutionAE S₁ I₁ R₁ → P.StartsAt S₁ I₁ R₁ S₀ I₀ R₀ →
        ∀ t > 0, EqOn (S₁ t) (S t) (Icc 0 P.ω) ∧ EqOn (I₁ t) (I t) (Icc 0 P.ω) ∧
          EqOn (R₁ t) (R t) (Icc 0 P.ω)) ∧
      P.TendsTo S I R S' I' R'

/-- There is an admissible state at time `0` that differs from `(S', I', R')` by at most the part `ε` of the
population at every age, and in which the total number of infected people is not that of `(S', I', R')`. So the
two do not only differ on a null set of ages, which would not matter by `AlmostEqualTheorem`. -/
def HasOtherStart (P : Params) (ε : ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  ∃ S₀ I₀ R₀ : ℝ → ℝ, P.IsStart S₀ I₀ R₀ ∧ P.NearStart ε S₀ I₀ R₀ S' I' R' ∧
    ∫ a in 0..P.ω, I₀ a ≠ ∫ a in 0..P.ω, I' a

end Params

/-- **Solutions at both levels.** For the rates `levelRates B` there are two equilibria with infection, a low one
with a level between 1/50 and 1/20 and a high one with a level between 3 and 5. Let `ε` be positive, and less than
1/1100 for the low one and less than 1/7 for the high one. Then every admissible state at time `0` that differs
from the equilibrium by at most the part `ε` of the population at every age is the start of exactly one solution,
this solution tends to the equilibrium, and there is such a state with another total number of infected people. -/
def LevelStartsTheorem : Prop :=
  ∀ B > 0, ∃ S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ,
    ((levelRates B).IsEndemicAE S₁ I₁ R₁ ∧ level B I₁ ∈ Ioo (1 / 50) (1 / 20) ∧
      ∀ ε > 0, ε < 1 / 1100 →
        (levelRates B).AttractsStarts ε S₁ I₁ R₁ ∧ (levelRates B).HasOtherStart ε S₁ I₁ R₁) ∧
    ((levelRates B).IsEndemicAE S₂ I₂ R₂ ∧ level B I₂ ∈ Ioo 3 5 ∧
      ∀ ε > 0, ε < 1 / 7 →
        (levelRates B).AttractsStarts ε S₂ I₂ R₂ ∧ (levelRates B).HasOtherStart ε S₂ I₂ R₂)

end SIRS.AgeStructure
