module

public import SIRS.AgeStructure.ConvergenceStatement

@[expose] public section

/-!
# SIRS with age structure: two stable levels of infection (statement)

The model and its assumptions are those of `SIRS.AgeStructure.Statement` and come from Okuwa, Inaba, Kuniya
2019. Solutions are those of `SIRS.AgeStructure.ConvergenceStatement`, equilibria those of
`SIRS.AgeStructure.UniqueStatement`.

`ConvergenceTheorem` says that every solution with infection tends to the same equilibrium if `1 < R0` and
the recovery rate is at most twice the rate at which immunity is lost. `TwoLevelsTheorem` says that this fails
without the condition on the rates: for `levelRates B`, which satisfy all assumptions of the paper, there are
two equilibria with infection, both are stable, and each attracts every solution that starts near it.

The rates are artificial. That a solution exists for a given state at some time is not part of the statement.
Nothing is said about solutions that start elsewhere, and nothing about the number of other equilibria.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

namespace Params

/-- At every age the densities `(S, I, R)` and `(S', I', R')` differ by at most the part `ε` of the
population of this age. -/
def Near (P : Params) (ε : ℝ) (S I R S' I' R' : ℝ → ℝ) : Prop :=
  ∀ a ∈ Icc 0 P.ω, |S a - S' a| ≤ ε * P.pop a ∧ |I a - I' a| ≤ ε * P.pop a ∧ |R a - R' a| ≤ ε * P.pop a

/-- The solution `(S, I, R)` tends to `(S', I', R')`, uniformly in age. -/
def TendsTo (P : Params) (S I R : ℝ → ℝ → ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  TendstoUniformlyOn S S' atTop (Icc 0 P.ω) ∧ TendstoUniformlyOn I I' atTop (Icc 0 P.ω) ∧
    TendstoUniformlyOn R R' atTop (Icc 0 P.ω)

/-- `(S', I', R')` is stable: a solution that is close enough to it at some time stays as close as desired
at all later times. -/
def IsStable (P : Params) (S' I' R' : ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ ε > 0, ∀ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R →
    ∀ t₀ > 0, P.Near ε (S t₀) (I t₀) (R t₀) S' I' R' → ∀ t ≥ t₀, P.Near η (S t) (I t) (R t) S' I' R'

/-- Every solution that at some time differs from `(S', I', R')` by at most the part `ε` of the population at
every age tends to `(S', I', R')`. -/
def AttractsNear (P : Params) (ε : ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  ∀ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R →
    (∃ t₀ > 0, P.Near ε (S t₀) (I t₀) (R t₀) S' I' R') → P.TendsTo S I R S' I' R'

end Params

/-- The susceptibility at each age in `levelRates`. -/
noncomputable def levelSuscept (a : ℝ) : ℝ :=
  if a < 20 then 1 / 20 else if a < 21 then 1 / 10 ^ 8 else if a < 22 then 400
  else if a < 24 then 1 / 10 ^ 8 else if a < 44 then 1 / 20 else 1 / 10 ^ 8

/-- The infectivity at each age in `levelRates`, for `B` births per unit of time. -/
noncomputable def levelInfect (B σ : ℝ) : ℝ :=
  if 22 ≤ σ ∧ σ < 23 then 1 / (40 * B) else if 44 ≤ σ then 4 / (13 * B) else 0

/-- The example, for any number `B` of births per unit of time. The maximal age is `70`.

| age      | susceptibility | recovery `γ` | loss of immunity `δ` | death rate `μ` | infectivity  |
|----------|-----------|---|---|------------|--------------|
| 0 to 20  | 1/20      | 0 | 0 | 0          | 0            |
| 20 to 21 | 1/10 ^ 8  | 8 | 0 | 0          | 0            |
| 21 to 22 | 400       | 0 | 0 | 0          | 0            |
| 22 to 23 | 1/10 ^ 8  | 0 | 8 | 0          | 1/(40 * B)   |
| 23 to 24 | 1/10 ^ 8  | 8 | 0 | 0          | 0            |
| 24 to 44 | 1/20      | 0 | 0 | 0          | 0            |
| 44 to 70 | 1/10 ^ 8  | 0 | 0 | 1/(70 - a) | 4/(13 * B)   |

`β a σ` is the susceptibility at age `a` times the infectivity at age `σ`. -/
noncomputable def levelRates (B : ℝ) : Params where
  ω := 70
  B := B
  m _ := 1 / 57
  μ a := if a < 44 then 0 else 1 / (70 - a)
  γ a := if (20 ≤ a ∧ a < 21) ∨ (23 ≤ a ∧ a < 24) then 8 else 0
  δ a := if 22 ≤ a ∧ a < 23 then 8 else 0
  β a σ := levelSuscept a * levelInfect B σ

/-- The level of infection: the infected people `I σ` of all ages, weighted with their infectivity. The force
of infection on people of age `a` is `levelSuscept a * level B I`. -/
noncomputable def level (B : ℝ) (I : ℝ → ℝ) : ℝ := ∫ σ in 0..70, levelInfect B σ * I σ

/-- Check of the definitions: the force of infection is the susceptibility times the level. -/
theorem force_levelRates (B : ℝ) (I : ℝ → ℝ) (a : ℝ) :
    (levelRates B).force I a = levelSuscept a * level B I := by
  simp only [Params.force, level, levelRates, mul_assoc, intervalIntegral.integral_const_mul]

/-- Every solution whose level stays between `x` and `y` for one maximal life span, from some time `t₀ > 0` to
`t₀ + 70`, tends to `(S', I', R')`. -/
def AttractsLevel (B x y : ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  ∀ S I R : ℝ → ℝ → ℝ, (levelRates B).IsSolutionAE S I R →
    (∃ t₀ > 0, ∀ t ∈ Icc t₀ (t₀ + 70), level B (I t) ∈ Icc x y) →
      (levelRates B).TendsTo S I R S' I' R'

/-- **Two stable levels.** The rates `levelRates B` satisfy all assumptions of the paper, mixing is separable,
and `R0` is between 14.5 and 14.6. There are two equilibria with infection, a low one with a level between
1/50 and 1/20 and a high one with a level between 3 and 5. Both are stable. The low one attracts every
solution that at some time differs from it by at most 1/1100 of the population at every age, the high one
every solution that at some time differs from it by at most 1/7 of the population at every age. Each also
attracts every solution whose level stays between its two bounds for one maximal life span. -/
def TwoLevelsTheorem : Prop :=
  ∀ B > 0, (levelRates B).Valid ∧ (levelRates B).Separable ∧
    (∃ r, (levelRates B).HasR0 r ∧ 14.5 < r ∧ r < 14.6) ∧
    ∃ S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ,
      ((levelRates B).IsEndemicAE S₁ I₁ R₁ ∧ level B I₁ ∈ Ioo (1 / 50) (1 / 20) ∧
        (levelRates B).IsStable S₁ I₁ R₁ ∧ (levelRates B).AttractsNear (1 / 1100) S₁ I₁ R₁ ∧
        AttractsLevel B (1 / 50) (1 / 20) S₁ I₁ R₁) ∧
      ((levelRates B).IsEndemicAE S₂ I₂ R₂ ∧ level B I₂ ∈ Ioo 3 5 ∧
        (levelRates B).IsStable S₂ I₂ R₂ ∧ (levelRates B).AttractsNear (1 / 7) S₂ I₂ R₂ ∧
        AttractsLevel B 3 5 S₂ I₂ R₂)

/-- An addition: there is a third equilibrium with infection, with a level between the other two. Whether
there are more, and whether this one is stable, is not stated. -/
def MiddleLevelTheorem : Prop :=
  ∀ B > 0, ∃ S I R : ℝ → ℝ, (levelRates B).IsEndemicAE S I R ∧ level B I ∈ Ioo (1 / 20) 3

end SIRS.AgeStructure
