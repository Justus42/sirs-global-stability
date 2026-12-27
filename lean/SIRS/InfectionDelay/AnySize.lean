module

public import SIRS.InfectionDelay.Statement

@[expose] public section

/-!
# SIRS with a fixed delay and saturated infection, population of any size at the start (statement)

The same system and the same statements as in `Statement.lean`, without the restriction that the population has the size
`B / μ` at time `0`. So the starts are those of the paper of Enatsu, Nakata and Muroya, and a few more: `S`, `I`, `R` need not
be positive at time `0`, it is enough that they are not negative and that there was some infection in `[-h, 0]`. The size of
the population is no longer constant, but tends to `B / μ`.

**Not covered.** The other restrictions of `Statement.lean` remain: a fixed delay, the function `G` above, `0 < δ`, `1 < R0`,
and only the convergence of every course, not that courses that start near the equilibrium stay near it.
-/

open Set Filter Topology

namespace SIRS.InfectionDelay

/-- An admissible start, with a population of any size. -/
structure Start.Admissible (P : Params) (A : Start) : Prop where
  S_nonneg : 0 ≤ A.S₀
  I_continuous : ContinuousOn A.I₀ (Icc (-P.h) 0)
  I_nonneg : ∀ θ ∈ Icc (-P.h) 0, 0 ≤ A.I₀ θ
  R_nonneg : 0 ≤ A.R₀

/-- **Every start has exactly one course.** In it nothing is negative, and the size of the population tends to `B / μ`. -/
def ExactlyOneCourseAnySize : Prop :=
  ∀ P : Params, P.Valid → 0 < P.δ → ∀ A : Start, A.Admissible P →
    ∃ S I R : ℝ → ℝ, IsCourse P A S I R ∧ (∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ R t) ∧
      Tendsto (fun t => S t + I t + R t) atTop (𝓝 (P.B / P.μ)) ∧
      ∀ S' I' R' : ℝ → ℝ, IsCourse P A S' I' R' →
        EqOn S' S (Ici 0) ∧ EqOn I' I (Ici (-P.h)) ∧ EqOn R' R (Ici 0)

/-- **The infection always settles**, whatever the size of the population at the start. Let `1 < R0` and `0 < δ`. Then every
course with infection in the start tends to the equilibrium with infection. -/
def SettlingAnySize : Prop :=
  ∀ P : Params, P.Valid → 0 < P.δ → 1 < P.R0 → ∀ S₁ I₁ R₁ : ℝ, IsEndemic P S₁ I₁ R₁ →
    ∀ A : Start, A.Admissible P → A.Infected P → ∀ S I R : ℝ → ℝ, IsCourse P A S I R →
      Tendsto S atTop (𝓝 S₁) ∧ Tendsto I atTop (𝓝 I₁) ∧ Tendsto R atTop (𝓝 R₁)

/-- **The case in which both conditions of the paper fail**, whatever the size of the population at the start. That this case
occurs is `BothFailExample`. -/
def BothFailAnySize : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 → ∀ S₁ I₁ R₁ : ℝ, IsEndemic P S₁ I₁ R₁ →
    ¬ FastLoss P → ∀ C₁ C₂ : ℝ, Constants P I₁ C₁ C₂ → ¬ SlowLoss P C₁ C₂ →
      ∀ A : Start, A.Admissible P → A.Infected P → ∀ S I R : ℝ → ℝ, IsCourse P A S I R →
        Tendsto S atTop (𝓝 S₁) ∧ Tendsto I atTop (𝓝 I₁) ∧ Tendsto R atTop (𝓝 R₁)

end SIRS.InfectionDelay
