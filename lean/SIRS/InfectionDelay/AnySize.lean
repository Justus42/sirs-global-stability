module

public import SIRS.InfectionDelay.Statement

@[expose] public section

/-!
# SIRS with a fixed delay and saturated infection, population of any size at the start (statement)

The same system as in `Statement.lean`, without the restriction that the population has the size `B / μ` at time `0`. So the
starts are those of the paper of Enatsu, Nakata and Muroya, and a few more: `S`, `I`, `R` need not be positive at time `0`, it
is enough that they are not negative and that there was some infection in `[-h, 0]`. The size of the population is no longer
constant, but tends to `B / μ`.

`GloballyAsymptoticallyStable` has the usual two parts. A course that starts near the equilibrium stays near it, where near
at the start means near on all of `[-h, 0]` for `I`. And every course with infection in the start tends to the equilibrium.

**Statements.**

* `ExactlyOneCourseAnySize`: every start has exactly one course, and in it nothing is negative.
* `StableAnySize`: for `1 < R0` and `0 < δ` the equilibrium with infection is globally asymptotically stable.
* `BothFailAnySize`: the same if the conditions (6.2) and (6.3) of the paper both fail. That this case occurs is
  `BothFailExample`.

**Not covered.** Distributed delays, that is system (1.1) of the paper; functions `G` other than the one above; `δ = 0`, for
which condition (6.3) of the paper holds; `R0 ≤ 1`; the speed of convergence.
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

/-- The equilibrium `(S₁, I₁, R₁)` is globally asymptotically stable among all courses with infection in the start. A start
near the equilibrium has infection, because `0 < I₁`. -/
structure GloballyAsymptoticallyStable (P : Params) (S₁ I₁ R₁ : ℝ) : Prop where
  /-- Courses that start near the equilibrium stay near it. -/
  stays_near : ∀ η > 0, ∃ ζ > 0, ∀ A : Start, A.Admissible P →
    |A.S₀ - S₁| < ζ → (∀ θ ∈ Icc (-P.h) 0, |A.I₀ θ - I₁| < ζ) → |A.R₀ - R₁| < ζ →
      ∀ S I R : ℝ → ℝ, IsCourse P A S I R → ∀ t, 0 ≤ t → |S t - S₁| < η ∧ |I t - I₁| < η ∧ |R t - R₁| < η
  /-- Every course with infection in the start tends to the equilibrium. -/
  tends : ∀ A : Start, A.Admissible P → A.Infected P → ∀ S I R : ℝ → ℝ, IsCourse P A S I R →
    Tendsto S atTop (𝓝 S₁) ∧ Tendsto I atTop (𝓝 I₁) ∧ Tendsto R atTop (𝓝 R₁)

/-- **The equilibrium with infection is globally asymptotically stable**, if `1 < R0` and `0 < δ`, whatever the delay, the
other rates and the size of the population at the start. By `EndemicLevel` there is exactly one such equilibrium. -/
def StableAnySize : Prop :=
  ∀ P : Params, P.Valid → 0 < P.δ → 1 < P.R0 → ∀ S₁ I₁ R₁ : ℝ, IsEndemic P S₁ I₁ R₁ →
    GloballyAsymptoticallyStable P S₁ I₁ R₁

/-- **The case in which both conditions of the paper fail.** There, too, the equilibrium with infection is globally
asymptotically stable. Here `0 < δ` need not be assumed, it follows. -/
def BothFailAnySize : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 → ∀ S₁ I₁ R₁ : ℝ, IsEndemic P S₁ I₁ R₁ →
    ¬ FastLoss P → ∀ C₁ C₂ : ℝ, Constants P I₁ C₁ C₂ → ¬ SlowLoss P C₁ C₂ →
      GloballyAsymptoticallyStable P S₁ I₁ R₁

end SIRS.InfectionDelay
