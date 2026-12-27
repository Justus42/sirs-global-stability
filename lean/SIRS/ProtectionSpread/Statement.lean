module

public import SIRS.FixedProtection.Statement

@[expose] public section

/-!
# SIRS with an arbitrary distribution of the time of protection: little variation gives permanent waves (statement)

The model is the one of `SIRS.FixedProtection`: one closed population of size 1, `Q a` is the probability of being still
protected at time `a` after the infection, `lam a` is the mean infectivity at time `a`, and `FixedProtection.IsCourse` are the
equations for the susceptible fraction `S` and the force of infection `F` after a given past.

Here the time of protection is random with an **arbitrary distribution** `μ`, a probability measure on `[0, ∞)` with a finite
mean. It counts from the infection to the return of full susceptibility, so it includes the infectious period. Then
`Q = stillProtected μ`, that is `Q a = μ (a, ∞)`. Protection is complete until it ends.

Infectivity is only restricted as in `SIRS.InfectionAge`: it is measurable, bounded, and nobody infects others after the end of
their own protection (`IsInfectivity`).

**Variation** is the standard deviation divided by the mean.

**Statements.**

* `LeastVariation`: if `∫ sin (ω x) ∂μ` is nonnegative for every `ω > 0` (`SineCondition`), the variation is at least
  `√(π² / 8 - 1)`, which is more than `0.4834`.
* `LeastVariationSharp`: this bound is attained.
* `WavesExist`: if `∫ sin (ω x) ∂μ` is negative for some `ω > 0`, there is for every `R` between `1` and an explicit bound an
  infectivity with basic reproduction number `R` and a permanent wave of period `2 * π / ω`.
* `LittleVariationGivesWaves`: if the variation is at most `0.4834`, whatever the form of the distribution, there are permanent
  waves for some infectivity, for every `R > 1` close enough to `1`.
* `GammaWaves`: the same for the gamma distribution of every shape `k > 2`. Its variation is `1 / √k`.
* `MeanDuration`, `FixedTimeCase`: two checks of the definitions.

**What is not stated.** The infectivity belongs to the wave: it is constructed for the given `μ` and `R`, and nothing is said about a
given disease. The waves of the proof are small. Nothing is said about their stability, about other starts, about `R` above the
bound, or about variation above `0.4834` in general: `LeastVariation` has no converse.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SIRS.ProtectionSpread

/-! ## The time of protection -/

/-- The admissible distributions of the time of protection: the time is never negative, and its mean is finite and
positive. -/
structure IsDuration (μ : Measure ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ x
  integrable : Integrable (fun x => x) μ
  mean_pos : 0 < ∫ x, x ∂μ

/-- The probability of being still protected at time `a` after the infection. -/
noncomputable def stillProtected (μ : Measure ℝ) (a : ℝ) : ℝ := μ.real (Ioi a)

/-- The mean time of protection. -/
noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

/-- The variation of the time of protection: standard deviation divided by mean. It is only used if the variance is
finite. -/
noncomputable def variation (μ : Measure ℝ) : ℝ := √(∫ x, (x - mean μ) ^ 2 ∂μ) / mean μ

/-- The mean of `sin (ω x)` is not negative for any frequency `ω`. -/
def SineCondition (μ : Measure ℝ) : Prop := ∀ ω > 0, 0 ≤ ∫ x, Real.sin (ω * x) ∂μ

/-! ## Infectivity and waves -/

/-- The admissible infectivities if `Q` describes the protection, as in `InfectionAge.Params.Valid`. Only the values at times
`0 ≤ a` matter. -/
structure IsInfectivity (Q lam : ℝ → ℝ) : Prop where
  measurable : Measurable lam
  nonneg : ∀ a, 0 ≤ a → 0 ≤ lam a
  /-- Infectivity is bounded and ends with the protection at the latest. -/
  le : ∃ C, ∀ a, 0 ≤ a → lam a ≤ C * Q a

/-- After the past `J₀` the infection goes through the same wave again and again, with period `p`, and the past is part of the
same wave. -/
structure IsWave (Q lam : ℝ → ℝ) (p : ℝ) (J₀ S F : ℝ → ℝ) : Prop where
  past : FixedProtection.IsPast Q J₀
  course : FixedProtection.IsCourse Q lam J₀ S F
  period_pos : 0 < p
  past_periodic : ∀ u < 0, J₀ (u - p) = J₀ u
  /-- The number of infections per unit of time in the last period before time `0` is the one of the wave. -/
  past_fits : ∀ u ∈ Ico (-p) 0, J₀ u = S (u + p) * F (u + p)
  S_periodic : ∀ t, 0 ≤ t → S (t + p) = S t
  F_periodic : ∀ t, 0 ≤ t → F (t + p) = F t
  S_pos : ∀ t, 0 ≤ t → 0 < S t
  S_lt_one : ∀ t, 0 ≤ t → S t < 1
  F_pos : ∀ t, 0 ≤ t → 0 < F t
  /-- The course does not settle, neither at an equilibrium nor anywhere else. -/
  S_no_limit : ¬ ∃ s, Tendsto S atTop (𝓝 s)
  F_no_limit : ¬ ∃ f, Tendsto F atTop (𝓝 f)

/-- With the time of protection distributed as `μ`, there are an admissible infectivity with basic reproduction number `R` and a
past after which there is a permanent wave of period `p`. -/
def HasWave (μ : Measure ℝ) (R p : ℝ) : Prop :=
  ∃ lam J₀ S F : ℝ → ℝ, IsInfectivity (stillProtected μ) lam ∧ ∫ a in Ioi 0, lam a = R ∧
    IsWave (stillProtected μ) lam p J₀ S F

/-- The upper bound for the basic reproduction number in `WavesExist`. -/
noncomputable def waveBound (μ : Measure ℝ) (ω : ℝ) : ℝ :=
  1 + 2 * ω * mean μ * (-∫ x, Real.sin (ω * x) ∂μ) /
    ((∫ x, Real.sin (ω * x) ∂μ) ^ 2 + (1 - ∫ x, Real.cos (ω * x) ∂μ) ^ 2)

/-! ## The statements -/

/-- **The least variation under the sine condition** is `√(π² / 8 - 1)`, about 48.3 percent. If the variance is infinite, there is
nothing to show. -/
def LeastVariation : Prop :=
  0.4834 < √(Real.pi ^ 2 / 8 - 1) ∧
  ∀ μ : Measure ℝ, IsDuration μ → Integrable (fun x => x ^ 2) μ → SineCondition μ → √(Real.pi ^ 2 / 8 - 1) ≤ variation μ

/-- **The bound is attained**, so it cannot be improved. -/
def LeastVariationSharp : Prop :=
  ∃ μ : Measure ℝ, IsDuration μ ∧ Integrable (fun x => x ^ 2) μ ∧ SineCondition μ ∧ variation μ = √(Real.pi ^ 2 / 8 - 1)

/-- **Permanent waves whenever the sine condition fails.** If the mean of `sin (ω x)` is negative, then `1 < waveBound μ ω`, and for
every `R` between them there are an infectivity with basic reproduction number `R` and a wave of period `2 * π / ω`. -/
def WavesExist : Prop :=
  ∀ μ : Measure ℝ, IsDuration μ → ∀ ω > 0, ∫ x, Real.sin (ω * x) ∂μ < 0 →
    1 < waveBound μ ω ∧ ∀ R, 1 < R → R < waveBound μ ω → HasWave μ R (2 * Real.pi / ω)

/-- **Little variation gives permanent waves.** If the time of protection varies by at most 48.34 percent of its mean, whatever the
form of its distribution, there is a frequency `ω` such that for every `R > 1` close enough to `1` there are an infectivity with
basic reproduction number `R` and a wave of period `2 * π / ω`. -/
def LittleVariationGivesWaves : Prop :=
  ∀ μ : Measure ℝ, IsDuration μ → Integrable (fun x => x ^ 2) μ → variation μ ≤ 0.4834 →
    ∃ ω > 0, ∃ R₁ > 1, ∀ R, 1 < R → R < R₁ → HasWave μ R (2 * Real.pi / ω)

/-- **Gamma distributions of shape `k > 2`** and any rate `r`, so with any mean `k / r`: their variation is `1 / √k`, below
`1 / √2`, and there are permanent waves. -/
def GammaWaves : Prop :=
  ∀ k > 2, ∀ r > 0, IsDuration (gammaMeasure k r) ∧ mean (gammaMeasure k r) = k / r ∧ variation (gammaMeasure k r) = 1 / √k ∧
    ∃ ω > 0, ∃ R₁ > 1, ∀ R, 1 < R → R < R₁ → HasWave (gammaMeasure k r) R (2 * Real.pi / ω)

/-- The mean of the distribution is the mean time of protection in the sense of `SIRS.FixedProtection`, the integral of the
probability of being still protected. -/
def MeanDuration : Prop :=
  ∀ μ : Measure ℝ, IsDuration μ → IntegrableOn (stillProtected μ) (Ioi 0) ∧ ∫ a in Ioi 0, stillProtected μ a = mean μ

/-- If the time of protection is always `r`, the variation is `0` and this is the protection of `SIRS.FixedProtection`. -/
def FixedTimeCase : Prop :=
  ∀ r > 0, IsDuration (Measure.dirac r) ∧ variation (Measure.dirac r) = 0 ∧
    stillProtected (Measure.dirac r) = FixedProtection.fixedTime r

end SIRS.ProtectionSpread
