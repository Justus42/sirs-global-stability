module

public import SIRS.ProtectionSpread.Wave
public import SIRS.ProtectionSpread.Variation
public import SIRS.ProtectionSpread.Sharp
public import SIRS.ProtectionSpread.Gamma

@[expose] public section

/-!
# The statements of `Statement.lean`, proved
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SIRS.ProtectionSpread

variable {μ : Measure ℝ}

lemma IsDuration.variance (h : IsDuration μ) (h2 : Integrable (fun x => x ^ 2) μ) :
    ∫ x, (x - mean μ) ^ 2 ∂μ = ∫ x, x ^ 2 ∂μ - mean μ ^ 2 := by
  have := h.isProbabilityMeasure
  have e : ∀ x, (x - mean μ) ^ 2 = x ^ 2 - 2 * mean μ * x + mean μ ^ 2 := fun x => by ring
  simp_rw [e]
  have i1 : Integrable (fun x => 2 * mean μ * x) μ := h.integrable.const_mul _
  have i2 : Integrable (fun x => x ^ 2 - 2 * mean μ * x) μ := h2.sub i1
  rw [integral_add i2 (integrable_const _), integral_sub h2 i1, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  change _ - 2 * mean μ * mean μ + _ = _
  ring

theorem leastVariation : LeastVariation := by
  refine ⟨?_, fun μ h h2 hs => ?_⟩
  · refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [Real.pi_gt_d6]
  · have := h.isProbabilityMeasure
    have h0 := h.mean_pos'
    have h1 := second_moment h.nonneg h.integrable h2 h.mean_pos hs
    change Real.pi ^ 2 / 8 * mean μ ^ 2 ≤ _ at h1
    rw [variation, le_div_iff₀ h0, h.variance h2]
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : 0 ≤ Real.pi ^ 2 / 8 - 1 := by nlinarith [Real.pi_gt_three]
    rw [mul_pow, Real.sq_sqrt h3]
    linarith

lemma sharp_prob : IsProbabilityMeasure sharp := by
  refine ⟨?_⟩
  have h := integral_sharp fun _ => 1
  simp only [mul_one, sharp_mass] at h
  have h2 : sharp.real univ = 1 := by simpa using h
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h2
  exact h2

lemma sharp_mem : ∀ᵐ x ∂sharp, x ∈ Ioc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem leastVariationSharp : LeastVariationSharp := by
  have := sharp_prob
  have hp := Real.pi_pos
  have hm : mean sharp = 4 / Real.pi ^ 2 := by rw [mean, integral_sharp, sharp_mean]
  have h : IsDuration sharp := by
    refine ⟨sharp_prob, sharp_mem.mono fun x hx => hx.1.le, ?_, ?_⟩
    · exact Integrable.of_bound (by fun_prop) 1 (sharp_mem.mono fun x hx => by
        rw [Real.norm_of_nonneg hx.1.le]; exact hx.2)
    · change 0 < mean sharp
      rw [hm]; positivity
  have h2 : Integrable (fun x => x ^ 2) sharp :=
    Integrable.of_bound (by fun_prop) 1 (sharp_mem.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg x)]; exact pow_le_one₀ hx.1.le hx.2)
  refine ⟨sharp, h, h2, fun ω hω => ?_, ?_⟩
  · rw [integral_sharp]; exact sharp_sine hω
  · rw [variation, h.variance h2, hm, integral_sharp, sharp_second, div_eq_iff (by positivity)]
    have e : (4 / Real.pi ^ 2 : ℝ) = √((4 / Real.pi ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    nth_rewrite 2 [e]
    have h3 : 0 ≤ Real.pi ^ 2 / 8 - 1 := by nlinarith [Real.pi_gt_three]
    rw [← Real.sqrt_mul h3]
    congr 1
    field_simp
    ring

theorem wavesExist : WavesExist := by
  intro μ h ω hω hs
  refine ⟨?_, fun R hR hRb => hasWave h hω hs hR hRb⟩
  have h0 := h.mean_pos'
  have h1 : 0 < (∫ x, Real.sin (ω * x) ∂μ) ^ 2 + (1 - ∫ x, Real.cos (ω * x) ∂μ) ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (neg_pos.2 hs) 2 |>.trans_eq (by ring)) (sq_nonneg _)
  have h2 : 0 < -∫ x, Real.sin (ω * x) ∂μ := neg_pos.2 hs
  have : 0 < 2 * ω * mean μ * (-∫ x, Real.sin (ω * x) ∂μ) /
    ((∫ x, Real.sin (ω * x) ∂μ) ^ 2 + (1 - ∫ x, Real.cos (ω * x) ∂μ) ^ 2) := by positivity
  rw [waveBound]; linarith

theorem littleVariationGivesWaves : LittleVariationGivesWaves := by
  intro μ h h2 hv
  have h1 : ¬ SineCondition μ := fun hs =>
    absurd (leastVariation.1.trans_le (leastVariation.2 μ h h2 hs)) (not_lt.2 hv)
  simp only [SineCondition, not_forall, not_le] at h1
  obtain ⟨ω, hω, hs⟩ := h1
  obtain ⟨h3, h4⟩ := wavesExist μ h ω hω hs
  exact ⟨ω, hω, waveBound μ ω, h3, h4⟩

theorem gammaWaves : GammaWaves := by
  intro k hk r hr
  have hk0 : 0 < k := by linarith
  have hm : mean (gammaMeasure k r) = k / r := gamma_mean hk0 hr
  have h : IsDuration (gammaMeasure k r) := by
    refine ⟨isProbabilityMeasure_gammaMeasure hk0 hr, gamma_nonneg k r, Integrable.of_integral_ne_zero ?_, ?_⟩ <;>
    rw [gamma_mean hk0 hr]
    · positivity
    · positivity
  have h2 : Integrable (fun x => x ^ 2) (gammaMeasure k r) :=
    Integrable.of_integral_ne_zero (by rw [gamma_second hk0 hr]; positivity)
  refine ⟨h, hm, ?_, ?_⟩
  · rw [variation, h.variance h2, hm, gamma_second hk0 hr]
    have e : k * (k + 1) / r ^ 2 - (k / r) ^ 2 = k / r ^ 2 := by field_simp; ring
    rw [e, Real.sqrt_div hk0.le, Real.sqrt_sq hr.le]
    have hs := Real.sq_sqrt hk0.le
    have hs0 := Real.sqrt_pos.2 hk0
    field_simp
    exact hs
  · obtain ⟨ω, hω, hs⟩ := gamma_sine_neg hk hr
    obtain ⟨h3, h4⟩ := wavesExist _ h ω hω hs
    exact ⟨ω, hω, waveBound _ ω, h3, h4⟩

theorem meanDuration : MeanDuration := fun _ h => ⟨h.integrableOn, h.integral_stillProtected⟩

theorem fixedTimeCase : FixedTimeCase := by
  intro r hr
  have h : IsDuration (Measure.dirac r) := by
    refine ⟨inferInstance, ?_, integrable_dirac (by simp), by rwa [integral_dirac]⟩
    rw [ae_dirac_eq]; exact hr.le
  refine ⟨h, ?_, ?_⟩
  · rw [variation, mean, integral_dirac, integral_dirac]; simp
  · ext a
    rw [stillProtected, FixedProtection.fixedTime, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
    by_cases ha : a < r <;> simp [indicator, ha]

end SIRS.ProtectionSpread
