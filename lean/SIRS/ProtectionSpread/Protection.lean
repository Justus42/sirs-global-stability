module

public import SIRS.ProtectionSpread.Statement
public import SIRS.ProtectionSpread.Transform

@[expose] public section

/-!
# The protection curve of a distribution

`stillProtected μ` is antitone, integrable with integral `mean μ`, and its Fourier coefficients are those of `μ`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.ProtectionSpread

variable {μ : Measure ℝ}

lemma stillProtected_nonneg (μ : Measure ℝ) (a : ℝ) : 0 ≤ stillProtected μ a := measureReal_nonneg

lemma IsDuration.stillProtected_le_one (h : IsDuration μ) (a : ℝ) : stillProtected μ a ≤ 1 := by
  have := h.isProbabilityMeasure; exact measureReal_le_one

lemma IsDuration.antitone (h : IsDuration μ) : Antitone (stillProtected μ) := by
  have := h.isProbabilityMeasure
  exact fun a b hab => measureReal_mono (Ioi_subset_Ioi hab)

lemma IsDuration.integral_stillProtected (h : IsDuration μ) : ∫ a in Ioi 0, stillProtected μ a = mean μ :=
  (h.integrable.integral_eq_integral_meas_lt h.nonneg).symm

lemma IsDuration.mean_pos' (h : IsDuration μ) : 0 < mean μ := h.mean_pos

lemma IsDuration.integrableOn (h : IsDuration μ) : IntegrableOn (stillProtected μ) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [h.integral_stillProtected]; exact h.mean_pos'.ne')

/-- Integration over the time since the infection first, or over the time of protection first. -/
lemma IsDuration.integral_mul (h : IsDuration μ) {φ : ℝ → ℂ} (hφ : Continuous φ) (hb : ∀ a, ‖φ a‖ ≤ 1) :
    ∫ a in Ioi 0, (stillProtected μ a : ℂ) * φ a = ∫ x, (∫ a in (0 : ℝ)..x, φ a) ∂μ := by
  have := h.isProbabilityMeasure
  set G : ℝ → ℝ → ℂ := fun a x => indicator (Iio x) φ a with hG
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have hGm : Measurable (Function.uncurry G) := by
    have : Function.uncurry G = indicator {q : ℝ × ℝ | q.1 < q.2} (fun q => φ q.1) := by
      ext q; simp [hG, Function.uncurry, indicator]
    rw [this]
    exact (hφ.measurable.comp measurable_fst).indicator hS
  have hn : ∀ a, ∫ x, ‖G a x‖ ∂μ = stillProtected μ a * ‖φ a‖ := by
    intro a
    have : (fun x => ‖G a x‖) = indicator (Ioi a) (fun _ => ‖φ a‖) := by
      ext x; by_cases hx : a < x <;> simp [hG, indicator, hx]
    rw [this, integral_indicator_const _ measurableSet_Ioi]; rfl
  have h1 : ∀ a, (stillProtected μ a : ℂ) * φ a = ∫ x, G a x ∂μ := by
    intro a
    have : (fun x => G a x) = indicator (Ioi a) (fun _ => φ a) := by
      ext x; by_cases hx : a < x <;> simp [hG, indicator, hx]
    rw [this, integral_indicator_const _ measurableSet_Ioi, Complex.real_smul]; rfl
  have hint : Integrable (Function.uncurry G) ((volume.restrict (Ioi 0)).prod μ) := by
    rw [integrable_prod_iff hGm.aestronglyMeasurable]
    refine ⟨.of_forall fun a => ?_, ?_⟩
    · refine Integrable.of_bound (hGm.comp measurable_prodMk_left).aestronglyMeasurable 1 (.of_forall fun x => ?_)
      exact (norm_indicator_le_norm_self _ _).trans (hb a)
    · have : (fun a => ∫ x, ‖Function.uncurry G (a, x)‖ ∂μ) = fun a => stillProtected μ a * ‖φ a‖ := by ext a; exact hn a
      rw [this]
      exact h.integrableOn.mul_bdd (c := 1) hφ.norm.aestronglyMeasurable (.of_forall fun a => by simpa using hb a)
  simp_rw [h1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [h.nonneg] with x hx
  rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo, hG]
  simp only
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]

lemma IsDuration.sin_integrable (h : IsDuration μ) (ω : ℝ) : Integrable (fun x => Real.sin (ω * x)) μ := by
  have := h.isProbabilityMeasure
  exact Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => Real.abs_sin_le_one _)

lemma IsDuration.cos_integrable (h : IsDuration μ) (ω : ℝ) : Integrable (fun x => Real.cos (ω * x)) μ := by
  have := h.isProbabilityMeasure
  exact Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => Real.abs_cos_le_one _)

/-- The first Fourier coefficient of the protection. -/
lemma IsDuration.tr_one (h : IsDuration μ) {ω : ℝ} (hω : 0 < ω) :
    tr ω (fun a => (stillProtected μ a : ℂ)) 1 =
      ((∫ x, Real.sin (ω * x) ∂μ) / ω : ℝ) - ((1 - ∫ x, Real.cos (ω * x) ∂μ) / ω : ℝ) * Complex.I := by
  have := h.isProbabilityMeasure
  have hωC : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  rw [tr, h.integral_mul (by fun_prop) fun a => (Complex.norm_exp_ofReal_mul_I _).le]
  have hc : (-(ω * Complex.I) : ℂ) ≠ 0 := by simp [hωC]
  have h1 : ∀ x : ℝ, ∫ a in (0 : ℝ)..x, Complex.exp ((-((1 : ℤ) * (ω * a)) : ℝ) * Complex.I) =
      ((Real.sin (ω * x) / ω : ℝ) : ℂ) - ((1 - Real.cos (ω * x)) / ω : ℝ) * Complex.I := by
    intro x
    have e : ∀ a : ℝ, Complex.exp ((-((1 : ℤ) * (ω * a)) : ℝ) * Complex.I) = Complex.exp (-(ω * Complex.I) * a) := fun a => by
      push_cast; ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have e2 : (-(ω * Complex.I) * x : ℂ) = (-(ω * x) : ℝ) * Complex.I := by push_cast; ring
    rw [e2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [h1]
  have i1 := (h.sin_integrable ω).div_const ω
  have i2 := ((integrable_const (1 : ℝ)).sub (h.cos_integrable ω)).div_const ω
  have e1 := integral_sub (μ := μ) (i1.ofReal (𝕜 := ℂ)) ((i2.ofReal (𝕜 := ℂ)).mul_const Complex.I)
  refine e1.trans ?_
  have e2 : ∫ x, (1 - Real.cos (ω * x)) ∂μ = 1 - ∫ x, Real.cos (ω * x) ∂μ := by
    rw [integral_sub (integrable_const _) (h.cos_integrable ω)]; simp
  congr 1
  · refine (integral_ofReal (𝕜 := ℂ)).trans ?_
    rw [integral_div]; rfl
  · rw [integral_mul_const]
    congr 1
    refine (integral_ofReal (𝕜 := ℂ)).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_div, e2]; rfl

lemma IsDuration.sq_add_sq_le (h : IsDuration μ) (ω : ℝ) :
    (∫ x, Real.cos (ω * x) ∂μ) ^ 2 + (∫ x, Real.sin (ω * x) ∂μ) ^ 2 ≤ 1 := by
  have := h.isProbabilityMeasure
  set c := ∫ x, Real.cos (ω * x) ∂μ
  set s := ∫ x, Real.sin (ω * x) ∂μ
  have h1 : c * c + s * s = ∫ x, (c * Real.cos (ω * x) + s * Real.sin (ω * x)) ∂μ := by
    rw [integral_add ((h.cos_integrable ω).const_mul _) ((h.sin_integrable ω).const_mul _), integral_const_mul, integral_const_mul]
  have h2 : ∫ x, (c * Real.cos (ω * x) + s * Real.sin (ω * x)) ∂μ ≤ ∫ _, (1 + (c ^ 2 + s ^ 2)) / 2 ∂μ := by
    refine integral_mono (((h.cos_integrable ω).const_mul _).add ((h.sin_integrable ω).const_mul _)) (integrable_const _) fun x => ?_
    simp only
    nlinarith [sq_nonneg (c - Real.cos (ω * x)), sq_nonneg (s - Real.sin (ω * x)), Real.sin_sq_add_cos_sq (ω * x)]
  simp only [integral_const, probReal_univ, one_smul] at h2
  nlinarith

/-- If the sine mean is negative, some people are protected for longer than half a period. -/
lemma IsDuration.exists_protected (h : IsDuration μ) {ω : ℝ} (hω : 0 < ω) (hs : ∫ x, Real.sin (ω * x) ∂μ < 0) :
    ∃ D, Real.pi / ω < D ∧ 0 < stillProtected μ D := by
  have := h.isProbabilityMeasure
  by_contra! hc
  have h0 : ∀ D, Real.pi / ω < D → μ (Ioi D) = 0 := fun D hD => by
    have := le_antisymm (hc D hD) (stillProtected_nonneg μ D)
    simpa [stillProtected, measureReal_eq_zero_iff] using this
  have h1 : μ (Ioi (Real.pi / ω)) = 0 := by
    have e : Ioi (Real.pi / ω) = ⋃ n : ℕ, Ioi (Real.pi / ω + 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [mem_Ioi, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [e, measure_iUnion_null_iff]
    intro n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact h0 _ (by linarith)
  refine absurd hs (not_lt.2 (integral_nonneg_of_ae ?_))
  filter_upwards [h.nonneg, compl_mem_ae_iff.2 h1] with x hx hx2
  have hx3 : x ≤ Real.pi / ω := not_lt.1 hx2
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rwa [le_div_iff₀ hω, mul_comm] at hx3

end SIRS.ProtectionSpread
