module

public import Mathlib

@[expose] public section

/-!
# Gamma distributions: moments, and a frequency with negative sine mean for shape `k > 2`
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SIRS.ProtectionSpread

lemma integral_gamma {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gammaMeasure k r) =
      r ^ k / Real.Gamma k * ∫ x in Ioi 0, x ^ (k - 1) * Real.exp (-(r * x)) * f x := by
  have hm : Measurable (gammaPDF k r) := (measurable_gammaPDFReal k r).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm (by simp [gammaPDF]), ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
  rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
  · rw [indicator_of_notMem (by simpa using h.le), gammaPDF_of_neg h]; simp
  · rw [indicator_of_mem (show x ∈ Ioi 0 from h), gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hk hr x),
      gammaPDFReal, ite_eq_left h.le, smul_eq_mul]
    ring

lemma gamma_nonneg (k r : ℝ) : ∀ᵐ x ∂(gammaMeasure k r), 0 ≤ x := by
  have hm : Measurable (gammaPDF k r) := (measurable_gammaPDFReal k r).ennreal_ofReal
  rw [gammaMeasure, ae_withDensity_iff hm]
  refine .of_forall fun x hx => ?_
  by_contra h
  exact hx (gammaPDF_of_neg (not_le.1 h))

lemma gamma_moment {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (n : ℕ) :
    ∫ x, x ^ n ∂(gammaMeasure k r) = Real.Gamma (k + n) / Real.Gamma k / r ^ n := by
  rw [integral_gamma hk hr]
  have h : ∫ x in Ioi 0, x ^ (k - 1) * Real.exp (-(r * x)) * x ^ n = (1 / r) ^ (k + n) * Real.Gamma (k + n) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have : x ^ (k + n - 1) = x ^ (k - 1) * x ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]; ring_nf
    simp only [this]; ring
  rw [h, Real.rpow_add (by positivity), Real.rpow_natCast, Real.div_rpow zero_le_one hr.le, Real.one_rpow, one_div_pow]
  have := Real.Gamma_pos_of_pos hk
  field_simp

lemma gamma_mean {k r : ℝ} (hk : 0 < k) (hr : 0 < r) : ∫ x, x ∂(gammaMeasure k r) = k / r := by
  have h := gamma_moment hk hr 1
  simp only [pow_one, Nat.cast_one, Real.Gamma_add_one hk.ne'] at h
  rw [h, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hk).ne']

lemma gamma_second {k r : ℝ} (hk : 0 < k) (hr : 0 < r) : ∫ x, x ^ 2 ∂(gammaMeasure k r) = k * (k + 1) / r ^ 2 := by
  have h := gamma_moment hk hr 2
  have e : k + (2 : ℕ) = (k + 1) + 1 := by push_cast; ring
  rw [e, Real.Gamma_add_one (by positivity), Real.Gamma_add_one hk.ne'] at h
  rw [h]
  have := Real.Gamma_pos_of_pos hk
  field_simp

/-! ## The transform -/

section Transform

variable {k r : ℝ}

/-- The transform of the density, up to a constant factor. -/
noncomputable def gammaTransform (k r ω : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), ((x ^ (k - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (ω * x * Complex.I)

lemma gamma_integrand (hk : 0 < k) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ (k - 1) * Real.exp (-(r * x))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr]
  have := Real.Gamma_pos_of_pos hk
  positivity

lemma gamma_integrand_mul (hk : 0 < k) (hr : 0 < r) (ω : ℝ) :
    IntegrableOn (fun x : ℝ => ((x ^ (k - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (ω * x * Complex.I)) (Ioi 0) := by
  refine ((gamma_integrand hk hr).ofReal (𝕜 := ℂ)).mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => ?_)
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- Integration by parts. -/
lemma gammaTransform_succ (hk : 0 < k) (hr : 0 < r) (ω : ℝ) :
    (r - ω * Complex.I) * gammaTransform (k + 1) r ω = k * gammaTransform k r ω := by
  set G : ℝ → ℂ := fun x => ((x ^ k * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (ω * x * Complex.I) with hG
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G
      (k * (((x ^ (k - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (ω * x * Complex.I)) -
        (r - ω * Complex.I) * (((x ^ (k + 1 - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (ω * x * Complex.I))) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x ^ k * Real.exp (-(r * x))) _ x :=
      (Real.hasDerivAt_rpow_const (p := k) (Or.inl (ne_of_gt hx))).mul ((hasDerivAt_id x).const_mul r).neg.exp
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (ω * x * Complex.I)) _ x :=
      ((((hasDerivAt_id x).ofReal_comp).const_mul (ω : ℂ)).mul_const Complex.I).cexp
    refine (h1.ofReal_comp.mul h2).congr_deriv ?_
    simp only [id, add_sub_cancel_right, Pi.neg_apply]
    push_cast
    ring
  have hi1 := gamma_integrand_mul hk hr ω
  have hi2 := gamma_integrand_mul (k := k + 1) (by positivity) hr ω
  have hc : ContinuousAt G 0 := by
    have : ContinuousAt (fun x : ℝ => x ^ k) 0 := Real.continuousAt_rpow_const _ _ (Or.inr hk.le)
    have h3 : ContinuousAt (fun x : ℝ => x ^ k * Real.exp (-(r * x))) 0 := this.mul (by fun_prop)
    exact (Complex.continuous_ofReal.continuousAt.comp h3).mul (by fun_prop)
  have ht : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k r hr).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hG]
    simp only
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd
    ((hi1.const_mul (k : ℂ)).sub (hi2.const_mul (r - ω * Complex.I))) ht
  rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul] at h
  have h0 : G 0 = 0 := by simp [hG, Real.zero_rpow hk.ne']
  rw [h0, sub_zero] at h
  exact (sub_eq_zero.1 h).symm

lemma hasDerivAt_gammaTransform (hk : 0 < k) (hr : 0 < r) (ω : ℝ) :
    HasDerivAt (gammaTransform k r) (Complex.I * gammaTransform (k + 1) r ω) ω := by
  have hi2 := gamma_integrand (k := k + 1) (by positivity) hr
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume.restrict (Ioi (0 : ℝ))) (s := univ) (x₀ := ω)
    (F := fun (ω : ℝ) (x : ℝ) => ((x ^ (k - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (ω * x * Complex.I))
    (F' := fun (ω : ℝ) (x : ℝ) => Complex.I * (((x ^ (k + 1 - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (ω * x * Complex.I)))
    (bound := fun x => x ^ (k + 1 - 1) * Real.exp (-(r * x))) univ_mem
    (.of_forall fun ω => (gamma_integrand_mul hk hr ω).aestronglyMeasurable) (gamma_integrand_mul hk hr ω)
    ((gamma_integrand_mul (k := k + 1) (by positivity) hr ω).const_mul _).aestronglyMeasurable ?_ hi2 ?_
  · have h2 := h.2
    rw [integral_const_mul] at h2
    exact h2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx y _
    have hx' : (0 : ℝ) < x := hx
    rw [norm_mul, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx y _
    have h2 : HasDerivAt (fun y : ℝ => Complex.exp (y * x * Complex.I)) _ y :=
      ((((hasDerivAt_id y).ofReal_comp).mul_const (x : ℂ)).mul_const Complex.I).cexp
    refine (h2.const_mul _).congr_deriv ?_
    have : x ^ (k + 1 - 1) = x ^ (k - 1) * x := by
      rw [add_sub_cancel_right, ← Real.rpow_add_one (ne_of_gt hx), sub_add_cancel]
    simp only [id, this]
    push_cast
    ring

lemma gammaTransform_eq (hk : 0 < k) (hr : 0 < r) (ω : ℝ) :
    gammaTransform k r ω * (r - ω * Complex.I) ^ (k : ℂ) = gammaTransform k r 0 * (r : ℂ) ^ (k : ℂ) := by
  have hd : ∀ w : ℝ, HasDerivAt (fun w : ℝ => gammaTransform k r w * (r - w * Complex.I) ^ (k : ℂ)) 0 w := by
    intro w
    have hs : (r - w * Complex.I) ∈ Complex.slitPlane := Or.inl (by simpa using hr)
    have h1 : HasDerivAt (fun w : ℝ => (r - w * Complex.I : ℂ)) (-Complex.I) w := by
      simpa using (((hasDerivAt_id w).ofReal_comp).mul_const Complex.I).const_sub (r : ℂ)
    have h1' : HasDerivAt (fun w : ℝ => (r - w * Complex.I : ℂ) ^ (k : ℂ)) _ w :=
      HasDerivAt.scomp (g₁ := fun z : ℂ => z ^ (k : ℂ)) w ((hasDerivAt_id (r - w * Complex.I : ℂ)).cpow_const hs) h1
    have h2 := (hasDerivAt_gammaTransform hk hr w).mul h1'
    refine h2.congr_deriv ?_
    have h3 := gammaTransform_succ hk hr w
    have hne : (r - w * Complex.I : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hs
    simp only [id, smul_eq_mul]
    rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
    generalize (r - w * Complex.I : ℂ) = z at h3 hne ⊢
    field_simp
    linear_combination Complex.I * z ^ (k : ℂ) * h3
  have h := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) ω 0
  simpa using h

/-- **For shape `k > 2` some frequency has a negative sine mean.** -/
theorem gamma_sine_neg (hk : 2 < k) (hr : 0 < r) : ∃ ω > 0, ∫ x, Real.sin (ω * x) ∂(gammaMeasure k r) < 0 := by
  have hp := Real.pi_pos
  have hk0 : 0 < k := by linarith
  obtain ⟨φ, h1, h2⟩ : ∃ φ, Real.pi / k < φ ∧ φ < min (Real.pi / 2) (2 * Real.pi / k) := by
    refine exists_between (lt_min ?_ ?_)
    · exact div_lt_div_of_pos_left hp two_pos hk
    · gcongr; linarith
  have hφ : 0 < φ := lt_trans (by positivity) h1
  have h3 := h2.trans_le (min_le_left _ _)
  have h4 := h2.trans_le (min_le_right _ _)
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  refine ⟨r * Real.tan φ, by rw [Real.tan_eq_sin_div_cos]; positivity, ?_⟩
  set A := ∫ x in Ioi (0 : ℝ), x ^ (k - 1) * Real.exp (-(r * x)) with hA
  have hA0 : 0 < A := by
    rw [hA, Real.integral_rpow_mul_exp_neg_mul_Ioi hk0 hr]
    have := Real.Gamma_pos_of_pos hk0
    positivity
  have hzero : gammaTransform k r 0 = A := by
    rw [hA, gammaTransform, ← integral_complex_ofReal]
    simp
  have hpol : (r - (r * Real.tan φ : ℝ) * Complex.I : ℂ) = ((r / Real.cos φ : ℝ) : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.tan_eq_sin_div_cos]
    have : (Real.cos φ : ℂ) ≠ 0 := by exact_mod_cast hcos.ne'
    push_cast at this ⊢
    field_simp
    ring
  have hpow : (r - (r * Real.tan φ : ℝ) * Complex.I : ℂ) ^ (k : ℂ) =
      (((r / Real.cos φ) ^ k : ℝ) : ℂ) * Complex.exp ((-(k * φ) : ℝ) * Complex.I) := by
    rw [hpol, Complex.ofReal_mul_cpow (by positivity), Complex.ofReal_cpow (by positivity),
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simp; linarith) (by simp; linarith)]
    congr 2
    push_cast
    ring
  have hq := gammaTransform_eq hk0 hr (r * Real.tan φ)
  rw [hzero, hpow] at hq
  have hT : gammaTransform k r (r * Real.tan φ) =
      ((A * r ^ k / (r / Real.cos φ) ^ k : ℝ) : ℂ) * Complex.exp ((k * φ : ℝ) * Complex.I) := by
    have e : Complex.exp ((-(k * φ) : ℝ) * Complex.I) * Complex.exp ((k * φ : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; push_cast; simp
    have hne : (((r / Real.cos φ) ^ k : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (by positivity) k).ne'
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hr.le, ← hq]
    generalize Complex.exp ((-(k * φ) : ℝ) * Complex.I) = E1 at e ⊢
    generalize Complex.exp ((k * φ : ℝ) * Complex.I) = E2 at e ⊢
    field_simp
    linear_combination -gammaTransform k r (r * Real.tan φ) * e
  have him : (gammaTransform k r (r * Real.tan φ)).im =
      ∫ x in Ioi 0, x ^ (k - 1) * Real.exp (-(r * x)) * Real.sin (r * Real.tan φ * x) := by
    have := integral_im (𝕜 := ℂ) (gamma_integrand_mul hk0 hr (r * Real.tan φ))
    rw [gammaTransform]
    refine this.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    simp only [RCLike.im_to_complex]
    rw [Complex.im_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [integral_gamma hk0 hr, ← him, hT, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hneg : Real.sin (k * φ) < 0 := by
    have a1 : Real.pi < k * φ := by rwa [div_lt_iff₀ hk0, mul_comm] at h1
    have a2 : k * φ < 2 * Real.pi := by rwa [lt_div_iff₀ hk0, mul_comm] at h4
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := k * φ - 2 * Real.pi) (by linarith) (by linarith)
    rwa [Real.sin_sub_two_pi] at this
  have := Real.Gamma_pos_of_pos hk0
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hneg)

end Transform

end SIRS.ProtectionSpread
