module

public import SIRS.GammaProtection.MiddleShape
public import SIRS.ProtectionSpread.Statement
public import SIRS.ProtectionSpread.Gamma

@[expose] public section

/-!
# The gamma distribution

`gamma_law`: the gamma distribution is a `Law` in the sense of `Law.lean`, for every shape. `gamma_quotients`: for shapes up to `1`,
the protection ends the later, the longer it has lasted. `gamma_memory`: for shapes between `1` and `2` the difference between the
probability of being still protected and the density is a falling memory, with an explicit formula.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SIRS.GammaProtection

open SIRS.AgeStructure SIRS.InfectionAge SIRS.ProtectionSpread

/-- The density. -/
noncomputable abbrev dens (k r : ℝ) : ℝ → ℝ := gammaPDFReal k r

/-- The probability of being still protected, set to `0` before the infection. -/
noncomputable def still (k r : ℝ) : ℝ → ℝ := (Ici 0).indicator (stillProtected (gammaMeasure k r))

variable {k r : ℝ}

theorem dens_eq {u : ℝ} (hu : 0 ≤ u) : dens k r u = r ^ k / Real.Gamma k * (u ^ (k - 1) * Real.exp (-(r * u))) := by
  rw [dens, gammaPDFReal, ite_eq_left hu, mul_assoc]

theorem dens_neg {u : ℝ} (hu : u < 0) : dens k r u = 0 := by rw [dens, gammaPDFReal, ite_eq_right (not_le.2 hu)]

theorem factor_pos (hk : 0 < k) (hr : 0 < r) : 0 < r ^ k / Real.Gamma k :=
  div_pos (Real.rpow_pos_of_pos hr k) (Real.Gamma_pos_of_pos hk)

theorem integrable_of_pos {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) (h0 : ∀ u < 0, f u = 0) : Integrable f := by
  have h2 : IntegrableOn f (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact integrableOn_zero.congr_fun (fun u hu => (h0 u hu).symm) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h

theorem dens_integrable (hk : 0 < k) (hr : 0 < r) : Integrable (dens k r) :=
  integrable_of_pos (IntegrableOn.congr_fun (Integrable.const_mul (gamma_integrand hk hr) (r ^ k / Real.Gamma k))
    (fun _ hu => (dens_eq (le_of_lt hu)).symm) measurableSet_Ioi) fun _ => dens_neg

theorem dens_deriv {u : ℝ} (hu : 0 < u) : HasDerivAt (dens k r) (dens k r u * ((k - 1) / u - r)) u := by
  have h1 : HasDerivAt (fun x : ℝ => r ^ k / Real.Gamma k * (x ^ (k - 1) * Real.exp (-(r * x)))) _ u :=
    ((Real.hasDerivAt_rpow_const (p := k - 1) (Or.inl hu.ne')).mul ((hasDerivAt_id u).const_mul r).neg.exp).const_mul _
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hu] with x hx using dens_eq (le_of_lt hx)
  · rw [dens_eq hu.le, Real.rpow_sub_one hu.ne' (k - 1)]
    simp only [id, Pi.neg_apply]
    field_simp
    ring

theorem dens_tendsto (hr : 0 < r) (p : ℝ) : Tendsto (fun u => dens k r u * u ^ p) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k - 1 + p) r hr).const_mul (r ^ k / Real.Gamma k)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [dens_eq hu.le, Real.rpow_add hu]
  ring_nf

theorem still_eq (hk : 0 < k) (hr : 0 < r) {u : ℝ} (_ : 0 ≤ u) :
    stillProtected (gammaMeasure k r) u = 1 - ∫ v in 0..u, dens k r v := by
  have := isProbabilityMeasure_gammaMeasure hk hr
  have h1 := cdf_gammaMeasure_eq_integral hk hr u
  rw [cdf_eq_real] at h1
  have h2 : (gammaMeasure k r).real (Ioi u) = 1 - (gammaMeasure k r).real (Iic u) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have h3 : ∫ v in Iic u, dens k r v = ∫ v in 0..u, dens k r v := by
    have h4 := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := dens k r) (a := 0) (b := u)
      (dens_integrable hk hr).integrableOn (dens_integrable hk hr).integrableOn
    have h5 : ∫ v in Iic (0 : ℝ), dens k r v = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun v hv => dens_neg hv
    rw [h5, sub_zero] at h4
    exact h4
  rw [stillProtected, h2, h1, h3]

/-- **The gamma distribution** of every shape is a `Law`, with mean `k / r`. -/
theorem gamma_law (hk : 0 < k) (hr : 0 < r) : ∃ C, Law (dens k r) (still k r) (k / r) C (r / 2) := by
  have := isProbabilityMeasure_gammaMeasure hk hr
  have hfi := dens_integrable hk hr
  have hf0 : ∀ u, 0 ≤ dens k r u := gammaPDFReal_nonneg hk hr
  set E : ℝ → ℝ := fun v => r ^ k / Real.Gamma k * (v ^ (k - 1) * Real.exp (-(r / 2 * v))) with hE
  have hEi : IntegrableOn E (Ioi 0) := (gamma_integrand hk (half_pos hr)).const_mul _
  have hE0 : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ E v := fun v hv => by
    have := (factor_pos hk hr).le
    have hv' : (0 : ℝ) < v := hv
    simp only [hE]; positivity
  have hse : ∀ u, 0 ≤ u → still k r u = 1 - ∫ v in 0..u, dens k r v := fun u hu => by
    rw [still, indicator_of_mem (show u ∈ Ici 0 from hu), still_eq hk hr hu]
  have hone : ∫ v in Ioi 0, dens k r v = 1 := by
    have h1 : ∫ v in Ioi 0, dens k r v = ∫ v in Ioi 0, r ^ k / Real.Gamma k * (v ^ (k - 1) * Real.exp (-(r * v))) :=
      setIntegral_congr_fun measurableSet_Ioi fun v hv => dens_eq (le_of_lt hv)
    rw [h1, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr, one_div, Real.inv_rpow hr.le]
    have h2 := (Real.rpow_pos_of_pos hr k).ne'
    have h3 := (Real.Gamma_pos_of_pos hk).ne'
    field_simp
  refine ⟨∫ v in Ioi 0, E v, hf0, fun _ => dens_neg, hfi, fun u hu => (dens_deriv hu).continuousAt.continuousWithinAt,
    fun u hu => gammaPDFReal_pos hk hr hu, fun u hu => indicator_of_notMem (show u ∉ Ici 0 from not_le.2 hu) _, hse,
    fun u => indicator_nonneg (fun _ _ => measureReal_nonneg) u, fun u hu => ?_, half_pos hr, ?_⟩
  · have h1 : still k r u = ∫ v in Ioi u, dens k r v := by
      rw [hse u hu, ← hone, ← intervalIntegral.integral_interval_add_Ioi (b := u) hfi.integrableOn hfi.integrableOn]
      ring
    rw [h1, ← integral_mul_const]
    refine (setIntegral_mono_on hfi.integrableOn (IntegrableOn.mono_set (Integrable.mul_const hEi _) (Ioi_subset_Ioi hu)) measurableSet_Ioi
      fun v hv => ?_).trans (setIntegral_mono_set (hEi.mul_const _) ?_ (ae_of_all _ (Ioi_subset_Ioi hu)))
    · have hv' : u < v := hv
      have hv0 : 0 < v := hu.trans_lt hv'
      rw [dens_eq hv0.le]
      simp only [hE]
      have h2 : Real.exp (-(r * v)) ≤ Real.exp (-(r / 2 * v)) * Real.exp (-(r / 2 * u)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (factor_pos hk hr).le (Real.rpow_nonneg hv0.le (k - 1)))
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using mul_nonneg (hE0 v hv) (Real.exp_pos _).le
  · have h1 : Integrable (fun x : ℝ => x) (gammaMeasure k r) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [gamma_mean hk hr]; positivity
    have h2 := h1.integral_eq_integral_meas_lt (gamma_nonneg k r)
    rw [gamma_mean hk hr] at h2
    rw [still, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, h2]
    rfl

/-! ## Shapes up to `1` -/

/-- For shapes up to `1` the protection ends the later, the longer it has lasted. -/
theorem gamma_quotients (hk : 0 < k) (hk1 : k ≤ 1) (hr : 0 < r) {s t h : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hh : 0 ≤ h) :
    still k r (s + h) * still k r t ≤ still k r (t + h) * still k r s := by
  obtain ⟨C, L⟩ := gamma_law hk hr
  have hfi := L.f_int
  have hfh : Integrable fun v => dens k r (v + h) := hfi.comp_add_right h
  have hpt : ∀ v w, 0 < v → v ≤ w → dens k r (v + h) * dens k r w ≤ dens k r (w + h) * dens k r v := by
    intro v w hv hvw
    have hw := hv.trans_le hvw
    rw [dens_eq (by linarith), dens_eq hw.le, dens_eq (by linarith), dens_eq hv.le]
    have h1 : ((v + h) * w) ^ (k - 1) ≤ ((w + h) * v) ^ (k - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    rw [Real.mul_rpow (by linarith) hw.le, Real.mul_rpow (by linarith) hv.le] at h1
    have e1 : Real.exp (-(r * (v + h))) * Real.exp (-(r * w)) = Real.exp (-(r * (w + h))) * Real.exp (-(r * v)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
      (mul_pos (Real.exp_pos (-(r * (v + h)))) (Real.exp_pos (-(r * w)))).le) (sq_nonneg (r ^ k / Real.Gamma k))
    calc _ = (r ^ k / Real.Gamma k) ^ 2 * ((v + h) ^ (k - 1) * w ^ (k - 1) *
          (Real.exp (-(r * (v + h))) * Real.exp (-(r * w)))) := by ring
      _ ≤ _ := h2
      _ = _ := by rw [e1]; ring
  have htail : ∀ u, 0 ≤ u → still k r u = ∫ v in Ioi u, dens k r v := fun u hu => by
    rw [L.P_eq u hu, ← L.f_Ioi, ← intervalIntegral.integral_interval_add_Ioi (b := u) hfi.integrableOn hfi.integrableOn]
    ring
  have hshift : still k r (t + h) = ∫ w in Ioi t, dens k r (w + h) := by
    rw [htail _ (by linarith), ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun v => (Ioi (t + h)).indicator (dens k r) v) h]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [indicator, mem_Ioi, add_lt_add_iff_right]
  have h1 : ∀ v ∈ Ioc s t, dens k r (v + h) * still k r t ≤ still k r (t + h) * dens k r v := fun v hv => by
    rw [htail t (hs.trans hst), hshift, ← integral_const_mul, ← integral_mul_const]
    exact setIntegral_mono_on (hfi.integrableOn.const_mul _) (hfh.integrableOn.mul_const _) measurableSet_Ioi
      fun w hw => hpt v w (hs.trans_lt hv.1) (hv.2.trans (le_of_lt hw))
  have h2 : ∫ v in s..t, dens k r (v + h) * still k r t ≤ ∫ v in s..t, still k r (t + h) * dens k r v := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
    exact setIntegral_mono_on (hfh.integrableOn.mul_const _) (hfi.integrableOn.const_mul _) measurableSet_Ioc h1
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun v => dens k r v), ← L.P_sub hs hst,
    ← L.P_sub (by linarith) (by linarith)] at h2
  linarith

/-! ## Shapes between `1` and `2` -/

/-- What is left of the mean after time `u`. -/
noncomputable def rest (k r : ℝ) : ℝ → ℝ := (Ici 0).indicator fun u => ∫ v in Ioi u, still k r v

/-- The memory of the protection for the shape `k` between `1` and `2`. -/
noncomputable def memory (k r : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator fun u => dens (2 - k) r u / r ^ 2 - 2 / r * still (2 - k) r u + rest (2 - k) r u

theorem rest_decays (hk : 0 < k) (hr : 0 < r) : ∃ C, Decays (rest k r) C (r / 2) ∧
    ∀ u, 0 ≤ u → rest k r u = k / r - ∫ v in 0..u, still k r v := by
  obtain ⟨C, L⟩ := gamma_law hk hr
  have he : ∀ u, 0 ≤ u → rest k r u = k / r - ∫ v in 0..u, still k r v := fun u hu => by
    rw [rest, indicator_of_mem (show u ∈ Ici 0 from hu), ← (L.decays.tail hu).1, L.P_integral]
  have hc : Continuous fun u => ∫ v in 0..u, still k r v :=
    intervalIntegral.continuous_primitive (fun _ _ => L.P_int.intervalIntegrable) 0
  refine ⟨C / (r / 2), ⟨?_, fun u => indicator_nonneg (fun u hu => (L.decays.tail hu).2.1) u,
    fun u hu => indicator_of_notMem (show u ∉ Ici 0 from not_le.2 hu) _, fun u hu => ?_, half_pos hr⟩, he⟩
  · have e : rest k r = (Ici 0).indicator fun u => k / r - ∫ v in 0..u, still k r v := by
      funext u
      by_cases hu : u ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hu, he u hu]
      · rw [indicator_of_notMem hu, rest, indicator_of_notMem hu]
    rw [e]
    exact (continuous_const.sub hc).measurable.indicator measurableSet_Ici
  · rw [rest, indicator_of_mem (show u ∈ Ici 0 from hu)]
    exact (L.decays.tail hu).2.2

theorem still_deriv (hk : 0 < k) (hr : 0 < r) {u : ℝ} (hu : 0 < u) : HasDerivAt (still k r) (-dens k r u) u := by
  obtain ⟨C, L⟩ := gamma_law hk hr
  have h1 := (intervalIntegral.integral_hasDerivAt_right (L.f_int.intervalIntegrable (a := 0) (b := u))
    ((measurable_gammaPDFReal k r).stronglyMeasurable.stronglyMeasurableAtFilter) (dens_deriv hu).continuousAt).const_sub 1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with x hx using L.P_eq x (le_of_lt hx)

theorem rest_deriv (hk : 0 < k) (hr : 0 < r) {u : ℝ} (hu : 0 < u) : HasDerivAt (rest k r) (-still k r u) u := by
  obtain ⟨C, L⟩ := gamma_law hk hr
  obtain ⟨C', H, he⟩ := rest_decays hk hr
  have h1 := (intervalIntegral.integral_hasDerivAt_right (L.P_int.intervalIntegrable (a := 0) (b := u))
    (L.decays.meas.stronglyMeasurable.stronglyMeasurableAtFilter) (still_deriv hk hr hu).continuousAt).const_sub (k / r)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with x hx using he x (le_of_lt hx)

/-- The memory is nonnegative, falling and integrable. -/
theorem memory_falling (hk1 : 1 < k) (hk2 : k < 2) (hr : 0 < r) : Falling (memory k r) := by
  have hk : 0 < 2 - k := by linarith
  obtain ⟨C, L⟩ := gamma_law hk hr
  obtain ⟨C', H, -⟩ := rest_decays hk hr
  set g := dens (2 - k) r with hg
  set q := still (2 - k) r with hq
  set N₀ : ℝ → ℝ := fun u => g u / r ^ 2 - 2 / r * q u + rest (2 - k) r u with hN₀
  have hrt : Tendsto (rest (2 - k) r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u => C' * Real.exp (-(r / 2 * u))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hr))).const_mul C'
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall H.nonneg) ?_
    filter_upwards [eventually_ge_atTop 0] with u hu using H.le_exp u hu
  have hgt : Tendsto g atTop (𝓝 0) := (dens_tendsto (k := 2 - k) hr 0).congr fun u => by simp [hg]
  have hgt' : Tendsto (fun u => g u / u) atTop (𝓝 0) := (dens_tendsto (k := 2 - k) hr (-1)).congr fun u => by
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  -- the negative of the derivative
  set φ : ℝ → ℝ := fun u => q u - g u / r + (k - 1) / r ^ 2 * (g u / u) with hφ
  have hφt : Tendsto φ atTop (𝓝 0) := by
    have := (L.P_tendsto.sub (hgt.div_const r)).add (hgt'.const_mul ((k - 1) / r ^ 2))
    simpa using this
  have hφd : ∀ u, 0 < u → HasDerivAt φ (-(k * (k - 1) / r ^ 2 * (g u / u ^ 2))) u := fun u hu => by
    have h1 := dens_deriv (k := 2 - k) (r := r) hu
    refine (((still_deriv hk hr hu).sub (h1.div_const r)).add ((h1.div (hasDerivAt_id u) hu.ne').const_mul _)).congr_deriv ?_
    simp only [id, ← hg]
    field_simp
    ring
  have hφa : AntitoneOn φ (Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun u hu => (hφd u hu).continuousAt.continuousWithinAt)
    (fun u hu => by rw [interior_Ioi] at hu; exact (hφd u hu).differentiableAt.differentiableWithinAt) fun u hu => by
      rw [interior_Ioi] at hu
      have hu' : (0 : ℝ) < u := hu
      rw [(hφd u hu).deriv, neg_nonpos]
      have h1 := L.f_nonneg u
      have h2 : 0 ≤ k * (k - 1) := by nlinarith
      exact mul_nonneg (by positivity) (div_nonneg h1 (sq_nonneg u))
  have hφ0 : ∀ u, 0 < u → 0 ≤ φ u := fun u hu => le_of_tendsto hφt (by
    filter_upwards [eventually_ge_atTop u] with w hw using hφa hu (hu.trans_le hw) hw)
  have hNd : ∀ u, 0 < u → HasDerivAt N₀ (-φ u) u := fun u hu => by
    have h1 := dens_deriv (k := 2 - k) (r := r) hu
    refine (((h1.div_const (r ^ 2)).sub ((still_deriv hk hr hu).const_mul (2 / r))).add (rest_deriv hk hr hu)).congr_deriv ?_
    simp only [hφ, ← hg, ← hq]
    field_simp
    ring
  have hNa : AntitoneOn N₀ (Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun u hu => (hNd u hu).continuousAt.continuousWithinAt)
    (fun u hu => by rw [interior_Ioi] at hu; exact (hNd u hu).differentiableAt.differentiableWithinAt) fun u hu => by
      rw [interior_Ioi] at hu
      rw [(hNd u hu).deriv]; linarith [hφ0 u hu]
  have hNt : Tendsto N₀ atTop (𝓝 0) := by
    have := ((hgt.div_const (r ^ 2)).sub (L.P_tendsto.const_mul (2 / r))).add hrt
    simpa using this
  have hN0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ N₀ u := fun u hu => le_of_tendsto hNt (by
    filter_upwards [eventually_ge_atTop u] with w hw using hNa hu (lt_of_lt_of_le hu hw) hw)
  have hm : memory k r = (Ioi 0).indicator N₀ := rfl
  rw [hm]
  refine ⟨fun u => indicator_nonneg hN0 u, fun u hu => indicator_of_notMem (show u ∉ Ioi 0 from not_lt.2 hu.le) _,
    (((L.f_int.div_const _).sub (L.P_int.const_mul _)).add H.integrable).indicator measurableSet_Ioi, fun u hu w hw huw => ?_⟩
  rw [indicator_of_mem hu, indicator_of_mem hw]
  exact hNa hu hw huw

theorem dens_cont (hk : 1 < k) : Continuous (dens k r) := by
  have h1 : Continuous fun u : ℝ => r ^ k / Real.Gamma k * ((max u 0) ^ (k - 1) * Real.exp (-(r * u))) :=
    continuous_const.mul (((Real.continuous_rpow_const (by linarith)).comp (by fun_prop)).mul (by fun_prop))
  refine h1.congr fun u => ?_
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_left hu, dens_eq hu]
  · rw [max_eq_right hu.le, dens_neg hu, Real.zero_rpow (by linarith)]; simp

/-- The sum of two independent times with shapes `2 - k` and `k` has shape `2`. -/
theorem conv_dens (hk1 : 0 < k) (hk2 : k < 2) (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) :
    conv (dens (2 - k) r) (dens k r) u = r ^ 2 * (u * Real.exp (-(r * u))) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [conv, zero_mul, mul_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs
    rcases lt_or_gt_of_ne (show s ≠ 0 from hs) with h | h
    · simp [dens_neg (k := k) (r := r) h]
    · simp [dens_neg (k := 2 - k) (r := r) (show -s < 0 by linarith)]
  have hk : 0 < 2 - k := by linarith
  have hG1 := (Real.Gamma_pos_of_pos hk).ne'
  have hG2 := (Real.Gamma_pos_of_pos hk1).ne'
  have h1 : conv (dens (2 - k) r) (dens k r) u =
      ∫ s in 0..u, r ^ 2 / (Real.Gamma (2 - k) * Real.Gamma k) * Real.exp (-(r * u)) * (s ^ (k - 1) * (u - s) ^ (2 - k - 1)) := by
    rw [intervalIntegral.integral_of_le hu.le, ← integral_indicator measurableSet_Ioc, conv]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs
    by_cases h : s ∈ Ioc 0 u
    · rw [indicator_of_mem h, dens_eq (sub_nonneg.2 h.2), dens_eq h.1.le]
      have e1 : Real.exp (-(r * u)) = Real.exp (-(r * (u - s))) * Real.exp (-(r * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : r ^ (2 : ℕ) = r ^ (2 - k) * r ^ k := by
        rw [← Real.rpow_add hr, ← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [e1, e2]
      field_simp
    · rw [indicator_of_notMem h]
      rcases lt_or_gt_of_ne (show s ≠ 0 from hs) with h' | h'
      · rw [dens_neg h', mul_zero]
      · have h3 : u < s := by
          by_contra! h4
          exact h ⟨h', h4⟩
        rw [dens_neg (by linarith), zero_mul]
  have h2 : ∫ s in 0..u, s ^ (k - 1) * (u - s) ^ (2 - k - 1) = u * (Real.Gamma k * Real.Gamma (2 - k)) := by
    have h3 := Complex.betaIntegral_scaled (k : ℂ) ((2 - k : ℝ) : ℂ) hu
    have e1 : ∫ x in 0..u, (x : ℂ) ^ ((k : ℂ) - 1) * ((u : ℂ) - x) ^ (((2 - k : ℝ) : ℂ) - 1) =
        ((∫ s in 0..u, s ^ (k - 1) * (u - s) ^ (2 - k - 1) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hu.le] at hs
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hs.1, Complex.ofReal_cpow (sub_nonneg.2 hs.2)]
      push_cast
      rfl
    have e2 : (k : ℂ) + ((2 - k : ℝ) : ℂ) - 1 = 1 := by push_cast; ring
    rw [e1, e2, Complex.cpow_one] at h3
    have h4 := congrArg Complex.re h3
    rw [Complex.ofReal_re, Complex.re_ofReal_mul, ← beta_eq_betaIntegralReal k (2 - k) hk1 hk, beta,
      show k + (2 - k) = 2 by ring, Real.Gamma_two, div_one] at h4
    exact h4
  rw [h1, intervalIntegral.integral_const_mul, h2]
  field_simp

/-- **The memory.** For shapes between `1` and `2`. -/
theorem gamma_memory (hk1 : 1 < k) (hk2 : k < 2) (hr : 0 < r) :
    ∃ f', Memory (dens k r) f' (still k r) (k / r) (memory k r) := by
  have hk0 : 0 < k := by linarith
  have hk : 0 < 2 - k := by linarith
  obtain ⟨C, L⟩ := gamma_law hk0 hr
  obtain ⟨C₁, L₁⟩ := gamma_law hk hr
  obtain ⟨C₂, H, hrest⟩ := rest_decays hk hr
  have hfc := dens_cont (r := r) hk1
  set f := dens k r with hf
  have hf0 : ∀ s ≤ 0, f s = 0 := fun s hs => by
    rcases hs.lt_or_eq with h | rfl
    · exact dens_neg h
    · rw [hf, dens_eq le_rfl, Real.zero_rpow (by linarith)]; simp
  have hft : Tendsto f atTop (𝓝 0) := (dens_tendsto (k := k) hr 0).congr fun u => by simp [hf]
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, |f s| ≤ M := by
    obtain ⟨b, hb⟩ := (hft.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfc.continuousOn (s := Icc 0 b))
    refine ⟨max K 1, fun s => ?_⟩
    rcases le_or_gt b s with h | h
    · rw [abs_of_nonneg (L.f_nonneg s)]; exact (hb s h).le.trans (le_max_right _ _)
    · rcases le_or_gt 0 s with h' | h'
      · exact (hK s ⟨h', h.le⟩).trans (le_max_left _ _)
      · rw [hf0 s h'.le, abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  set f' : ℝ → ℝ := (Ioi 0).indicator fun u => f u * ((k - 1) / u - r) with hf'
  have hf'i : Integrable f' := by
    rw [hf', integrable_indicator_iff measurableSet_Ioi]
    have h1 : IntegrableOn (fun u => r ^ k / Real.Gamma k * (k - 1) * (u ^ (k - 1 - 1) * Real.exp (-(r * u))) - r * f u) (Ioi 0) :=
      ((gamma_integrand (by linarith : 0 < k - 1) hr).const_mul _).sub (L.f_int.integrableOn.const_mul r)
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : (0 : ℝ) < u := hu
    simp only
    rw [hf, dens_eq hu'.le, Real.rpow_sub_one hu'.ne' (k - 1)]
    field_simp
  refine ⟨f', memory_falling hk1 hk2 hr, hf'i, fun u hu => indicator_of_notMem (show u ∉ Ioi 0 from not_lt.2 hu.le) _,
    fun u hu => ?_, fun u hu => ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hfc.continuousOn (fun x hx => ?_) hf'i.intervalIntegrable,
      hf0 0 le_rfl, sub_zero]
    rw [hf', indicator_of_mem (show x ∈ Ioi 0 from hx.1)]
    exact dens_deriv hx.1
  -- the three parts of the memory
  set G : ℝ → ℝ := conv (dens (2 - k) r) f with hG
  have hGe : ∀ s, 0 ≤ s → G s = r ^ 2 * (s * Real.exp (-(r * s))) := fun s hs => conv_dens hk0 hk2 hr hs
  have hGc : Continuous G := (conv_uc L₁.f_int hfc.measurable hM).continuous
  have hFc : Continuous fun s => ∫ v in 0..s, f v := L.prim_cont
  have hGi : ∀ s, 0 ≤ s → ∫ v in 0..s, G v = 1 - (1 + r * s) * Real.exp (-(r * s)) := fun s hs => by
    have h1 : ∀ v, HasDerivAt (fun v => -((1 + r * v) * Real.exp (-(r * v)))) (r ^ 2 * (v * Real.exp (-(r * v)))) v := fun v => by
      refine (((((hasDerivAt_id v).const_mul r).const_add 1).mul ((hasDerivAt_id v).const_mul r).neg.exp).neg).congr_deriv ?_
      simp only [id, Pi.neg_apply]; ring
    have h2 : ∫ v in 0..s, G v = ∫ v in 0..s, r ^ 2 * (v * Real.exp (-(r * v))) :=
      intervalIntegral.integral_congr fun v hv => by rw [uIcc_of_le hs] at hv; exact hGe v hv.1
    rw [h2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h1 v)
      ((by fun_prop : Continuous fun v => r ^ 2 * (v * Real.exp (-(r * v)))).intervalIntegrable _ _)]
    simp; ring
  have hP2 : ∀ s, 0 ≤ s → conv (still (2 - k) r) f s = (∫ v in 0..s, f v) - (1 - (1 + r * s) * Real.exp (-(r * s))) :=
    fun s hs => by
      rw [L₁.balance hfc.measurable hM hf0 hs, intervalIntegral.integral_sub (hfc.intervalIntegrable _ _)
        (hGc.intervalIntegrable _ _), hGi s hs]
  have hP3 : conv (rest (2 - k) r) f u = (2 - k) / r * (∫ v in 0..u, f v) -
      ∫ s in 0..u, ((∫ v in 0..s, f v) - (1 - (1 + r * s) * Real.exp (-(r * s)))) := by
    have h1 := (integral_past L₁.P_int L₁.P_neg hu (hfc.intervalIntegrable 0 u)).2
    have h2 : ∫ s in 0..u, ∫ q in 0..s, still (2 - k) r (s - q) * f q =
        ∫ s in 0..u, ((∫ v in 0..s, f v) - (1 - (1 + r * s) * Real.exp (-(r * s)))) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hu] at hs
        rw [← hP2 s hs.1, conv_from L₁.P_neg hf0 hs.1]
    have hq : Continuous fun s => (∫ v in 0..u - s, still (2 - k) r v) * f s :=
      ((intervalIntegral.continuous_primitive (fun _ _ => L₁.P_int.intervalIntegrable) 0).comp
        (continuous_const.sub continuous_id)).mul hfc
    have h4 := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := u)
      ((hfc.const_mul ((2 - k) / r)).intervalIntegrable 0 u) (hq.intervalIntegrable 0 u)
    rw [← h2, h1, conv_from H.neg hf0 hu, ← intervalIntegral.integral_const_mul]
    refine Eq.trans ?_ h4
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hu] at hs
    simp only [hrest (u - s) (by linarith [hs.2])]
    ring
  have hb : ∀ {q : ℝ → ℝ}, Integrable q → Integrable fun s => q (u - s) * f s := fun hq =>
    conv_integrable hq hfc.aestronglyMeasurable hM u
  have hsum : conv (memory k r) f u = G u / r ^ 2 - 2 / r * conv (still (2 - k) r) f u + conv (rest (2 - k) r) f u := by
    have h1 : conv (memory k r) f u = ∫ s, ((dens (2 - k) r (u - s) * f s) / r ^ 2 -
        2 / r * (still (2 - k) r (u - s) * f s) + rest (2 - k) r (u - s) * f s) := by
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton u)] with s hs
      rcases lt_or_gt_of_ne (show s ≠ u from hs) with h | h
      · rw [memory, indicator_of_mem (show u - s ∈ Ioi 0 from sub_pos.2 h)]; ring
      · rw [memory, indicator_of_notMem (show u - s ∉ Ioi 0 from fun h' => absurd (sub_pos.1 h') (not_lt.2 h.le)),
          dens_neg (by linarith), L₁.P_neg _ (by linarith), H.neg _ (by linarith)]; simp
    have h2 := integral_add (((hb L₁.f_int).div_const (r ^ 2)).sub ((hb L₁.P_int).const_mul (2 / r))) (hb H.integrable)
    have h3 := integral_sub ((hb L₁.f_int).div_const (r ^ 2)) ((hb L₁.P_int).const_mul (2 / r))
    simp only [Pi.sub_apply] at h2 h3
    rw [h1, h2, h3, integral_div, integral_const_mul]
    rfl
  have hPi : ∫ v in 0..u, (still k r v - k / r * f v) = u - (∫ s in 0..u, ∫ v in 0..s, f v) - k / r * ∫ v in 0..u, f v := by
    have h1 : ∫ v in 0..u, (still k r v - k / r * f v) = ∫ s in 0..u, ((1 - ∫ v in 0..s, f v) - k / r * f s) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hu] at hs
        simp only [L.P_eq s hs.1]
    have hc1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
    have h2 := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := u) ((hc1.sub hFc).intervalIntegrable 0 u)
      ((hfc.const_mul (k / r)).intervalIntegrable 0 u)
    have h3 := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := u) (hc1.intervalIntegrable 0 u)
      (hFc.intervalIntegrable 0 u)
    simp only [Pi.sub_apply] at h2 h3
    rw [h1, h2, h3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
  have hlast : ∫ s in 0..u, (1 - (1 + r * s) * Real.exp (-(r * s))) =
      u - 2 / r + 2 / r * Real.exp (-(r * u)) + u * Real.exp (-(r * u)) := by
    have h1 : ∀ v, HasDerivAt (fun v => v + (2 / r + v) * Real.exp (-(r * v))) (1 - (1 + r * v) * Real.exp (-(r * v))) v :=
      fun v => by
        refine ((hasDerivAt_id v).add (((hasDerivAt_id v).const_add (2 / r)).mul
          ((hasDerivAt_id v).const_mul r).neg.exp)).congr_deriv ?_
        simp only [id, Pi.neg_apply]
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h1 v)
      ((by fun_prop : Continuous fun v => 1 - (1 + r * v) * Real.exp (-(r * v))).intervalIntegrable _ _)]
    simp; ring
  rw [hsum, hGe u hu, hP2 u hu, hP3, hPi, intervalIntegral.integral_sub (hFc.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s => 1 - (1 + r * s) * Real.exp (-(r * s))).intervalIntegrable _ _), hlast]
  field_simp
  ring

end SIRS.GammaProtection
