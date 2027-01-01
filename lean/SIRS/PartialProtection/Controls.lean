module

public import SIRS.PartialProtection.Main

@[expose] public section

/-!
# Controls

`waningAlone`, `constantCourse` and `exampleTheorem` prove the statements of the same name in `Statement.lean`. In addition
`negative_solution` shows why `EndemicLevel` and `Settling` ask for `0 < F` and not only for `F ≠ 0`. All but
`constantCourse` were written by the session that read the statement (report in
`pruefungen/schutzverlauf-zwei-schritte-lean-aussage/`).
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtection

/-- The statement `WaningAlone` is true. -/
theorem waningAlone : WaningAlone := by
  intro P hP
  have e (b a : ℝ) : HasDerivAt (fun a => Real.exp (b * a)) (Real.exp (b * a) * b) a := by
    simpa using ((hasDerivAt_id a).const_mul b).exp
  have key : ∀ a : ℝ, ∫ s in (0 : ℝ)..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s)) =
      Real.exp (-P.d * a) * ∫ s in (0 : ℝ)..a, P.c * Real.exp (-P.c * s) * Real.exp (P.d * s) := by
    intro a
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s
    rw [show -P.d * (a - s) = -P.d * a + P.d * s by ring, Real.exp_add]; ring
  have hcont : Continuous fun s : ℝ => P.c * Real.exp (-P.c * s) * Real.exp (P.d * s) := by fun_prop
  have hp (a : ℝ) : HasDerivAt (fun a => ∫ s in (0 : ℝ)..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s)))
      (P.c * Real.exp (-P.c * a) - P.d * ∫ s in (0 : ℝ)..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s))) a := by
    simp_rw [key]
    have hI := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 a)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    refine ((e (-P.d) a).mul hI).congr_deriv ?_
    have : Real.exp (-P.d * a) * Real.exp (P.d * a) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (P.c * Real.exp (-P.c * a)) * this
  have hpc : Continuous fun a => ∫ s in (0 : ℝ)..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s)) :=
    continuous_iff_continuousAt.2 fun a => (hp a).continuousAt
  have hz (a : ℝ) : HasDerivAt (fun a => Real.exp (-P.c * a)) (-(P.c * Real.exp (-P.c * a))) a :=
    (e (-P.c) a).congr_deriv (by ring)
  refine ⟨hpc.continuousOn, by fun_prop, measurable_const, fun T => ⟨0, by simp⟩, fun t _ => ?_, fun t _ => ?_, by simp⟩
  · simp only [mul_zero, zero_mul, sub_zero, zero_add]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hp a)
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    simp
  · simp only [mul_zero, zero_sub]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hz a)
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    simp

/-- If people were infected at the rate of the equilibrium before time `0`, the course is constant. -/
theorem constantCourse : ConstantCourse := by
  intro P hP hR pE zE FE hE hFE A
  obtain ⟨C, H⟩ := hP.exists_decay
  have L := hE.level hP hR hFE
  have hc := hP.c_pos
  have hC := H.C_nonneg
  have hR0 : 0 < P.R0 := one_pos.trans hR
  set r := P.susceptibility pE zE * FE with hr
  have hr0 : 0 < r := by rw [hr, hE.z_eq]; exact mul_pos hc L.zE_pos
  have htail : ∀ t, 0 ≤ t → A.F₀ t = r * ∫ a in Ioi t, P.toAge.past a := fun t ht => by
    change r * _ = _
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun a ha => (by rw [P.toAge.past_of_nonneg (ht.trans (le_of_lt ha)), P.toAge_kernel])
  have hle : ∀ t, 0 ≤ t → A.F₀ t ≤ r * (C / P.c) * Real.exp (-(P.c * t)) := fun t ht => by
    have h1 := mul_le_mul_of_nonneg_left (H.tail ht).2.2 hr0.le
    rw [htail t ht]
    linarith
  have hnn : ∀ t, 0 ≤ t → 0 ≤ A.F₀ t := fun t ht => by
    rw [htail t ht]; exact mul_nonneg hr0.le (H.tail ht).2.1
  have hmeas : Measurable A.F₀ := by
    have hk : Measurable P.lam := hP.lam_measurable
    have h1 : Measurable fun x : ℝ × ℝ => {x : ℝ × ℝ | x.1 < x.2}.indicator (fun x => P.lam x.2) x :=
      (hk.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul r
    have e : A.F₀ = fun t => r * ∫ a, {x : ℝ × ℝ | x.1 < x.2}.indicator (fun x => P.lam x.2) (t, a) := by
      funext t
      change r * ∫ a in Ioi t, P.lam a = _
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [e]
    exact h2
  refine ⟨⟨L.pE_pos.le, L.zE_pos.le, ?_, hmeas, hnn, ⟨r * (C / P.c), fun t ht => ?_⟩, ?_, ?_⟩, fun h0 => ?_, ?_⟩
  · change pE + zE ≤ 1
    linarith [L.xE_pos]
  · refine (hle t ht).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
    have := mul_nonneg hc.le ht
    linarith
  · have h1 := (integrableOn_exp_mul_Ioi (a := -P.c) (neg_lt_zero.2 hc) 0).const_mul (r * (C / P.c))
    simp only [neg_mul] at h1
    refine Integrable.mono' h1 hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hnn t (le_of_lt ht))]
    exact hle t (le_of_lt ht)
  · have h1 : Tendsto (fun t => r * (C / P.c) * Real.exp (-(P.c * t))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun a => P.c * a) atTop atTop := tendsto_id.const_mul_atTop hc
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (r * (C / P.c))
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with t ht using hnn t ht
    · filter_upwards [eventually_ge_atTop 0] with t ht using hle t ht
  · -- shortly after time `0` almost nobody infected before has lost the infectivity
    set ε := P.R0 / (C + 1) with hε
    have hε0 : 0 < ε := by positivity
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo 0 ε), A.F₀ t = 0 :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h0
    have hne : (ae (volume.restrict (Ioo 0 ε))).NeBot := ae_neBot.2 (by simp [hε0])
    obtain ⟨t, ht0, ht⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    rw [htail t ht.1.le] at ht0
    have h2 := (mul_eq_zero.1 ht0).resolve_left hr0.ne'
    have h3 := (H.tail ht.1.le).1
    rw [P.toAge_R0] at h3
    have h4 : ∫ v in 0..t, P.toAge.past v ≤ ∫ _ in 0..t, C :=
      intervalIntegral.integral_mono_on ht.1.le H.integrable.intervalIntegrable intervalIntegrable_const
        fun v _ => H.le v
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h4
    have h5 : t * (C + 1) < P.R0 := (lt_div_iff₀ (by positivity)).1 ht.2
    linarith [ht.1]
  · refine ⟨continuousOn_const, continuousOn_const, measurable_const, fun T => ⟨|FE|, fun _ _ => le_rfl⟩,
      fun t _ => ?_, fun t _ => ?_, fun t ht => ?_⟩
    · have e : P.c * zE - P.d * pE - P.σ * FE * pE = 0 := by linarith [hE.p_eq]
      simp only [e, intervalIntegral.integral_zero, add_zero]
      rfl
    · simp only [hE.z_eq, sub_self, intervalIntegral.integral_zero, add_zero]
      rfl
    · have h1 := H.past_integral (fun _ => r) ht
      simp only [P.toAge_kernel] at h1
      rw [htail t ht, ← (H.tail ht).1, P.toAge_R0, h1, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun s => P.toAge.past s) t, sub_self, sub_zero]
      linarith [hE.F_eq]

/-- The statement `ExampleTheorem` is true, and with a jump at `τ`. -/
theorem exampleTheorem_jump : ∀ c > 0, ∀ d > 0, ∀ σ > 0, σ < 1 → ∀ r > 1, ∀ τ ≥ 0, ∃ P : Params, P.Valid ∧ P.c = c ∧ P.d = d ∧
    P.σ = σ ∧ P.R0 = r ∧ (∀ a ∈ Ico 0 τ, P.lam a = 0) ∧ (∃ ε > 0, ∃ η > 0, ∀ a ∈ Ico τ (τ + η), ε ≤ P.lam a) ∧
    ∃ A : Start, A.Valid ∧ A.Infected ∧ 0 < A.p₀ ∧ 0 < A.z₀ ∧ A.p₀ + A.z₀ < 1 := by
  intro c hc d hd σ hσ hσ1 r hr τ hτ
  set K := r * c * Real.exp (c * τ)
  have hK : 0 < K := by have : 0 < r := by linarith
                        positivity
  refine ⟨⟨c, d, σ, (Ici τ).indicator fun a => K * Real.exp (-c * a)⟩, ⟨hc, hd, hσ, hσ1, ?_, ?_, K, ?_⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact Measurable.indicator (by fun_prop) measurableSet_Ici
  · intro a _
    show 0 ≤ (Ici τ).indicator (fun a => K * Real.exp (-c * a)) a
    exact indicator_nonneg (fun x _ => by positivity) a
  · intro a _
    show (Ici τ).indicator (fun a => K * Real.exp (-c * a)) a ≤ K * Real.exp (-c * a)
    exact indicator_le_self' (fun x _ => by positivity) a
  · show ∫ a in Ioi 0, (Ici τ).indicator (fun a => K * Real.exp (-c * a)) a = r
    have h1 : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), (Ici τ).indicator (fun a => K * Real.exp (-c * a)) a =
        (Ioi τ).indicator (fun a => K * Real.exp (-c * a)) a := by
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume τ)] with a ha
      by_cases h : τ < a
      · rw [indicator_of_mem (show a ∈ Ici τ from h.le), indicator_of_mem (show a ∈ Ioi τ from h)]
      · rw [indicator_of_notMem (show a ∉ Ici τ from fun h' => h (lt_of_le_of_ne h' ha.symm)), indicator_of_notMem (show a ∉ Ioi τ from h)]
    rw [integral_congr_ae h1, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hτ, integral_const_mul,
      integral_exp_mul_Ioi (by linarith) τ]
    have : Real.exp (c * τ) * Real.exp (-c * τ) = 1 := by rw [← Real.exp_add]; simp
    have e : K * (-Real.exp (-c * τ) / -c) = r * (c / c) * (Real.exp (c * τ) * Real.exp (-c * τ)) := by simp only [K]; ring
    rw [e, this, div_self hc.ne']; ring
  · intro a ha
    show (Ici τ).indicator (fun a => K * Real.exp (-c * a)) a = 0
    exact indicator_of_notMem (show a ∉ Ici τ from not_le.2 ha.2) _
  · refine ⟨K * Real.exp (-c * (τ + 1)), by positivity, 1, one_pos, fun a ha => ?_⟩
    show _ ≤ (Ici τ).indicator (fun a => K * Real.exp (-c * a)) a
    rw [indicator_of_mem (show a ∈ Ici τ from ha.1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [ha.2])) hK.le
  · refine ⟨⟨1 / 4, 1 / 4, fun t => Real.exp (-1 * t)⟩, ⟨by norm_num, by norm_num, by norm_num, by fun_prop,
      fun t _ => (Real.exp_pos _).le, ⟨1, fun t ht => Real.exp_le_one_iff.2 (by linarith)⟩,
      integrableOn_exp_mul_Ioi (by norm_num) 0, ?_⟩, ?_, by norm_num, by norm_num, by norm_num⟩
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero
    · intro h
      have h2 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), False := h.mono fun t ht => (Real.exp_pos _).ne' ht
      rw [ae_iff] at h2; simp at h2

theorem exampleTheorem : ExampleTheorem := by
  intro c hc d hd σ hσ hσ1 r hr τ hτ
  obtain ⟨P, h1, h2, h3, h4, h5, h6, -, h7⟩ := exampleTheorem_jump c hc d hd σ hσ hσ1 r hr τ hτ
  exact ⟨P, h1, h2, h3, h4, h5, h6, h7⟩

/-- `0 < F` cannot be replaced by `F ≠ 0`, for no admissible data: there is always a solution with `F < 0`. -/
theorem negative_solution (P : Params) (hP : P.Valid) (hR : 1 < P.R0) : ∃ p z F, IsEquilibrium P p z F ∧ F < 0 := by
  obtain ⟨F, F₂, hF, -, hr⟩ := roots P hP hR
  have hq := (hr F).2 (Or.inl rfl)
  refine ⟨_, _, F, (equilibrium_iff P hP hR _ _ F hF.ne).2 ⟨?_, hq, rfl, rfl⟩, hF⟩
  intro h0
  unfold quad at hq
  have h1 : P.c * (1 - P.σ) * F = 0 := by
    linear_combination hq - (F - P.c * (P.R0 - 1)) * h0
  have : P.c * (1 - P.σ) ≠ 0 := (mul_pos hP.c_pos (by linarith [hP.σ_lt_one])).ne'
  exact hF.ne ((mul_eq_zero.1 h1).resolve_left this)

end SIRS.PartialProtection
