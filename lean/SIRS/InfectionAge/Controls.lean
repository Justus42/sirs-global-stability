module

public import SIRS.InfectionAge.Main

@[expose] public section

/-!
# The control statements

`meanDuration`, `protectedFraction`, `constantCourse` and `exampleTheorem` prove the statements of the same name in
`Statement.lean`. They show that the definitions mean what their comments say, and that the assumptions can be satisfied.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

open SIRS.AgeStructure

namespace Params

variable (P : Params)

/-- The probability of being alive and in the first stage at time `a` after the infection. -/
noncomputable def inFirst (a : ℝ) : ℝ := Real.exp (-(P.c + P.m) * a)

/-- The probability of being alive and in the second stage at time `a` after the infection. -/
noncomputable def inSecond (a : ℝ) : ℝ := P.c * Real.exp (-(P.d + P.m) * a) * ∫ s in 0..a, Real.exp ((P.d - P.c) * s)

theorem alive_mul_stillProtected (a : ℝ) :
    Real.exp (-P.m * a) * P.stillProtected a = P.inFirst a + P.inSecond a := by
  unfold stillProtected inFirst inSecond
  rw [mul_add, ← Real.exp_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · congr 1; ring
  · refine intervalIntegral.integral_congr fun s _ => ?_
    rw [show Real.exp (-P.m * a) * (P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s))) =
      P.c * (Real.exp (-P.m * a) * (Real.exp (-P.c * s) * Real.exp (-P.d * (a - s)))) by ring, mul_assoc,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring

theorem inFirst_deriv (a : ℝ) : HasDerivAt P.inFirst (-(P.c + P.m) * P.inFirst a) a := by
  have h := ((hasDerivAt_id a).const_mul (-(P.c + P.m))).exp
  simp only [id, mul_one] at h
  rw [mul_comm] at h
  exact h

theorem inSecond_deriv (a : ℝ) :
    HasDerivAt P.inSecond (P.c * P.inFirst a - (P.d + P.m) * P.inSecond a) a := by
  have h1 := (((hasDerivAt_id a).const_mul (-(P.d + P.m))).exp).const_mul P.c
  have h2 : HasDerivAt (fun u => ∫ s in 0..u, Real.exp ((P.d - P.c) * s)) (Real.exp ((P.d - P.c) * a)) a :=
    ((by fun_prop : Continuous fun s => Real.exp ((P.d - P.c) * s))).deriv_integral _ 0 a |> fun e => by
      rw [← e]
      exact ((intervalIntegral.differentiable_integral_of_continuous (a := 0)
        (by fun_prop : Continuous fun s => Real.exp ((P.d - P.c) * s))) a).hasDerivAt
  have h3 := h1.mul h2
  simp only [id, mul_one] at h3
  refine h3.congr_deriv ?_
  have e : P.inFirst a = Real.exp (-(P.d + P.m) * a) * Real.exp ((P.d - P.c) * a) := by
    rw [inFirst, ← Real.exp_add]; congr 1; ring
  rw [e, inSecond]
  ring

/-- Both stages in terms of exponential functions, without a case distinction for `c = d`. -/
theorem sub_mul_inSecond (a : ℝ) :
    (P.d - P.c) * P.inSecond a = P.c * (P.inFirst a - Real.exp (-(P.d + P.m) * a)) := by
  have h1 : ∫ s in 0..a, (P.d - P.c) * Real.exp ((P.d - P.c) * s) = Real.exp ((P.d - P.c) * a) - 1 := by
    have h2 : ∀ s ∈ uIcc 0 a, HasDerivAt (fun s => Real.exp ((P.d - P.c) * s))
        ((P.d - P.c) * Real.exp ((P.d - P.c) * s)) s := fun s _ => by
      have h := ((hasDerivAt_id s).const_mul (P.d - P.c)).exp
      simp only [id, mul_one] at h
      rw [mul_comm] at h
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (by
      exact (by fun_prop : Continuous fun s => (P.d - P.c) * Real.exp ((P.d - P.c) * s)).intervalIntegrable _ _)]
    simp
  rw [intervalIntegral.integral_const_mul] at h1
  have e : P.inFirst a = Real.exp (-(P.d + P.m) * a) * Real.exp ((P.d - P.c) * a) := by
    rw [inFirst, ← Real.exp_add]; congr 1; ring
  rw [e, inSecond]
  linear_combination P.c * Real.exp (-(P.d + P.m) * a) * h1

theorem inFirst_pos (a : ℝ) : 0 < P.inFirst a := Real.exp_pos _

variable {P}

theorem Valid.inSecond_nonneg (hP : P.Valid) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ P.inSecond a :=
  mul_nonneg (mul_nonneg hP.c_pos.le (Real.exp_pos _).le)
    (intervalIntegral.integral_nonneg ha fun _ _ => (Real.exp_pos _).le)

end Params

/-- `duration` is the mean time from the infection to the end of the protection or death. -/
theorem meanDuration : MeanDuration := by
  intro P hP
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hm := hP.m_nonneg
  have hα : 0 < P.c + P.m := by positivity
  have hβ : 0 < P.d + P.m := by positivity
  obtain ⟨C, hC, κ, hκ, hle⟩ := hP.stillProtected_le
  set f : ℝ → ℝ := fun a => Real.exp (-P.m * a) * P.stillProtected a with hf
  have hfe : ∀ a, f a = P.inFirst a + P.inSecond a := P.alive_mul_stillProtected
  have hf0 : ∀ a, 0 ≤ a → 0 ≤ f a := fun a ha => by
    rw [hfe]; exact add_nonneg (P.inFirst_pos a).le (hP.inSecond_nonneg ha)
  have hexp : Tendsto (fun a => C * Real.exp (-(κ * a))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a => κ * a) atTop atTop := tendsto_id.const_mul_atTop hκ
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  have hlim : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hexp
    · filter_upwards [eventually_ge_atTop 0] with a ha using hf0 a ha
    · filter_upwards [eventually_ge_atTop 0] with a ha
      refine (mul_le_of_le_one_left ?_ (Real.exp_le_one_iff.2 ?_)).trans (hle a ha)
      · exact pos_of_mul_pos_right ((P.inFirst_pos a).trans_le (by
          rw [P.alive_mul_stillProtected]; linarith [hP.inSecond_nonneg ha])) (Real.exp_pos _).le |>.le
      · have := mul_nonneg hm ha
        linarith
  have hx : Tendsto P.inFirst atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun a => (P.inFirst_pos a).le) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with a ha
    rw [hfe]; linarith [hP.inSecond_nonneg ha]
  set U : ℝ → ℝ := fun a =>
    -(1 / (P.d + P.m)) * f a - P.d / ((P.c + P.m) * (P.d + P.m)) * P.inFirst a with hU
  have hUd : ∀ a, HasDerivAt U (f a) a := fun a => by
    have h1 : HasDerivAt f (-(P.c + P.m) * P.inFirst a + (P.c * P.inFirst a - (P.d + P.m) * P.inSecond a)) a := by
      have h2 := (P.inFirst_deriv a).add (P.inSecond_deriv a)
      exact h2.congr_of_eventuallyEq (Eventually.of_forall hfe)
    refine ((h1.const_mul (-(1 / (P.d + P.m)))).sub ((P.inFirst_deriv a).const_mul _)).congr_deriv ?_
    rw [hfe]
    field_simp
    ring
  have hUl : Tendsto U atTop (𝓝 0) := by
    have h := (hlim.const_mul (-(1 / (P.d + P.m)))).sub (hx.const_mul (P.d / ((P.c + P.m) * (P.d + P.m))))
    rw [mul_zero, mul_zero, sub_zero] at h
    exact h
  have h1 : IntegrableOn f (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg' (fun a _ => hUd a)
    (fun a ha => hf0 a (le_of_lt ha)) hUl
  refine ⟨h1, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun a _ => hUd a) h1 hUl]
  have e1 : P.inFirst 0 = 1 := by simp [Params.inFirst]
  have e2 : f 0 = 1 := by simp [hf, Params.stillProtected]
  simp only [hU, e1, e2, Params.duration]
  field_simp
  ring

/-- The protected fraction, counted by the time since the infection. -/
theorem protectedFraction : ProtectedFraction := by
  intro P hP A hA y' z' F' h' t ht
  obtain ⟨y, z, F, J, M, R⟩ := exists_regular hP hA
  obtain ⟨ey, ez, eF⟩ := IsCourse.eqOn hP R.course h'
  have e : ∫ s in 0..t, Real.exp (-P.m * (t - s)) * P.stillProtected (t - s) * ((1 - y' s - z' s) * F' s) =
      ∫ s in 0..t, (P.inFirst (t - s) + P.inSecond (t - s)) * J s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    have hs0 : s ∈ Ici (0 : ℝ) := hs.1
    simp only [P.alive_mul_stillProtected, ey hs0, ez hs0, eF hs0, R.J_eq s hs.1]
  rw [e, ey ht, ez ht, P.alive_mul_stillProtected]
  have hq : ∀ a, HasDerivAt (fun a => P.inFirst a + P.inSecond a)
      (-(P.c + P.m) * P.inFirst a + (P.c * P.inFirst a - (P.d + P.m) * P.inSecond a)) a := fun a =>
    (P.inFirst_deriv a).add (P.inSecond_deriv a)
  have hc1 : Continuous P.inFirst := continuous_iff_continuousAt.2 fun a => (P.inFirst_deriv a).continuousAt
  have hc2 : Continuous P.inSecond := continuous_iff_continuousAt.2 fun a => (P.inSecond_deriv a).continuousAt
  have hsub : AEDeriv (fun s => t - 1 * s) (fun _ => 0 - 1) 0 t := (AEDeriv.const t 0 t).sub (AEDeriv.id_mul 1 0 t)
  have h1 := hsub.comp ht isOpen_univ (fun a _ => hq a) (by fun_prop) (mapsTo_univ _ _)
  have h2 := ((AEDeriv.id_mul (P.d + P.m) 0 t).exp ht).const_mul (Real.exp (-(P.d + P.m) * t))
  have h3 := (h1.mul (R.dy t ht)).add (h2.mul (R.dz t ht))
  have h4 : AEDeriv _ (fun s => (P.inFirst (t - s) + P.inSecond (t - s)) * J s) 0 t := h3.congr_deriv fun s => by
    have h5 := P.sub_mul_inSecond (t - s)
    have h6 : Real.exp (-(P.d + P.m) * (t - s)) =
        Real.exp (-(P.d + P.m) * t) * Real.exp ((P.d + P.m) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h6] at h5
    simp only [one_mul]
    linear_combination y s * h5
  rw [h4.integral_eq ht]
  have e0 : P.inFirst (t - 1 * t) = 1 ∧ P.inSecond (t - 1 * t) = 0 := by
    simp [Params.inFirst, Params.inSecond]
  have e1 : Real.exp (-(P.d + P.m) * t) * Real.exp ((P.d + P.m) * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have ey0 : y 0 = A.y₀ := by simpa using R.course.y_eq 0 le_rfl
  have ez0 : z 0 = A.z₀ := by simpa using R.course.z_eq 0 le_rfl
  simp only [e0.1, e0.2, e1, ey0, ez0, mul_zero, sub_zero, Real.exp_zero]
  ring

/-- If the past was at the equilibrium as well, the course is constant. -/
theorem constantCourse : ConstantCourse := by
  intro P hP hR A
  obtain ⟨C, κ, H⟩ := hP.exists_decay
  obtain ⟨hE, hy, hz, hF, hS, -⟩ := endemicLevel P hP hR
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hm := hP.m_nonneg
  have hκ := H.κ_pos
  have hC := H.C_nonneg
  have hR0 : 0 < P.R0 := one_pos.trans hR
  have hα : 0 < P.c + P.m := by positivity
  have hr : (1 - P.endemicY - P.endemicZ) * P.endemicF = P.endemicRate := by
    rw [hE.y_eq, Params.endemicY]; field_simp
  have hr0 : 0 < P.endemicRate := by rw [← hr, hS]; positivity
  have htail : ∀ t, 0 ≤ t → A.F₀ t = P.endemicRate * ∫ a in Ioi t, P.past a := fun t ht => by
    change P.endemicRate * _ = _
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun a ha => (P.past_of_nonneg (ht.trans (le_of_lt ha))).symm
  have hle : ∀ t, 0 ≤ t → A.F₀ t ≤ P.endemicRate * (C / κ) * Real.exp (-(κ * t)) := fun t ht => by
    rw [htail t ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.tail ht).2.2 hr0.le
  have hnn : ∀ t, 0 ≤ t → 0 ≤ A.F₀ t := fun t ht => by
    rw [htail t ht]; exact mul_nonneg hr0.le (H.tail ht).2.1
  have hmeas : Measurable A.F₀ := by
    have hk : Measurable P.kernel := by
      have := hP.lam_measurable
      unfold Params.kernel
      fun_prop
    have h1 : Measurable fun x : ℝ × ℝ => {x : ℝ × ℝ | x.1 < x.2}.indicator (fun x => P.kernel x.2) x :=
      (hk.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul P.endemicRate
    have e : A.F₀ = fun t => P.endemicRate * ∫ a, {x : ℝ × ℝ | x.1 < x.2}.indicator (fun x => P.kernel x.2) (t, a) := by
      funext t
      change P.endemicRate * ∫ a in Ioi t, P.kernel a = _
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [e]
    exact h2
  have hexpi := (H.exp_integrable 0)
  refine ⟨⟨hy.le, hz.le, ?_, hmeas, hnn, ⟨P.endemicRate * (C / κ), fun t ht => ?_⟩, ?_, ?_⟩, fun h0 => ?_, ?_⟩
  · change P.endemicY + P.endemicZ ≤ 1
    have := one_div_pos.2 hR0
    linarith
  · refine (hle t ht).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
    have := mul_nonneg hκ.le ht
    linarith
  · have h1 := (integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 hκ) 0).const_mul (P.endemicRate * (C / κ))
    simp only [neg_mul] at h1
    refine Integrable.mono' h1 hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hnn t (le_of_lt ht))]
    exact hle t (le_of_lt ht)
  · have h1 : Tendsto (fun t => P.endemicRate * (C / κ) * Real.exp (-(κ * t))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun a => κ * a) atTop atTop := tendsto_id.const_mul_atTop hκ
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (P.endemicRate * (C / κ))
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
    have h4 : ∫ v in 0..t, P.past v ≤ ∫ _ in 0..t, C :=
      intervalIntegral.integral_mono_on ht.1.le H.integrable.intervalIntegrable intervalIntegrable_const
        fun v _ => H.le v
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h4
    have h5 : t * (C + 1) < P.R0 := (lt_div_iff₀ (by positivity)).1 ht.2
    linarith [ht.1]
  · refine ⟨continuousOn_const, continuousOn_const, measurable_const, fun T => ⟨|P.endemicF|, fun _ _ => le_rfl⟩,
      fun t _ => ?_, fun t _ => ?_, fun t ht => ?_⟩
    · rw [hE.y_eq, sub_self]; simp [A]
    · rw [hE.z_eq, sub_self]; simp [A]
    · rw [H.past_integral _ ht, htail t ht, hr, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun v => P.past v) t, sub_self, sub_zero, ← (H.tail ht).1, hE.F_eq, hr]
      ring

/-- The assumptions of `Settling` can be satisfied together, also with latency. -/
theorem exampleTheorem : ExampleTheorem := by
  intro c hc d hd m hm r hr τ hτ
  let Q : Params := ⟨c, d, m, 0⟩
  have hQ : Q.Valid := ⟨hc, hd, hm, measurable_const, fun _ _ => le_rfl, 0, fun a _ => by simp [Q]⟩
  obtain ⟨hi, -⟩ := meanDuration Q hQ
  have hpos : ∀ a, 0 ≤ a → 0 < Real.exp (-m * a) * Q.stillProtected a := fun a ha => by
    have h1 : _ = _ := Q.alive_mul_stillProtected a
    change 0 < Real.exp (-Q.m * a) * Q.stillProtected a
    rw [h1]
    linarith [Q.inFirst_pos a, hQ.inSecond_nonneg ha]
  have hsp : ∀ a, 0 ≤ a → 0 ≤ Q.stillProtected a := fun a ha =>
    (pos_of_mul_pos_right (hpos a ha) (Real.exp_pos _).le).le
  have hspm : Measurable Q.stillProtected := by
    have h1 : Q.stillProtected = fun a => Real.exp (m * a) * (Q.inFirst a + Q.inSecond a) := by
      funext a
      rw [← Q.alive_mul_stillProtected, ← mul_assoc, ← Real.exp_add]
      simp [Q]
    rw [h1]
    have hc1 : Continuous Q.inFirst := continuous_iff_continuousAt.2 fun a => (Q.inFirst_deriv a).continuousAt
    have hc2 : Continuous Q.inSecond := continuous_iff_continuousAt.2 fun a => (Q.inSecond_deriv a).continuousAt
    exact (by fun_prop : Continuous fun a => Real.exp (m * a) * (Q.inFirst a + Q.inSecond a)).measurable
  set w : ℝ := ∫ a in Ioi τ, Real.exp (-m * a) * Q.stillProtected a with hw
  have hiτ : IntegrableOn (fun a => Real.exp (-m * a) * Q.stillProtected a) (Ioi τ) :=
    hi.mono_set (Ioi_subset_Ioi hτ)
  have hw0 : 0 < w := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hiτ).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha using (hpos a (hτ.trans (le_of_lt ha))).le
    · have h1 : Function.support (fun a => Real.exp (-m * a) * Q.stillProtected a) ∩ Ioi τ = Ioi τ :=
        inter_eq_right.2 fun a ha => (hpos a (hτ.trans (le_of_lt ha))).ne'
      rw [h1]; simp
  have hr0 : 0 < r := one_pos.trans hr
  let P : Params := ⟨c, d, m, (Ioi τ).indicator fun a => r / w * Q.stillProtected a⟩
  refine ⟨P, ⟨hc, hd, hm, (hspm.const_mul _).indicator measurableSet_Ioi, fun a ha => ?_, r / w, fun a ha => ?_⟩,
    rfl, rfl, rfl, ?_, fun a ha => ?_,
    ⟨1 / 4, 1 / 4, fun t => Real.exp (-t)⟩, ⟨by norm_num, by norm_num, by norm_num, by fun_prop,
      fun t _ => (Real.exp_pos _).le, ⟨1, fun t ht => Real.exp_le_one_iff.2 (neg_nonpos.2 ht)⟩,
      integrableOn_exp_neg_Ioi 0, Real.tendsto_exp_neg_atTop_nhds_zero⟩, fun h => ?_, by norm_num, by norm_num⟩
  · change 0 ≤ (Ioi τ).indicator (fun a => r / w * Q.stillProtected a) a
    exact indicator_apply_nonneg fun _ => mul_nonneg (by positivity) (hsp a ha)
  · change (Ioi τ).indicator (fun a => r / w * Q.stillProtected a) a ≤ r / w * Q.stillProtected a
    exact indicator_apply_le' (fun _ => le_rfl) fun _ => mul_nonneg (by positivity) (hsp a ha)
  · have h1 : ∀ a, P.kernel a = (Ioi τ).indicator (fun a => r / w * (Real.exp (-m * a) * Q.stillProtected a)) a :=
      fun a => by
        by_cases ha : a ∈ Ioi τ
        · simp only [Params.kernel, P, indicator_of_mem ha]; ring
        · simp only [Params.kernel, P, indicator_of_notMem ha, mul_zero]
    unfold Params.R0
    simp only [h1]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi hτ), integral_const_mul, ← hw]
    field_simp
  · change (Ioi τ).indicator (fun a => r / w * Q.stillProtected a) a = 0
    exact indicator_of_notMem (fun h => lt_asymm ha.2 h) _
  · have hne : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.2 (by simp)
    obtain ⟨t, ht⟩ := h.exists
    exact (Real.exp_pos _).ne' ht

end SIRS.InfectionAge
