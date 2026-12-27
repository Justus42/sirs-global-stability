module

public import SIRS.FixedProtection.Statement
public import SIRS.InfectionAge.Controls

@[expose] public section

/-!
# The same past with the protection of the ordinary SIRS model

`uniqueCourse`, `ordinaryCase` and `onlyTheDistributionMatters` prove the statements of the same name in `Statement.lean`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.FixedProtection

open SIRS.InfectionAge (intervalIntegrable_of_bounded eq_zero_of_le_integral uniformContinuous_conv Params)

/-- The past determines the course. -/
theorem uniqueCourse : UniqueCourse := by
  rintro Q lam hQ hl ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ J₀ S F S' F' h h'
  have hc₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 le_rfl)
  have hc₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0 le_rfl)
  have ext : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → Continuous fun s => f (max 0 s) := fun hf =>
    hf.comp_continuous (by fun_prop) fun s => le_max_left _ _
  have key : ∀ T, 0 ≤ T → |S T - S' T| + |F T - F' T| = 0 := by
    intro T hT
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.S_continuous.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (h'.S_continuous.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))
    obtain ⟨M₁, hM₁⟩ := h.F_bounded T
    obtain ⟨M₂, hM₂⟩ := h'.F_bounded T
    simp only [Real.norm_eq_abs] at hB₁ hB₂
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have b₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0 h0)
    have b₂ : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0 h0)
    have m₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 h0)
    have m₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 h0)
    have hS := (ext h.S_continuous).measurable
    have hS' := (ext h'.S_continuous).measurable
    let w : ℝ → ℝ := fun s => |S (max 0 s) - S' (max 0 s)| + |F s - F' s|
    have hwm : Measurable w := ((hS.sub hS').abs).add ((h.F_measurable.sub h'.F_measurable).abs)
    have hw0 : ∀ s, 0 ≤ w s := fun s => by positivity
    have hwe : ∀ s, 0 ≤ s → w s = |S s - S' s| + |F s - F' s| := fun s hs => by simp only [w, max_eq_right hs]
    have hwi : ∀ t ∈ Icc 0 T, IntervalIntegrable w volume 0 t := fun t ht =>
      intervalIntegrable_of_bounded hwm ht.1 (M := B₁ + B₂ + (M₁ + M₂)) fun s hs => by
        have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (hw0 s), hwe s hs.1]
        exact add_le_add ((abs_sub _ _).trans (add_le_add (hB₁ s hs') (hB₂ s hs')))
          ((abs_sub _ _).trans (add_le_add (hM₁ s hs') (hM₂ s hs')))
    set L := M₁ + B₂ with hL
    have hL0 : 0 ≤ L := by positivity
    have hd : ∀ s ∈ Icc 0 T, |S s * F s - S' s * F' s| ≤ L * w s := fun s hs => by
      have e : S s * F s - S' s * F' s = (S s - S' s) * F s + S' s * (F s - F' s) := by ring
      rw [e, hwe s hs.1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul_of_nonneg_left (hM₁ s hs) (abs_nonneg (S s - S' s))
      have h2 := mul_le_mul_of_nonneg_right (hB₂ s hs) (abs_nonneg (F s - F' s))
      have h3 := mul_nonneg b₂ (abs_nonneg (S s - S' s))
      have h4 := mul_nonneg m₁ (abs_nonneg (F s - F' s))
      linarith
    have diff : ∀ {K : ℝ → ℝ} {C : ℝ}, Measurable K → 0 ≤ C → (∀ a, 0 ≤ a → |K a| ≤ C) → ∀ t ∈ Icc 0 T,
        |(∫ s in 0..t, K (t - s) * (S s * F s)) - ∫ s in 0..t, K (t - s) * (S' s * F' s)| ≤
          C * L * ∫ s in 0..t, w s := by
      intro K C hK hC hKC t ht
      have hi : ∀ {G H : ℝ → ℝ} {B M : ℝ}, Measurable (fun s => G (max 0 s)) → Measurable H → 0 ≤ B →
          (∀ s ∈ Icc 0 T, |G s| ≤ B) → (∀ s ∈ Icc 0 T, |H s| ≤ M) →
          IntervalIntegrable (fun s => K (t - s) * (G s * H s)) volume 0 t := by
        intro G H B M hG hH hB h1 h2
        have h3 : IntervalIntegrable (fun s => K (t - s) * (G (max 0 s) * H s)) volume 0 t :=
          intervalIntegrable_of_bounded ((hK.comp (measurable_const.sub measurable_id)).mul (hG.mul hH)) ht.1
            (M := C * (B * M)) fun s hs => by
              have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
              change ‖K (t - s) * (G (max 0 s) * H s)‖ ≤ _
              rw [max_eq_right hs.1, Real.norm_eq_abs, abs_mul, abs_mul]
              exact mul_le_mul (hKC _ (by linarith [hs.2])) (mul_le_mul (h1 s hs') (h2 s hs') (abs_nonneg _) hB)
                (by positivity) hC
        refine h3.congr fun s hs => ?_
        rw [uIoc_of_le ht.1] at hs
        simp only [max_eq_right hs.1.le]
      rw [← intervalIntegral.integral_sub (hi hS h.F_measurable b₁ hB₁ hM₁) (hi hS' h'.F_measurable b₂ hB₂ hM₂),
        ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le (g := fun s => C * L * w s) ht.1 (ae_of_all _ fun s hs => ?_)
        ((hwi t ht).const_mul _)
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul (hKC _ (by linarith [hs.2])) (hd s hs') (abs_nonneg _) hC
    have h1 := eq_zero_of_le_integral (hwi T ⟨hT, le_rfl⟩) (fun t _ => hw0 t) (L := C₁ * L + C₂ * L) (fun t ht => by
      have e1 : S t - S' t = -((∫ s in 0..t, Q (t - s) * (S s * F s)) - ∫ s in 0..t, Q (t - s) * (S' s * F' s)) := by
        rw [h.S_eq t ht.1, h'.S_eq t ht.1]; ring
      have e2 : F t - F' t = (∫ s in 0..t, lam (t - s) * (S s * F s)) - ∫ s in 0..t, lam (t - s) * (S' s * F' s) := by
        rw [h.F_eq t ht.1, h'.F_eq t ht.1]; ring
      rw [hwe t ht.1, e1, e2, abs_neg, add_mul]
      exact add_le_add (diff hQ hc₁ hC₁ t ht) (diff hl hc₂ hC₂ t ht)) (t := T) ⟨hT, le_rfl⟩
    rwa [hwe T hT] at h1
  constructor
  · intro t ht
    have h1 := key t ht
    have h2 : |S t - S' t| = 0 := le_antisymm (by linarith [abs_nonneg (F t - F' t)]) (abs_nonneg _)
    exact (sub_eq_zero.1 (abs_eq_zero.1 h2)).symm
  · intro t ht
    have h1 := key t ht
    have h2 : |F t - F' t| = 0 := le_antisymm (by linarith [abs_nonneg (S t - S' t)]) (abs_nonneg _)
    exact (sub_eq_zero.1 (abs_eq_zero.1 h2)).symm

variable {P : Params} {J₀ : ℝ → ℝ}

theorem still_eq (hm : P.m = 0) (a : ℝ) : P.stillProtected a = P.inFirst a + P.inSecond a := by
  rw [← P.alive_mul_stillProtected, hm]; simp

theorem first_eq (hm : P.m = 0) (a : ℝ) : P.inFirst a = Real.exp (-P.c * a) := by simp [Params.inFirst, hm]

theorem still_continuous (hm : P.m = 0) : Continuous P.stillProtected := by
  rw [funext (still_eq hm)]
  exact continuous_iff_continuousAt.2 fun a => ((P.inFirst_deriv a).add (P.inSecond_deriv a)).continuousAt

theorem still_nonneg (hP : P.Valid) (hm : P.m = 0) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ P.stillProtected a := by
  rw [still_eq hm]; exact add_nonneg (P.inFirst_pos a).le (hP.inSecond_nonneg ha)

/-- Being protected for the time `a`, and then for another time `t`. -/
theorem still_add (hm : P.m = 0) (t a : ℝ) : P.stillProtected (t + a) =
    Real.exp (-P.c * a) * P.stillProtected t + (P.stillProtected a - Real.exp (-P.c * a)) * Real.exp (-P.d * t) := by
  have hi : ∀ x y, IntervalIntegrable (fun s => Real.exp ((P.d - P.c) * s)) volume x y := fun x y =>
    Continuous.intervalIntegrable (by fun_prop) x y
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a (t + a))
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (fun s => Real.exp ((P.d - P.c) * s)) a
  have h3 : ∀ s, Real.exp ((P.d - P.c) * (s + a)) = Real.exp ((P.d - P.c) * a) * Real.exp ((P.d - P.c) * s) := fun s => by
    rw [← Real.exp_add]; congr 1; ring
  simp only [h3, intervalIntegral.integral_const_mul, zero_add] at h2
  rw [still_eq hm, still_eq hm, still_eq hm, first_eq hm, first_eq hm, first_eq hm]
  simp only [Params.inSecond, hm, add_zero]
  rw [← h1, ← h2]
  have e1 : Real.exp (-P.c * (t + a)) = Real.exp (-P.c * a) * Real.exp (-P.c * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-P.d * (t + a)) = Real.exp (-P.d * a) * Real.exp (-P.d * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-P.d * a) * Real.exp ((P.d - P.c) * a) = Real.exp (-P.c * a) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  linear_combination P.c * Real.exp (-P.d * t) * (∫ s in 0..t, Real.exp ((P.d - P.c) * s)) * e3

/-- A bounded past, multiplied by something that decays exponentially with the time since the infection. -/
theorem past_integrable {g : ℝ → ℝ} {C D κ t : ℝ} (hg : Measurable g) (hJ : Measurable J₀) (hκ : 0 < κ)
    (hgC : ∀ a, 0 ≤ a → |g a| ≤ C * Real.exp (-(κ * a))) (hJC : ∀ u < 0, |J₀ u| ≤ D) (ht : 0 ≤ t) :
    IntegrableOn (fun u => g (t - u) * J₀ u) (Iio 0) ∧
      |∫ u in Iio 0, g (t - u) * J₀ u| ≤ C * D / κ * Real.exp (-(κ * t)) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hgC 0 le_rfl)
  have hexp : IntegrableOn (fun u => C * D * Real.exp (-(κ * t)) * Real.exp (κ * u)) (Iio 0) :=
    ((integrableOn_exp_mul_Iic hκ 0).mono_set Iio_subset_Iic_self).const_mul _
  have hle : ∀ᵐ u ∂volume.restrict (Iio (0 : ℝ)), ‖g (t - u) * J₀ u‖ ≤ C * D * Real.exp (-(κ * t)) * Real.exp (κ * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
    have hu' : u < 0 := hu
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hgC _ (by linarith)) (hJC u hu) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show -(κ * (t - u)) = -(κ * t) + κ * u by ring, Real.exp_add]
    ring
  refine ⟨hexp.mono' ((hg.comp (measurable_const.sub measurable_id)).mul hJ).aestronglyMeasurable hle, ?_⟩
  refine (norm_integral_le_of_norm_le hexp hle).trans (le_of_eq ?_)
  rw [integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hκ]
  simp
  ring

/-- **The ordinary SIRS model is a special case.** -/
theorem ordinaryCase : OrdinaryCase := by
  intro P hP hm J₀ hJ
  obtain ⟨C, hC, κ, hκ, hle⟩ := hP.stillProtected_le
  obtain ⟨B, hB⟩ := hP.lam_le
  obtain ⟨D, hD⟩ := hJ.bounded
  have hD0 : 0 ≤ D := (hJ.nonneg (-1) (by norm_num)).trans (hD (-1) (by norm_num))
  have hJD : ∀ u < 0, |J₀ u| ≤ D := fun u hu => by rw [abs_of_nonneg (hJ.nonneg u hu)]; exact hD u hu
  have hstill : ∀ a, 0 ≤ a → |P.stillProtected a| ≤ C * Real.exp (-(κ * a)) := fun a ha => by
    rw [abs_of_nonneg (still_nonneg hP hm ha)]; exact hle a ha
  have hfirst_le : ∀ a, 0 ≤ a → Real.exp (-P.c * a) ≤ P.stillProtected a := fun a ha => by
    rw [still_eq hm, first_eq hm]; linarith [hP.inSecond_nonneg ha]
  have hfirst : ∀ a, 0 ≤ a → |Real.exp (-P.c * a)| ≤ C * Real.exp (-(κ * a)) := fun a ha => by
    rw [abs_of_pos (Real.exp_pos _)]; exact (hfirst_le a ha).trans (hle a ha)
  have hlam : ∀ a, 0 ≤ a → |P.lam a| ≤ |B| * C * Real.exp (-(κ * a)) := fun a ha => by
    rw [abs_of_nonneg (hP.lam_nonneg a ha), mul_assoc]
    exact (hB a ha).trans (mul_le_mul (le_abs_self B) (hle a ha) (still_nonneg hP hm ha) (abs_nonneg B))
  have hsm := (still_continuous hm).measurable
  have hfm : Measurable fun a => Real.exp (-P.c * a) := by fun_prop
  have hneg : ∀ {g : ℝ → ℝ}, (∀ a, 0 ≤ a → 0 ≤ g a) → ∀ t, 0 ≤ t → 0 ≤ ∫ u in Iio 0, g (t - u) * J₀ u := fun hg t ht =>
    setIntegral_nonneg measurableSet_Iio fun u hu =>
      mul_nonneg (hg _ (by linarith [show u < 0 from hu])) (hJ.nonneg u hu)
  have i1 := fun t ht => (past_integrable (t := t) hsm hJ.measurable hκ hstill hJD ht).1
  have i2 := fun t ht => (past_integrable (t := t) hfm hJ.measurable hκ hfirst hJD ht).1
  have hy : (startOf P J₀).y₀ = ∫ u in Iio 0, Real.exp (-P.c * (0 - u)) * J₀ u := by simp only [startOf, zero_sub]
  have hz : (startOf P J₀).z₀ = ∫ u in Iio 0, (P.stillProtected (0 - u) - Real.exp (-P.c * (0 - u))) * J₀ u := by
    simp only [startOf, zero_sub]
  have hyz : (startOf P J₀).y₀ + (startOf P J₀).z₀ = ∫ u in Iio 0, P.stillProtected (0 - u) * J₀ u := by
    rw [hy, hz, ← integral_add (i2 0 le_rfl) (((i1 0 le_rfl).sub (i2 0 le_rfl)).congr
      (ae_of_all _ fun u => by simp only [Pi.sub_apply]; ring))]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only []
    ring
  have hF0 : ∀ t, 0 ≤ t → 0 ≤ (startOf P J₀).F₀ t := hneg hP.lam_nonneg
  have hFle : ∀ t, 0 ≤ t → (startOf P J₀).F₀ t ≤ |B| * C * D / κ * Real.exp (-(κ * t)) := fun t ht =>
    (le_abs_self _).trans (past_integrable hP.lam_measurable hJ.measurable hκ hlam hJD ht).2
  have hFm : Measurable (startOf P J₀).F₀ := by
    have h : StronglyMeasurable (Function.uncurry fun t u : ℝ => P.lam (t - u) * J₀ u) :=
      ((hP.lam_measurable.comp (measurable_fst.sub measurable_snd)).mul
        (hJ.measurable.comp measurable_snd)).stronglyMeasurable
    exact h.integral_prod_right.measurable
  have hA : (startOf P J₀).Valid := {
      y₀_nonneg := by rw [hy]; exact hneg (g := fun a => Real.exp (-P.c * a)) (fun a _ => (Real.exp_pos _).le) 0 le_rfl
      z₀_nonneg := by
        rw [hz]
        exact hneg (g := fun a => P.stillProtected a - Real.exp (-P.c * a)) (fun a ha => sub_nonneg.2 (hfirst_le a ha)) 0 le_rfl
      sum_le_one := by rw [hyz]; simpa only [zero_sub] using hJ.protected_le_one
      F₀_measurable := hFm
      F₀_nonneg := hF0
      F₀_bounded := ⟨|B| * C * D / κ, fun t ht => (hFle t ht).trans
        (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith)))⟩
      F₀_integrable := by
        have he : IntegrableOn (fun t => |B| * C * D / κ * Real.exp (-κ * t)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hκ) 0).const_mul _
        refine he.mono' hFm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 t (le_of_lt ht)), neg_mul]
        exact hFle t (le_of_lt ht)
      F₀_tendsto := by
        have h1 : Tendsto (fun t => κ * t) atTop atTop := tendsto_id.const_mul_atTop hκ
        have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (|B| * C * D / κ)
        rw [mul_zero] at h2
        exact squeeze_zero' ((eventually_ge_atTop 0).mono hF0) ((eventually_ge_atTop 0).mono hFle) h2 }
  refine ⟨hA, fun y z F h => ?_⟩
  · exact {
      S_continuous := (continuousOn_const.sub h.y_continuous).sub h.z_continuous
      F_measurable := h.F_measurable
      F_bounded := h.F_bounded
      S_eq := fun t ht => by
        have h1 := InfectionAge.protectedFraction P hP _ hA y z F h t ht
        have h2 : ∫ u in Iio 0, P.stillProtected (t - u) * J₀ u =
            (startOf P J₀).y₀ * P.stillProtected t + (startOf P J₀).z₀ * Real.exp (-P.d * t) := by
          rw [hy, hz, ← integral_mul_const, ← integral_mul_const, ← integral_add ((i2 0 le_rfl).mul_const _)
            ((((i1 0 le_rfl).sub (i2 0 le_rfl)).congr
              (ae_of_all _ fun u => by simp only [Pi.sub_apply]; ring)).mul_const _)]
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          simp only [zero_sub]
          rw [sub_eq_add_neg, still_add hm]
          ring
        simp only [hm, neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero] at h1
        rw [h2]
        linarith
      F_eq := fun t ht => by
        rw [h.F_eq t ht]
        simp [Params.kernel, hm, startOf] }

theorem oneUnit_measurable (R : ℝ) : Measurable (oneUnit R) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem fixedTime_measurable (r : ℝ) : Measurable (fixedTime r) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem still_le_one (hP : P.Valid) (hm : P.m = 0) {a : ℝ} (ha : 0 ≤ a) : P.stillProtected a ≤ 1 := by
  have hd : ∀ x, HasDerivAt P.stillProtected (-P.d * P.inSecond x) x := fun x => by
    rw [funext (still_eq hm)]
    refine ((P.inFirst_deriv x).add (P.inSecond_deriv x)).congr_deriv ?_
    rw [hm]; ring
  have h := antitoneOn_of_deriv_nonpos (convex_Ici 0) (still_continuous hm).continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      nlinarith [mul_nonneg hP.d_pos.le (hP.inSecond_nonneg (le_of_lt hx))]) (self_mem_Ici (a := (0 : ℝ))) ha ha
  simpa [Params.stillProtected] using h

/-- The integral of a function that is `k` up to the time `ℓ` and then `0`. -/
theorem integral_step (k : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ∫ a in Ioi 0, (if a < ℓ then k else 0) = k * ℓ := by
  have e : ∀ a : ℝ, (if a < ℓ then k else 0) = (Iio ℓ).indicator (fun _ => k) a := fun a => by
    simp [indicator, mem_Iio]
  simp only [e]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const]
  simp [hℓ, mul_comm]

/-- **Only the distribution of the time of protection matters.** -/
theorem onlyTheDistributionMatters : OnlyTheDistributionMatters := by
  intro r hr R hR p q J₀ S F W P
  have hr0 : 0 < r := by linarith [show 1 < r from hr]
  have hR0 : 0 < R := by linarith [show 1 < R from hR]
  have hm : P.m = 0 := rfl
  have hc : 0 < P.c := by change 0 < 2 / r; positivity
  have hsecond : ∀ a, 0 ≤ a → 0 ≤ P.inSecond a := fun a ha =>
    mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) (intervalIntegral.integral_nonneg ha fun _ _ => (Real.exp_pos _).le)
  have hP : P.Valid := {
    c_pos := hc
    d_pos := hc
    m_nonneg := le_rfl
    lam_measurable := oneUnit_measurable R
    lam_nonneg := fun a _ => by
      change 0 ≤ oneUnit R a
      unfold oneUnit
      split_ifs <;> linarith
    lam_le := by
      refine ⟨R * Real.exp P.c, fun a ha => ?_⟩
      have h1 : Real.exp (-P.c * a) ≤ P.stillProtected a := by
        rw [still_eq hm, first_eq hm]; linarith [hsecond a ha]
      have h0 := (Real.exp_pos _).le.trans h1
      change oneUnit R a ≤ _
      unfold oneUnit
      split_ifs with h
      · have h2 : 1 ≤ Real.exp P.c * Real.exp (-P.c * a) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos P.c).le
        rw [mul_assoc]
        nlinarith
      · positivity }
  have hRR : P.R0 = R := by
    have h := integral_step R zero_le_one
    rw [mul_one] at h
    rw [Params.R0, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    simp [Params.kernel, P, oneUnit]
  have hdur : P.duration = r := by
    change (2 / r + 2 / r + 0) / ((2 / r + 0) * (2 / r + 0)) = r
    field_simp
    norm_num
  have hfix : ∫ a in Ioi 0, fixedTime r a = r := by
    have h := integral_step 1 hr0.le
    rwa [one_mul] at h
  obtain ⟨D, hD⟩ := W.past.bounded
  have hD0 : 0 ≤ D := (W.past.nonneg (-1) (by norm_num)).trans (hD (-1) (by norm_num))
  have hJD : ∀ u < 0, |J₀ u| ≤ D := fun u hu => by rw [abs_of_nonneg (W.past.nonneg u hu)]; exact hD u hu
  have hstep : ∀ {K : ℝ → ℝ} {k ℓ : ℝ}, 0 ≤ k → (∀ a, K a = if a < ℓ then k else 0) → ∀ a, 0 ≤ a →
      |K a| ≤ k * Real.exp ℓ * Real.exp (-(1 * a)) := by
    intro K k ℓ hk hK a _
    rw [hK]
    split_ifs with h
    · rw [abs_of_nonneg hk, mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hk (Real.one_le_exp (by linarith))
    · rw [abs_zero]; positivity
  have hJs : IsPast P.stillProtected J₀ := {
    measurable := W.past.measurable
    nonneg := W.past.nonneg
    bounded := W.past.bounded
    protected_le_one := by
      refine le_trans ?_ W.past.protected_le_one
      have h1 := (past_integrable (t := 0) (fixedTime_measurable r) W.past.measurable one_pos
        (hstep zero_le_one fun a => rfl) hJD le_rfl).1
      simp only [zero_sub] at h1
      have hle : ∀ u ∈ Iio (0 : ℝ), P.stillProtected (-u) * J₀ u ≤ fixedTime r (-u) * J₀ u := fun u hu => by
        have hu' : u < 0 := hu
        by_cases h : u ≤ -r
        · rw [W.past_eq_zero u h, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ (W.past.nonneg u hu)
          rw [fixedTime, ite_eq_left (by linarith [not_le.1 h])]
          exact still_le_one hP hm (by linarith)
      refine setIntegral_mono_on (h1.mono' ?_ ?_) h1 measurableSet_Iio hle
      · exact (((still_continuous hm).measurable.comp measurable_neg).mul W.past.measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
        have hu' : u < 0 := hu
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (still_nonneg hP hm (by linarith)) (W.past.nonneg u hu))]
        exact hle u hu }
  obtain ⟨hA, hcourse⟩ := ordinaryCase P hP hm J₀ hJs
  have hI : (startOf P J₀).Infected := by
    -- `F₀` is continuous from time `0` on and positive at time `0`
    set g : ℝ → ℝ := (Ico 0 1).indicator fun _ => R with hg
    set J : ℝ → ℝ := (Iio 0).indicator J₀ with hJd
    have hgi : Integrable g := by
      rw [hg, integrable_indicator_iff measurableSet_Ico]; exact integrableOn_const (by simp)
    have hcont := (uniformContinuous_conv hgi (W.past.measurable.indicator measurableSet_Iio).aestronglyMeasurable
      (M := D) fun s => by
        by_cases hs : s ∈ Iio (0 : ℝ)
        · rw [indicator_of_mem hs]; exact hJD s hs
        · rw [indicator_of_notMem hs, abs_zero]; exact hD0).continuous
    have he : ∀ t, 0 ≤ t → (startOf P J₀).F₀ t = ∫ s, g (t - s) * J s := fun t ht => by
      change ∫ u in Iio 0, oneUnit R (t - u) * J₀ u = _
      rw [← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      by_cases hu : u ∈ Iio (0 : ℝ)
      · have hu' : u < 0 := hu
        simp only [hJd, indicator_of_mem hu]
        congr 1
        by_cases h : t - u < 1
        · rw [hg, indicator_of_mem (show t - u ∈ Ico (0 : ℝ) 1 from ⟨by linarith, h⟩), oneUnit, ite_eq_left h]
        · rw [hg, indicator_of_notMem (fun h' : t - u ∈ Ico (0 : ℝ) 1 => h h'.2), oneUnit, ite_eq_right h]
      · simp only [hJd, indicator_of_notMem hu, mul_zero]
    have h0 : 0 < ∫ s, g (0 - s) * J s := by
      have h1 := W.course.F_eq 0 le_rfl
      rw [intervalIntegral.integral_same, add_zero] at h1
      rw [← he 0 le_rfl]
      change 0 < ∫ u in Iio 0, oneUnit R (0 - u) * J₀ u
      rw [← h1]
      exact W.F_pos 0 le_rfl
    intro hz
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually (lt_mem_nhds h0))
    have h2 : ∀ᵐ t ∂volume.restrict (Ioo 0 ε), False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hz, ae_restrict_mem measurableSet_Ioo]
        with t h3 ht
      rw [he t ht.1.le] at h3
      have h4 := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)
      exact h4.ne' h3
    rw [ae_iff] at h2
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_eq_zero] at h2
    linarith
  obtain ⟨y, z, F₁, hyz, -, -⟩ := InfectionAge.exactlyOneCourse P hP _ hA
  have h1 := hcourse y z F₁ hyz
  refine ⟨hP, hRR, hdur, hfix, hJs, ⟨_, _, h1⟩, fun S' F' h' => ?_⟩
  obtain ⟨eS, eF⟩ := uniqueCourse P.stillProtected (oneUnit R) (still_continuous hm).measurable (oneUnit_measurable R)
    ⟨1, fun a ha => by rw [abs_of_nonneg (still_nonneg hP hm ha)]; exact still_le_one hP hm ha⟩
    ⟨R, fun a _ => by
      unfold oneUnit
      split_ifs
      · rw [abs_of_pos hR0]
      · rw [abs_zero]; exact hR0.le⟩ J₀ _ _ S' F' h1 h'
  obtain ⟨-, -, l1, l2⟩ := InfectionAge.settling P hP (by rw [hRR]; exact hR) _ hA hI y z F₁ hyz
  rw [hRR] at l1
  have e : P.endemicF = (R - 1) / r := by rw [Params.endemicF, hRR, hdur]
  rw [e] at l2
  exact ⟨l1.congr' ((eventually_ge_atTop 0).mono fun t ht => (eS ht).symm),
    l2.congr' ((eventually_ge_atTop 0).mono fun t ht => (eF ht).symm)⟩

end SIRS.FixedProtection
