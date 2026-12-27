module

public import SIRS.GammaProtection.Core
public import SIRS.InfectionAge.Convergence

@[expose] public section

/-!
# From the susceptible fraction to the infections

`Regular.state`: once there is infection, it reaches everybody's past, so that `Regular.S_tendsto` applies. `renewal`: a bounded
function that is asymptotically its own mean over the time of protection converges, if the protected fraction does.
`Regular.settles` puts this together.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.GammaProtection

open SIRS.AgeStructure SIRS.InfectionAge

variable {f P g j S F : ℝ → ℝ} {T C κ C' B M : ℝ}

theorem conv_neg (g x : ℝ → ℝ) (t : ℝ) : conv g (fun s => -x s) t = -conv g x t := by
  rw [conv, conv, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun s => by ring)

/-- The convolution, split at time `0`. -/
theorem conv_split {q x : ℝ → ℝ} (h0 : ∀ u < 0, q u = 0) (hq : Integrable q) (hx : Measurable x) (hM : ∀ s, |x s| ≤ M) {t : ℝ}
    (ht : 0 ≤ t) : conv q x t = (∫ u in Iio 0, q (t - u) * x u) + ∫ s in 0..t, q (t - s) * x s := by
  have hi := conv_integrable hq hx.aestronglyMeasurable hM t
  rw [conv_eq h0 x ht, conv, ← integral_Iic_eq_integral_Iio, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn
    hi.integrableOn, ← integral_indicator measurableSet_Ioi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hs]
  · simp only [indicator_of_notMem hs, mul_zero]

/-! ## Renewal -/

/-- One half of `renewal`. -/
theorem renewal_le (L : Law f P T C κ) {u : ℝ → ℝ} {ℓ : ℝ} (hu : Measurable u) (hM : ∀ s, |u s| ≤ M)
    (h1 : Tendsto (fun t => u t - conv f u t) atTop (𝓝 0)) (h2 : Tendsto (conv P u) atTop (𝓝 ℓ)) :
    limsup u atTop ≤ ℓ / T := by
  have hT := L.T_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hb1 : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨M, fun s => (abs_le.1 (hM s)).2⟩
  have hb2 : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨-M, fun s => (abs_le.1 (hM s)).1⟩
  set U := limsup u atTop with hU
  have hUM : |U| ≤ M := by
    rw [abs_le]
    refine ⟨le_limsup_of_frequently_le (Frequently.of_forall fun s => (abs_le.1 (hM s)).1) hb1,
      limsup_le_of_le hb2.isCoboundedUnder_le (Eventually.of_forall fun s => (abs_le.1 (hM s)).2)⟩
  set M' := 2 * M + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  rw [le_div_iff₀ hT, mul_comm]
  -- it is enough to have it up to a small error
  suffices h : ∀ η, 0 < η → T * U ≤ ℓ + (3 * M' + 1) * η by
    by_contra! hlt
    have h3 := h ((T * U - ℓ) / (2 * (3 * M' + 1))) (div_pos (by linarith) (by positivity))
    have e : (3 * M' + 1) * ((T * U - ℓ) / (2 * (3 * M' + 1))) = (T * U - ℓ) / 2 := by field_simp
    rw [e] at h3
    linarith
  intro η hη
  -- the tail of `P`
  obtain ⟨ℓ₁, hℓ₁, hℓ₁'⟩ : ∃ ℓ₁ ≥ η, ∫ v in Ioi ℓ₁, P v ≤ η := by
    have h3 : Tendsto (fun x => C / κ * Real.exp (-(κ * x))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop L.κ_pos)).const_mul (C / κ)
      simpa using this
    obtain ⟨x, h4, h5⟩ := ((h3.eventually (ge_mem_nhds hη)).and (eventually_ge_atTop η)).exists
    exact ⟨x, h5, (L.decays.tail (hη.le.trans h5)).2.2.trans h4⟩
  have hℓ₁0 : 0 < ℓ₁ := hη.trans_le hℓ₁
  -- between `η` and `ℓ₁` the density has a positive lower bound
  obtain ⟨K, hK0, hK⟩ : ∃ K > 0, ∀ s ∈ Icc η ℓ₁, P s ≤ K * f s := by
    obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hℓ₁)
      (L.f_cont.mono fun s hs => hη.trans_le (mem_Icc.1 hs).1)
    have hq0 := L.f_pos q (hη.trans_le hq.1)
    refine ⟨1 / f q, by positivity, fun s hs => (L.P_le_one s).trans ?_⟩
    have h3 : f q ≤ f s := hmin hs
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hq0]; linarith
  -- the tail of `f`
  obtain ⟨ℓ₂, hℓ₂, hℓ₂'⟩ : ∃ ℓ₂ ≥ ℓ₁, K * P ℓ₂ ≤ η := by
    have h3 : Tendsto (fun x => K * P x) atTop (𝓝 0) := by simpa using L.P_tendsto.const_mul K
    obtain ⟨x, h4, h5⟩ := ((h3.eventually (ge_mem_nhds hη)).and (eventually_ge_atTop ℓ₁)).exists
    exact ⟨x, h5, h4⟩
  have hℓ₂0 : 0 ≤ ℓ₂ := hℓ₁0.le.trans hℓ₂
  have hf2 : ∫ v in Ioi ℓ₂, f v = P ℓ₂ := by
    have h3 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := ℓ₂) L.f_int.integrableOn L.f_int.integrableOn
    rw [L.f_Ioi] at h3
    rw [L.P_eq ℓ₂ hℓ₂0]
    linarith
  set ε := min 1 (η / (3 * K + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : (3 * K + 1) * ε ≤ η := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (η / (3 * K + 1))) (show 0 ≤ 3 * K + 1 by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : (3 * K + 1) ≠ 0)] at this
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt (show limsup u atTop < U + ε by linarith) hb1)
  have h3 : ∃ᶠ t in atTop, U - ε < u t := frequently_lt_of_lt_limsup hb2.isCoboundedUnder_le (by linarith)
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := (h3.and_eventually ((h1.eventually (Metric.ball_mem_nhds 0 hε0)).and
    ((h2.eventually (Metric.ball_mem_nhds ℓ hε0)).and (eventually_ge_atTop (t₀ + ℓ₂))))).exists
  rw [Real.dist_eq, sub_zero, abs_lt] at ht2
  rw [Real.dist_eq, abs_lt] at ht3
  -- the pointwise estimate
  set c := U + ε with hc
  have hh : ∀ q, |c - u q| ≤ M' := fun q => by
    have h4 := abs_le.1 (hM q)
    have h5 := abs_le.1 hUM
    rw [abs_le]; constructor <;> linarith
  have hiP : Integrable fun s => P (t - s) * (c - u s) :=
    conv_integrable L.P_int (hu.const_sub c).aestronglyMeasurable hh t
  have hif : Integrable fun s => f (t - s) * (c - u s) :=
    conv_integrable L.f_int (hu.const_sub c).aestronglyMeasurable hh t
  set E : ℝ → ℝ := fun v => M' * (Ioc 0 η).indicator (fun _ => 1) v + M' * (Ioi ℓ₁).indicator P v +
    M' * K * (Ioi ℓ₂).indicator f v with hE
  have i1 : Integrable fun v : ℝ => M' * (Ioc 0 η).indicator (fun _ => (1 : ℝ)) v :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))).const_mul M'
  have i2 : Integrable fun v => M' * (Ioi ℓ₁).indicator P v :=
    ((integrable_indicator_iff measurableSet_Ioi).2 L.P_int.integrableOn).const_mul M'
  have i3 : Integrable fun v => M' * K * (Ioi ℓ₂).indicator f v :=
    ((integrable_indicator_iff measurableSet_Ioi).2 L.f_int.integrableOn).const_mul (M' * K)
  have hEi : Integrable E := (i1.add i2).add i3
  have hEv : ∫ v, E v ≤ 3 * M' * η := by
    have e1 : ∫ v, E v = M' * η + M' * (∫ v in Ioi ℓ₁, P v) + M' * K * P ℓ₂ := by
      have h4 := integral_add (i1.add i2) i3
      have h5 := integral_add i1 i2
      simp only [Pi.add_apply] at h4 h5
      rw [hE, h4, h5, integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi, hf2]
      simp [hη.le]
    rw [e1]
    have h4 := mul_le_mul_of_nonneg_left hℓ₁' hM'0.le
    have h5 := mul_le_mul_of_nonneg_left hℓ₂' hM'0.le
    linarith
  have hpt : ∀ᵐ s, P (t - s) * (c - u s) ≤ K * (f (t - s) * (c - u s)) + E (t - s) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with s hs
    have hs' : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
    obtain ⟨h4, h5⟩ := abs_le.1 (hh s)
    rcases lt_or_gt_of_ne hs' with hv | hv
    · have a1 : t - s ∉ Ioc 0 η := fun h => absurd h.1 (not_lt.2 hv.le)
      have a2 : t - s ∉ Ioi ℓ₁ := fun h => absurd (hℓ₁0.trans h) (not_lt.2 hv.le)
      have a3 : t - s ∉ Ioi ℓ₂ := fun h => absurd (hℓ₂0.trans_lt h) (not_lt.2 hv.le)
      simp only [hE, indicator_of_notMem a1, indicator_of_notMem a2, indicator_of_notMem a3, L.P_neg _ hv, L.f_neg _ hv]
      simp
    have hP0 := L.P_nonneg (t - s)
    have hf0 := L.f_nonneg (t - s)
    have b1 : 0 ≤ M' * (Ioc 0 η).indicator (fun _ => (1 : ℝ)) (t - s) :=
      mul_nonneg hM'0.le (indicator_nonneg (fun _ _ => zero_le_one) _)
    have b2 : 0 ≤ M' * (Ioi ℓ₁).indicator P (t - s) := mul_nonneg hM'0.le (indicator_nonneg (fun v _ => L.P_nonneg v) _)
    have b3 : 0 ≤ M' * K * (Ioi ℓ₂).indicator f (t - s) :=
      mul_nonneg (by positivity) (indicator_nonneg (fun v _ => L.f_nonneg v) _)
    have b4 : P (t - s) * (c - u s) ≤ P (t - s) * M' := mul_le_mul_of_nonneg_left h5 hP0
    -- the values of `f`
    have b5 : 0 ≤ K * (f (t - s) * (c - u s)) + M' * K * (Ioi ℓ₂).indicator f (t - s) := by
      rcases le_or_gt (t - s) ℓ₂ with h | h
      · have h6 := ht₀ s (by linarith)
        exact add_nonneg (mul_nonneg hK0.le (mul_nonneg hf0 (by linarith))) b3
      · rw [indicator_of_mem (show t - s ∈ Ioi ℓ₂ from h)]
        have h6 := mul_nonneg (mul_nonneg hK0.le hf0) (show 0 ≤ (c - u s) + M' by linarith)
        linarith
    simp only [hE]
    rcases le_or_gt (t - s) η with h | h
    · have h6 := mul_le_mul_of_nonneg_right (L.P_le_one (t - s)) hM'0.le
      rw [indicator_of_mem (show t - s ∈ Ioc 0 η from ⟨hv, h⟩)]
      linarith
    · rcases le_or_gt (t - s) ℓ₁ with h' | h'
      · have h6 := ht₀ s (by linarith)
        have h7 := mul_le_mul_of_nonneg_right (hK (t - s) ⟨h.le, h'⟩) (show 0 ≤ c - u s by linarith)
        linarith
      · rw [indicator_of_mem (show t - s ∈ Ioi ℓ₁ from h')]
        linarith
  have h4 := integral_mono_ae hiP ((hif.const_mul K).add (hEi.comp_sub_left t)) hpt
  have h5 := integral_add (hif.const_mul K) (hEi.comp_sub_left t)
  simp only [Pi.add_apply] at h4 h5
  have ec : ∀ {q : ℝ → ℝ}, Integrable q → ∫ s, q (t - s) * (c - u s) = c * (∫ v, q v) - conv q u t := fun {q} hq => by
    have h6 := conv_sub (x := fun _ => c) (y := u) (M := |c| + M) hq measurable_const hu (fun _ => by linarith)
      (fun s => (hM s).trans (by linarith [abs_nonneg c])) t
    have h7 : conv q (fun _ => c) t = c * ∫ v, q v := by rw [conv, integral_mul_const, integral_kernel, mul_comm]
    rw [h7] at h6
    exact h6
  rw [h5, integral_const_mul, ec L.P_int, ec L.f_int, L.P_integral, L.f_integral, integral_kernel E t] at h4
  have h6 : K * (c * 1 - conv f u t) ≤ K * (3 * ε) := mul_le_mul_of_nonneg_left (by linarith [ht2.1]) hK0.le
  have h7 : T * U ≤ c * T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hT.le
  linarith [ht3.2]

/-- **Renewal.** If `u` is asymptotically the mean of its own past, weighted with the density of the time of protection, and the
protected fraction converges, then `u` converges. -/
theorem renewal (L : Law f P T C κ) {u : ℝ → ℝ} {ℓ : ℝ} (hu : Measurable u) (hM : ∀ s, |u s| ≤ M)
    (h1 : Tendsto (fun t => u t - conv f u t) atTop (𝓝 0)) (h2 : Tendsto (conv P u) atTop (𝓝 ℓ)) :
    Tendsto u atTop (𝓝 (ℓ / T)) := by
  have hM' : ∀ s, |-u s| ≤ M := fun s => by rw [abs_neg]; exact hM s
  have h3 := renewal_le L hu hM h1 h2
  have h4 := renewal_le L (u := fun s => -u s) (ℓ := -ℓ) hu.neg hM'
    ((neg_zero (G := ℝ) ▸ h1.neg).congr fun t => by rw [conv_neg]; ring) (h2.neg.congr fun t => (conv_neg P u t).symm)
  have hb1 : ∀ {w : ℝ → ℝ}, (∀ s, |w s| ≤ M) → IsBoundedUnder (· ≤ ·) atTop w := fun h =>
    isBoundedUnder_of ⟨M, fun s => (abs_le.1 (h s)).2⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    have h5 := eventually_lt_of_limsup_lt (show limsup (fun s => -u s) atTop < -a by
      refine h4.trans_lt ?_; rw [neg_div]; linarith) (hb1 hM')
    filter_upwards [h5] with t ht using by linarith
  · intro a ha
    exact eventually_lt_of_limsup_lt (h3.trans_lt ha) (hb1 hM)

/-! ## The infection reaches everybody's past -/

namespace Regular

/-- At positive times somebody is susceptible. -/
theorem S_pos (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) {t : ℝ} (ht : 0 < t) : 0 < S t := by
  refine lt_of_le_of_ne (R.S_nonneg t ht.le) fun h0 => ?_
  have hS : ∀ s ∈ Icc 0 t, S s = 0 := fun s hs => by
    have h1 := R.S_back L H hs.1 hs.2
    rw [← h0, zero_mul] at h1
    exact le_antisymm h1 (R.S_nonneg s hs.1)
  have i0 := conv_integrable L.P_int R.j_meas.aestronglyMeasurable R.j_abs 0
  have i1 := conv_integrable L.P_int R.j_meas.aestronglyMeasurable R.j_abs t
  have h1 : ∫ s, (P (0 - s) * j s - P (t - s) * j s) = 0 := by
    rw [integral_sub i0 i1]
    have e0 := R.S_eq 0
    have e1 := R.S_eq t
    rw [hS 0 ⟨le_rfl, ht.le⟩] at e0
    rw [hS t ⟨ht.le, le_rfl⟩] at e1
    simp only [conv] at e0 e1
    linarith
  have h2 : ∀ s, 0 ≤ P (0 - s) * j s - P (t - s) * j s := fun s => by
    rcases le_or_gt s 0 with hs | hs
    · have := mul_le_mul_of_nonneg_right (L.P_anti (show 0 ≤ 0 - s by linarith) (show 0 - s ≤ t - s by linarith)) (R.j_nonneg s)
      linarith
    · rcases le_or_gt s t with hs' | hs'
      · rw [R.j_eq s hs.le, hS s ⟨hs.le, hs'⟩]; simp
      · rw [L.P_neg (0 - s) (by linarith), L.P_neg (t - s) (by linarith)]; simp
  have h3 := (integral_eq_zero_iff_of_nonneg h2 (i0.sub i1)).1 h1
  have h4 : conv P j 0 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3] with s hs
    simp only [Pi.zero_apply] at hs ⊢
    rcases le_or_gt s 0 with hs0 | hs0
    · have h5 : 0 < P (0 - s) - P (t - s) := by
        rw [L.P_sub (by linarith) (by linarith)]
        exact intervalIntegral.intervalIntegral_pos_of_pos_on L.f_int.intervalIntegrable
          (fun w hw => L.f_pos w (by linarith [hw.1])) (by linarith)
      have h6 : j s = 0 := (mul_eq_zero.1 (show (P (0 - s) - P (t - s)) * j s = 0 by linarith)).resolve_left h5.ne'
      rw [h6, mul_zero]
    · rw [L.P_neg (0 - s) (by linarith), zero_mul]
  have h5 := R.S_eq 0
  rw [hS 0 ⟨le_rfl, ht.le⟩, h4] at h5
  norm_num at h5

/-- If the force of infection is positive at one positive time, it is positive from some time on, and it cannot decay faster than
exponentially. -/
theorem state (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) (hg : 0 < ∫ u, g u) {p : ℝ} (hp : 0 < p)
    (hFp : 0 < F p) : ∃ a ≥ 0, ∃ s₀ > 0, ∃ C₁ C₂ : ℝ, ∀ t, a ≤ t → s₀ ≤ S t ∧ 0 < F t ∧ -Real.log (j t) ≤ C₁ + C₂ * t := by
  obtain ⟨τ, -, s₁, hs₁, hS₁⟩ := R.exists_S_lower L H
  obtain ⟨s₀, hs₀, hS₀⟩ : ∃ s₀ > 0, ∀ t, p / 2 ≤ t → s₀ ≤ S t := by
    obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left (p / 2) τ))
      (R.S_uc L).continuous.continuousOn
    refine ⟨min s₁ (S q), lt_min hs₁ (R.S_pos L H (by linarith [hq.1])), fun t ht => ?_⟩
    rcases le_or_gt t (max (p / 2) τ) with h | h
    · exact (min_le_right _ _).trans (hmin ⟨ht, h⟩)
    · exact (min_le_left _ _).trans (hS₁ t ((le_max_right _ _).trans h.le))
  have hF0 := R.F_nonneg H
  have hFc := (R.F_uc H).continuous
  have hFb : ∀ t, F t ≤ M * ∫ u, g u := fun t => by
    rw [R.F_eq t]; exact (le_abs_self _).trans (abs_conv_le H.integrable H.nonneg R.j_abs t)
  obtain ⟨t₁, ht₁, C₁, C₂, hlog⟩ := spread H.integrable H.neg H.nonneg H.le hg hs₀ hFc hF0 hFb (τ := p / 2) (p := p)
    (fun t ht => by
      have h1 : ∫ s in p / 2..t, g (t - s) * j s ≤ F t := by
        rw [conv_eq H.neg j ht, R.F_eq t]
        exact conv_mono H.integrable H.nonneg (R.j_meas.indicator measurableSet_Ioi) R.j_meas (fun s => by
          rw [abs_of_nonneg (indicator_nonneg (fun s _ => R.j_nonneg s) s)]
          exact (indicator_le_self' (fun s _ => R.j_nonneg s) s).trans (R.j_le s)) R.j_abs
          (fun s => indicator_le_self' (fun s _ => R.j_nonneg s) s) t
      refine le_trans ?_ h1
      rw [← intervalIntegral.integral_const_mul]
      have i1 := (conv_integrable H.integrable hFc.aestronglyMeasurable (M := M * ∫ u, g u) (fun s => by
        rw [abs_of_nonneg (hF0 s)]; exact hFb s) t).const_mul s₀
      refine intervalIntegral.integral_mono_on ht i1.intervalIntegrable
        (conv_integrable H.integrable R.j_meas.aestronglyMeasurable R.j_abs t).intervalIntegrable fun s hs => ?_
      have hs0 : 0 ≤ s := by linarith [hs.1]
      rw [R.j_eq s hs0]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hS₀ s hs.1) (hF0 s)) (H.nonneg (t - s))
      linarith) (by linarith) hFp
  refine ⟨t₁, by linarith, s₀, hs₀, -Real.log s₀ + C₁, C₂, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hlog t ht
  have h3 := hS₀ t (by linarith)
  refine ⟨h3, h1, ?_⟩
  rw [R.j_eq t (by linarith), Real.log_mul (hs₀.trans_le h3).ne' h1.ne']
  linarith [Real.log_le_log hs₀ h3]

/-- If the susceptible fraction converges, so does the force of infection. -/
theorem F_tendsto (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : Tendsto S atTop (𝓝 ρ)) : Tendsto F atTop (𝓝 ((1 - ρ) / T / ρ)) := by
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  set v := virtual 0 0 j with hv
  have hvj : ∀ t, 0 < t → v t = j t := fun t ht => virtual_of_lt ht
  have hdiff : Tendsto (fun t => (1 - conv P v t) - S t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => C * (M + 0) / κ * Real.exp (-(κ * (t - 0)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t => κ * (t - 0)) atTop atTop := by simpa using tendsto_id.const_mul_atTop L.κ_pos
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (C * (M + 0) / κ)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht using R.v_close L h0 ht
  have hS₁ : Tendsto (fun t => 1 - conv P v t) atTop (𝓝 ρ) := by simpa using hdiff.add hS
  have hSF : Tendsto (fun t => (ρ - S t) * F t) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t => ρ - S t) atTop (𝓝 0) := by simpa using hS.const_sub ρ
    refine h3.zero_mul_isBoundedUnder_le ⟨B, ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp, Real.norm_eq_abs]
    rw [abs_of_nonneg (R.F_nonneg H t)]; exact R.F_le L H ht
  have hr := conv_uc L.f_int (R.v_meas (a := 0) (j₀ := 0)) (R.v_abs h0)
  have h1 : Tendsto (fun t => conv f v t - ρ * F t) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv (f := fun t => 1 - conv P v t) (fun b hb => R.v_deriv L h0 hb) hS₁
      (hr.sub ((Real.uniformContinuous_const_mul (x := ρ)).comp (R.F_uc H))) (hSF.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [R.j_eq t ht]; ring
  have h2 : Tendsto (fun t => v t - conv f v t) atTop (𝓝 0) := by
    have h3 := (h1.add hSF).neg
    rw [add_zero, neg_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hvj t ht, R.j_eq t ht.le]; ring
  have h3 : Tendsto (conv P v) atTop (𝓝 (1 - ρ)) := (hS₁.const_sub 1).congr fun t => by ring
  have h4 := renewal L (R.v_meas (a := 0) (j₀ := 0)) (R.v_abs h0) h2 h3
  refine (h4.div hS hρ.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0, hS.eventually (lt_mem_nhds hρ)] with t ht hSt
  change v t / S t = F t
  rw [hvj t ht, R.j_eq t ht.le]
  field_simp

end Regular

end SIRS.GammaProtection
