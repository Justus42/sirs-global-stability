module

public import SIRS.GammaProtection.Law
public import SIRS.InfectionAge.Existence

@[expose] public section

/-!
# Every past has a regular course

`Regular P g j S F B M`: `j` is the number of infections per unit of time at all times, before and after time `0`; `S` and `F` are
the susceptible fraction and the force of infection that belong to it. `exists_regular` constructs it for every past.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.GammaProtection

open SIRS.AgeStructure SIRS.InfectionAge

/-- A course together with its past. `g` is the infectivity, `P` the probability of being still protected. -/
structure Regular (P g j S F : ℝ → ℝ) (B M : ℝ) : Prop where
  j_meas : Measurable j
  j_nonneg : ∀ s, 0 ≤ j s
  j_le : ∀ s, j s ≤ M
  S_eq : ∀ t, S t = 1 - conv P j t
  F_eq : ∀ t, F t = conv g j t
  j_eq : ∀ t, 0 ≤ t → j t = S t * F t
  S_nonneg : ∀ t, 0 ≤ t → 0 ≤ S t
  B_nonneg : 0 ≤ B
  g_le : ∀ u, g u ≤ B * P u

variable {f P g : ℝ → ℝ} {T C κ C' B : ℝ}

theorem conv_le_mul (L : Law f P T C κ) (H : Decays g C' κ) (hg : ∀ u, g u ≤ B * P u) {x : ℝ → ℝ} {M : ℝ}
    (hx : Measurable x) (h0 : ∀ s, 0 ≤ x s) (hM : ∀ s, |x s| ≤ M) (t : ℝ) : conv g x t ≤ B * conv P x t := by
  rw [conv, conv, ← integral_const_mul]
  refine integral_mono (conv_integrable H.integrable hx.aestronglyMeasurable hM t)
    ((conv_integrable L.P_int hx.aestronglyMeasurable hM t).const_mul B) fun s => ?_
  have := mul_le_mul_of_nonneg_right (hg (t - s)) (h0 s)
  simp only
  linarith

/-- If nobody was infected between `s` and `t`, the protected fraction did not grow. -/
theorem conv_P_anti (L : Law f P T C κ) {x : ℝ → ℝ} {M s t : ℝ} (hx : Measurable x) (h0 : ∀ s, 0 ≤ x s)
    (hM : ∀ s, |x s| ≤ M) (hst : s ≤ t) (hz : ∀ q ∈ Ioc s t, x q = 0) : conv P x t ≤ conv P x s := by
  refine integral_mono (conv_integrable L.P_int hx.aestronglyMeasurable hM t)
    (conv_integrable L.P_int hx.aestronglyMeasurable hM s) fun q => ?_
  rcases le_or_gt q s with h | h
  · exact mul_le_mul_of_nonneg_right (L.P_anti (by linarith) (by linarith)) (h0 q)
  · rcases le_or_gt q t with h' | h'
    · simp [hz q ⟨h, h'⟩]
    · simp [L.P_neg (t - q) (by linarith), L.P_neg (s - q) (by linarith)]

theorem exists_regular (L : Law f P T C κ) (H : Decays g C' κ) (hB : 0 ≤ B) (hg : ∀ u, g u ≤ B * P u) {J₀ : ℝ → ℝ}
    {D : ℝ} (hm : Measurable J₀) (h0 : ∀ u < 0, 0 ≤ J₀ u) (hD : ∀ u < 0, J₀ u ≤ D)
    (h1 : ∫ u in Iio 0, P (-u) * J₀ u ≤ 1) :
    ∃ j S F : ℝ → ℝ, Regular P g j S F B (max D B) ∧ ∀ u < 0, j u = J₀ u := by
  set M := max D B with hMd
  have hM0 : 0 ≤ M := hB.trans (le_max_right _ _)
  let X : (ℝ → ℝ) → ℝ → ℝ := fun J s => if s < 0 then J₀ s else |J s|
  have hXm : ∀ {J : ℝ → ℝ}, Measurable J → Measurable (X J) := fun hJ =>
    Measurable.ite measurableSet_Iio hm hJ.abs
  have hX0 : ∀ J s, 0 ≤ X J s := fun J s => by
    simp only [X]; split_ifs with h
    · exact h0 s h
    · exact abs_nonneg _
  have hXM : ∀ {J : ℝ → ℝ}, (∀ t, ‖J t‖ ≤ B) → ∀ s, |X J s| ≤ M := fun {J} hb s => by
    rw [abs_of_nonneg (hX0 J s)]
    simp only [X]; split_ifs with h
    · exact (hD s h).trans (le_max_left _ _)
    · exact (hb s).trans (le_max_right _ _)
  let Ψ : (ℝ → ℝ) → ℝ → ℝ := fun J t => clip 1 (1 - conv P (X J) t) * conv g (X J) t
  have hZ0 : ∀ J t, 0 ≤ conv P (X J) t := fun J t => conv_nonneg L.P_nonneg (hX0 J) t
  have hF0 : ∀ J t, 0 ≤ conv g (X J) t := fun J t => conv_nonneg H.nonneg (hX0 J) t
  have hFle : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ B) → ∀ t, conv g (X J) t ≤ B * conv P (X J) t :=
    fun hJ hb t => conv_le_mul L H hg (hXm hJ) (hX0 _) (hXM hb) t
  have hclip : Continuous (clip 1) := by unfold clip; fun_prop
  -- the difference of two courses
  have hdiff : ∀ {q : ℝ → ℝ} {K : ℝ}, Integrable q → (∀ u, 0 ≤ q u) → (∀ u < 0, q u = 0) → (∀ u, q u ≤ K) →
      ∀ {J J' : ℝ → ℝ}, Measurable J → Measurable J' → (∀ t, ‖J t‖ ≤ B) → (∀ t, ‖J' t‖ ≤ B) → ∀ t, 0 ≤ t →
        |conv q (X J) t - conv q (X J') t| ≤ K * ∫ s in 0..t, ‖J s - J' s‖ := by
    intro q K hq hq0 hqn hqK J J' hJ hJ' hb hb' t ht
    have hi : IntervalIntegrable (fun s => ‖J s - J' s‖) volume 0 t :=
      (intervalIntegrable_of_bounded (hJ.sub hJ') ht (M := B + B) fun s _ =>
        (norm_sub_le _ _).trans (add_le_add (hb s) (hb' s))).norm
    rw [← conv_sub hq (hXm hJ) (hXm hJ') (hXM hb) (hXM hb'), intervalIntegral.integral_of_le ht,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
    refine norm_integral_le_of_norm_le (f := fun s => q (t - s) * (X J s - X J' s))
      ((integrable_indicator_iff measurableSet_Ioc).2
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hi).const_mul K)) ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs0
    have hs0' : s ≠ 0 := hs0
    by_cases hs : s ∈ Ioc 0 t
    · rw [indicator_of_mem hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 _)]
      refine mul_le_mul (hqK _) ?_ (abs_nonneg _) ((hq0 0).trans (hqK 0))
      simp only [X, ite_eq_right (not_lt.2 hs.1.le)]
      exact abs_abs_sub_abs_le_abs_sub _ _
    · rw [indicator_of_notMem hs]
      rcases lt_or_gt_of_ne hs0' with h | h
      · simp [X, h]
      · have h3 : t < s := by
          by_contra! h4
          exact hs ⟨h, h4⟩
        simp [hqn (t - s) (by linarith)]
  have hTP := L.T_pos
  have hC' := H.C_nonneg
  have hFM : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ B) → ∀ t, |conv g (X J) t| ≤ B * (M * T) :=
    fun {J} hJ hb t => by
      rw [abs_of_nonneg (hF0 J t)]
      refine (hFle hJ hb t).trans (mul_le_mul_of_nonneg_left ?_ hB)
      have := abs_conv_le L.P_int L.P_nonneg (hXM hb) t
      rw [L.P_integral] at this
      exact (le_abs_self _).trans this
  obtain ⟨J, hJ, hb, hfix⟩ := exists_volterra (E := ℝ) (Ψ := Ψ) (M := B) (L := B * (M * T) * 1 + C') (by positivity)
    (fun J hJ hb => (hclip.comp (continuous_const.sub (conv_uc L.P_int (hXm hJ) (hXM hb)).continuous)).measurable.mul
      (conv_uc H.integrable (hXm hJ) (hXM hb)).continuous.measurable)
    (fun J hJ hb t => by
      have h4 := clip_mem zero_le_one (1 - conv P (X J) t)
      rw [Real.norm_of_nonneg (mul_nonneg h4.1 (hF0 J t))]
      rcases le_or_gt 1 (conv P (X J) t) with h | h
      · rw [clip_neg (by linarith), zero_mul]; exact hB
      · refine (mul_le_of_le_one_left (hF0 J t) h4.2).trans ((hFle hJ hb t).trans ?_)
        exact mul_le_of_le_one_right hB h.le)
    (fun J J' hJ hJ' hb hb' t ht => by
      have h5 := clip_mem zero_le_one (1 - conv P (X J') t)
      refine (abs_mul_sub_mul_le (M := B * (M * T)) (hFM hJ hb t) (by rw [abs_of_nonneg h5.1]; exact h5.2)).trans ?_
      have h6 := (clip_lip 1 (1 - conv P (X J) t) (1 - conv P (X J') t)).trans (le_of_eq
        (show _ = |conv P (X J) t - conv P (X J') t| by rw [sub_sub_sub_cancel_left, abs_sub_comm]))
      have h7 := hdiff L.P_int L.P_nonneg L.P_neg L.P_le_one hJ hJ' hb hb' t ht
      have h8 := hdiff H.integrable H.nonneg H.neg H.le hJ hJ' hb hb' t ht
      have h9 := mul_le_mul_of_nonneg_left (h6.trans h7) (show 0 ≤ B * (M * T) by positivity)
      calc _ ≤ B * (M * T) * (1 * ∫ s in 0..t, ‖J s - J' s‖) + C' * ∫ s in 0..t, ‖J s - J' s‖ := add_le_add h9 h8
        _ = _ := by ring) hB
  have hJ0 : ∀ t, 0 ≤ t → 0 ≤ J t := fun t ht => by
    rw [hfix t ht]; exact mul_nonneg (clip_mem zero_le_one _).1 (hF0 J t)
  have hXJ : ∀ t, 0 ≤ t → X J t = J t := fun t ht => by
    simp only [X, ite_eq_right (not_lt.2 ht)]; exact abs_of_nonneg (hJ0 t ht)
  have hSc : Continuous fun t => 1 - conv P (X J) t :=
    continuous_const.sub (conv_uc L.P_int (hXm hJ) (hXM hb)).continuous
  -- nobody is protected twice
  have hS : ∀ t, 0 ≤ t → 0 ≤ 1 - conv P (X J) t := fun t ht => by
    by_contra! hneg
    have hstart : 0 ≤ 1 - conv P (X J) 0 := by
      have e : conv P (X J) 0 = ∫ u in Iio 0, P (-u) * J₀ u := by
        rw [← integral_indicator measurableSet_Iio, conv]
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs0
        rcases lt_or_gt_of_ne (show s ≠ 0 from hs0) with h | h
        · rw [indicator_of_mem (show s ∈ Iio 0 from h)]; simp [X, h]
        · rw [indicator_of_notMem (show s ∉ Iio 0 from not_lt.2 h.le), L.P_neg (0 - s) (by linarith), zero_mul]
      rw [e]; linarith
    obtain ⟨x, hx, hx0, hlt⟩ := exists_last (f := fun t => -(1 - conv P (X J) t)) ht hSc.neg.continuousOn (c := 0)
      (by simpa using hstart) (by simpa using hneg)
    have h2 := conv_P_anti L (hXm hJ) (hX0 J) (hXM hb) hx.2.le (t := t) fun q hq => by
      have hq0 : 0 ≤ q := hx.1.trans hq.1.le
      have h3 := hlt q hq
      rw [hXJ q hq0, hfix q hq0]
      simp only [Ψ]
      rw [clip_neg (by linarith), zero_mul]
    linarith
  refine ⟨X J, fun t => 1 - conv P (X J) t, conv g (X J), ⟨hXm hJ, hX0 J, fun s => (le_abs_self _).trans (hXM hb s),
    fun _ => rfl, fun _ => rfl, fun t ht => ?_, hS, hB, hg⟩, fun u hu => by simp [X, hu]⟩
  rw [hXJ t ht, hfix t ht]
  simp only [Ψ]
  rw [clip_eq (hS t ht) (by linarith [hZ0 J t])]

namespace Regular

variable {j S F : ℝ → ℝ} {M : ℝ}

theorem j_abs (R : Regular P g j S F B M) (s : ℝ) : |j s| ≤ M := by
  rw [abs_of_nonneg (R.j_nonneg s)]; exact R.j_le s

theorem M_nonneg (R : Regular P g j S F B M) : 0 ≤ M := (R.j_nonneg 0).trans (R.j_le 0)

theorem S_uc (R : Regular P g j S F B M) (L : Law f P T C κ) : UniformContinuous S := by
  rw [show S = fun t => 1 - conv P j t from funext R.S_eq]
  exact uniformContinuous_const.sub (conv_uc L.P_int R.j_meas R.j_abs)

theorem F_uc (R : Regular P g j S F B M) (H : Decays g C' κ) : UniformContinuous F := by
  rw [show F = conv g j from funext R.F_eq]
  exact conv_uc H.integrable R.j_meas R.j_abs

theorem S_le_one (R : Regular P g j S F B M) (L : Law f P T C κ) (t : ℝ) : S t ≤ 1 := by
  rw [R.S_eq t]; linarith [conv_nonneg L.P_nonneg R.j_nonneg t]

theorem F_nonneg (R : Regular P g j S F B M) (H : Decays g C' κ) (t : ℝ) : 0 ≤ F t := by
  rw [R.F_eq t]; exact conv_nonneg H.nonneg R.j_nonneg t

theorem F_le (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) {t : ℝ} (ht : 0 ≤ t) : F t ≤ B := by
  rw [R.F_eq t]
  refine (conv_le_mul L H R.g_le R.j_meas R.j_nonneg R.j_abs t).trans (mul_le_of_le_one_right R.B_nonneg ?_)
  linarith [R.S_eq t, R.S_nonneg t ht]

theorem j_le_S (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) {t : ℝ} (ht : 0 ≤ t) :
    j t ≤ B * S t := by
  rw [R.j_eq t ht, mul_comm]
  exact mul_le_mul_of_nonneg_right (R.F_le L H ht) (R.S_nonneg t ht)

/-- The susceptible fraction cannot fall faster than by new infections. -/
theorem S_drop (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S s ≤ S t + ∫ q in s..t, B * S q := by
  have hSi : IntervalIntegrable (fun q => B * S q) volume s t :=
    ((R.S_uc L).continuous.const_mul B).intervalIntegrable _ _
  have h1 : conv P j t ≤ conv P j s + ∫ q in s..t, B * S q := by
    rw [intervalIntegral.integral_of_le hst, ← integral_indicator measurableSet_Ioc, conv, conv,
      ← integral_add (conv_integrable L.P_int R.j_meas.aestronglyMeasurable R.j_abs s)
        ((integrable_indicator_iff measurableSet_Ioc).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hSi))]
    refine integral_mono (conv_integrable L.P_int R.j_meas.aestronglyMeasurable R.j_abs t)
      ((conv_integrable L.P_int R.j_meas.aestronglyMeasurable R.j_abs s).add
        ((integrable_indicator_iff measurableSet_Ioc).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hSi)))
      fun q => ?_
    simp only
    rcases le_or_gt q s with h | h
    · rw [indicator_of_notMem (show q ∉ Ioc s t from fun h' => absurd h'.1 (not_lt.2 h)), add_zero]
      exact mul_le_mul_of_nonneg_right (L.P_anti (by linarith) (by linarith)) (R.j_nonneg q)
    · rcases le_or_gt q t with h' | h'
      · rw [indicator_of_mem (show q ∈ Ioc s t from ⟨h, h'⟩), L.P_neg (s - q) (by linarith), zero_mul, zero_add]
        exact (mul_le_of_le_one_left (R.j_nonneg q) (L.P_le_one _)).trans (R.j_le_S L H (hs.trans h.le))
      · rw [indicator_of_notMem (show q ∉ Ioc s t from fun h'' => absurd h''.2 (not_le.2 h')),
          L.P_neg (t - q) (by linarith), L.P_neg (s - q) (by linarith)]
        simp
  linarith [R.S_eq s, R.S_eq t]

/-- Backwards in time the susceptible fraction grows at most exponentially. -/
theorem S_back (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S s ≤ S t * Real.exp (B * (t - s)) := by
  have hc : Continuous fun q => B * S q := (R.S_uc L).continuous.const_mul B
  have h1 : ∀ q, HasDerivAt (fun q => S t + ∫ v in q..t, B * S v) (-(B * S q)) q := fun q => by
    have := (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable q t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (S t)
    exact this
  have h2 : ∀ q, HasDerivAt (fun q => (S t + ∫ v in q..t, B * S v) * Real.exp (B * q))
      (B * Real.exp (B * q) * ((S t + ∫ v in q..t, B * S v) - S q)) q := fun q => by
    refine ((h1 q).mul ((hasDerivAt_id q).const_mul B).exp).congr_deriv ?_
    simp only [id]; ring
  have h3 : MonotoneOn (fun q => (S t + ∫ v in q..t, B * S v) * Real.exp (B * q)) (Icc s t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s t) (fun q _ => (h2 q).continuousAt.continuousWithinAt)
      (fun q _ => (h2 q).differentiableAt.differentiableWithinAt) fun q hq => by
        rw [interior_Icc] at hq
        rw [(h2 q).deriv]
        exact mul_nonneg (mul_nonneg R.B_nonneg (Real.exp_pos _).le)
          (sub_nonneg.2 (R.S_drop L H (hs.trans hq.1.le) hq.2.le))
  have h4 := h3 (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  simp only [intervalIntegral.integral_same, add_zero] at h4
  have h5 := (mul_le_mul_of_nonneg_right (R.S_drop L H hs hst) (Real.exp_pos (B * s)).le).trans h4
  have e : Real.exp (B * t) = Real.exp (B * (t - s)) * Real.exp (B * s) := by rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc] at h5
  exact le_of_mul_le_mul_right h5 (Real.exp_pos _)

/-- From some time on, the susceptible fraction has a positive lower bound. -/
theorem exists_S_lower (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) :
    ∃ τ > 0, ∃ s₀ > 0, ∀ t, τ ≤ t → s₀ ≤ S t := by
  have hM := R.M_nonneg
  have hB := R.B_nonneg
  have hT := L.T_pos
  have hC := L.decays.C_nonneg
  have hκ := L.κ_pos
  obtain ⟨ℓ, hℓ1, hℓ2⟩ : ∃ ℓ > 0, C * M / κ * Real.exp (-(κ * ℓ)) ≤ 1 / 4 := by
    have h1 : Tendsto (fun u => C * M / κ * Real.exp (-(κ * u))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul (C * M / κ)
      simpa using this
    obtain ⟨ℓ, h2, h3⟩ := ((h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨ℓ, h3, h2⟩
  set E := B * Real.exp (B * ℓ) * T with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨ℓ, hℓ1, 1 / (2 * (E + 1)), by positivity, fun t ht => ?_⟩
  by_contra! hlt
  have hS0 := R.S_nonneg t (by linarith)
  set x₁ : ℝ → ℝ := (Iic (t - ℓ)).indicator j with hx₁
  set x₂ : ℝ → ℝ := (Ioi (t - ℓ)).indicator j with hx₂
  have hj : ∀ s, j s = x₂ s + x₁ s := fun s => by
    rcases le_or_gt s (t - ℓ) with h | h
    · simp [hx₁, hx₂, h]
    · simp [hx₁, hx₂, h]
  have hb₁ : ∀ s, |x₁ s| ≤ M := fun s => by
    by_cases h : s ∈ Iic (t - ℓ)
    · rw [hx₁, indicator_of_mem h]; exact R.j_abs s
    · rw [hx₁, indicator_of_notMem h, abs_zero]; exact hM
  have hb₂ : ∀ s, |x₂ s| ≤ M := fun s => by
    by_cases h : s ∈ Ioi (t - ℓ)
    · rw [hx₂, indicator_of_mem h]; exact R.j_abs s
    · rw [hx₂, indicator_of_notMem h, abs_zero]; exact hM
  have h1 := L.decays.past_small (a := t - ℓ) (t := t) hb₁ (fun s hs => by
    rw [hx₁, indicator_of_notMem (show s ∉ Iic (t - ℓ) from not_le.2 hs)]) (by linarith)
  rw [show t - (t - ℓ) = ℓ by ring] at h1
  have h2 : conv P x₂ t ≤ E * S t := by
    rw [conv, hE]
    have h3 : ∫ s, P (t - s) * x₂ s ≤ ∫ s, P (t - s) * (B * (S t * Real.exp (B * ℓ))) := by
      refine integral_mono (conv_integrable L.P_int (R.j_meas.indicator measurableSet_Ioi).aestronglyMeasurable hb₂ t)
        ((L.P_int.comp_sub_left t).mul_const _) fun s => ?_
      rcases le_or_gt s t with hs | hs
      · refine mul_le_mul_of_nonneg_left ?_ (L.P_nonneg _)
        by_cases h : s ∈ Ioi (t - ℓ)
        · have h' : t - ℓ < s := h
          rw [hx₂, indicator_of_mem h]
          refine (R.j_le_S L H (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hB)
          refine (R.S_back L H (by linarith) hs).trans (mul_le_mul_of_nonneg_left ?_ hS0)
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hB)
        · rw [hx₂, indicator_of_notMem h]; positivity
      · simp [L.P_neg (t - s) (by linarith)]
    rw [integral_mul_const, integral_kernel, L.P_integral] at h3
    linarith
  have h3 : conv P j t = conv P x₂ t + conv P x₁ t := by
    conv_lhs => rw [show j = fun s => x₂ s + x₁ s from funext hj]
    exact conv_add L.P_int (R.j_meas.indicator measurableSet_Ioi) (R.j_meas.indicator measurableSet_Iic) hb₂ hb₁ t
  have h4 := R.S_eq t
  have h5 := (abs_le.1 h1).2
  rw [lt_div_iff₀ (by positivity)] at hlt
  nlinarith

end Regular

end SIRS.GammaProtection
