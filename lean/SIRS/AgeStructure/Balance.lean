module

public import SIRS.AgeStructure.Compare

@[expose] public section

/-!
# A pressure that reproduces itself

With separable mixing the pressure at age `a` is `J * b a` with one number `J`, and `(J, i)` belongs to an
equilibrium if `J = ∫ H * i`, where `H` is infectivity times population. If `g ≤ 2 * w`, there is at most one
such `J > 0` (`Setting.unique`), and there is one if and only if the threshold `∫ H * A` is above `1`
(`Setting.exists_balance`, `Setting.one_lt`). `A a` is the number of infected people of age `a` per unit of
pressure if everybody is susceptible.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- Rates `g`, `w`, a susceptibility `b` with a positive lower bound `ℓ`, and a weight `H`, for the ages
from `0` to `T`. -/
structure Setting (C T ℓ : ℝ) (g w b H : ℝ → ℝ) : Prop where
  T_pos : 0 < T
  ℓ_pos : 0 < ℓ
  hg : Rate C g
  hw : Rate C w
  hb : Rate C b
  low : ∀ t ∈ Ioo 0 T, ℓ ≤ b t
  H_int : IntervalIntegrable H volume 0 T
  H_nonneg : ∀ t ∈ Ioo 0 T, 0 ≤ H t
  H_pos : ∃ c ∈ Ico 0 T, ∀ t ∈ Ioo c T, 0 < H t

namespace Setting

variable {C T ℓ : ℝ} {g w b H : ℝ → ℝ}

theorem C_nonneg (S : Setting C T ℓ g w b H) : 0 ≤ C := (S.hg.nonneg 0).trans (S.hg.le 0)

theorem int_mul (S : Setting C T ℓ g w b H) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    IntervalIntegrable (fun t => H t * f t) volume 0 T :=
  S.H_int.mul_continuousOn (by rwa [uIcc_of_le S.T_pos.le])

/-- Integration against `H` preserves strict inequalities. -/
theorem integral_lt (S : Setting C T ℓ g w b H) {f₁ f₂ : ℝ → ℝ} (h1 : ContinuousOn f₁ (Icc 0 T))
    (h2 : ContinuousOn f₂ (Icc 0 T)) (h : ∀ t ∈ Ioo 0 T, f₁ t < f₂ t) :
    ∫ t in 0..T, H t * f₁ t < ∫ t in 0..T, H t * f₂ t := by
  obtain ⟨c, hc, hpos⟩ := S.H_pos
  rw [← sub_pos, ← intervalIntegral.integral_sub (S.int_mul h2) (S.int_mul h1)]
  have hi := (S.int_mul h2).sub (S.int_mul h1)
  have hsub : uIcc c T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hc.2.le, uIcc_of_le S.T_pos.le]; exact Icc_subset_Icc_left hc.1
  have hsub' : uIcc 0 c ⊆ uIcc 0 T := by
    rw [uIcc_of_le hc.1, uIcc_of_le S.T_pos.le]; exact Icc_subset_Icc_right hc.2.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hsub') (hi.mono_set hsub)]
  refine add_pos_of_nonneg_of_pos ?_ ?_
  · rw [intervalIntegral.integral_of_le hc.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
    have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hc.2⟩
    rw [← mul_sub]; exact mul_nonneg (S.H_nonneg t ht') (sub_pos.2 (h t ht')).le
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi.mono_set hsub) (fun t ht => ?_) hc.2
    rw [← mul_sub]
    exact mul_pos (hpos t ht) (sub_pos.2 (h t ⟨hc.1.trans_lt ht.1, ht.2⟩))

theorem integral_mono (S : Setting C T ℓ g w b H) {f₁ f₂ : ℝ → ℝ} (h1 : ContinuousOn f₁ (Icc 0 T))
    (h2 : ContinuousOn f₂ (Icc 0 T)) (h : ∀ t ∈ Ioo 0 T, f₁ t ≤ f₂ t) :
    ∫ t in 0..T, H t * f₁ t ≤ ∫ t in 0..T, H t * f₂ t := by
  rw [intervalIntegral.integral_of_le S.T_pos.le, intervalIntegral.integral_of_le S.T_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have c := fun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) =>
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le S.T_pos.le).1 (S.int_mul hf))
  exact setIntegral_mono_on (c h1) (c h2) measurableSet_Ioo fun t ht =>
    mul_le_mul_of_nonneg_left (h t ht) (S.H_nonneg t ht)

theorem rate (S : Setting C T ℓ g w b H) {J M : ℝ} (h0 : 0 ≤ J) (hJ : J ≤ M) (_h1 : 1 ≤ M) :
    Rate (C * M) (fun t => J * b t) :=
  ⟨S.hb.measurable.const_mul J, fun t => mul_nonneg h0 (S.hb.nonneg t), fun t => by
    rw [mul_comm]; exact mul_le_mul (S.hb.le t) hJ h0 S.C_nonneg⟩

theorem up (S : Setting C T ℓ g w b H) {f : ℝ → ℝ} (hf : Rate C f) {M : ℝ} (h1 : 1 ≤ M) : Rate (C * M) f :=
  ⟨hf.measurable, hf.nonneg, fun t => (hf.le t).trans (le_mul_of_one_le_right S.C_nonneg h1)⟩

/-- More pressure, but by the same factor less than proportionally more infected. -/
theorem lt_of_lt (S : Setting C T ℓ g w b H) (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t)
    {J J' : ℝ} (h0 : 0 < J) (hJ : J < J') {i r i' r' : ℝ → ℝ} (h : Cohort g w (fun t => J * b t) T i r)
    (h' : Cohort g w (fun t => J' * b t) T i' r') :
    J * ∫ t in 0..T, H t * i' t < J' * ∫ t in 0..T, H t * i t := by
  have hJ' := h0.trans hJ
  set M := max J' 1
  have h1 : 1 ≤ M := le_max_right _ _
  have hd : 0 < Real.log (J' / J) := Real.log_pos ((one_lt_div h0).2 hJ)
  have he : Real.exp (Real.log (J' / J)) = J' / J := Real.exp_log (div_pos hJ' h0)
  have e : (fun t => J * b t * Real.exp (Real.log (J' / J))) = fun t => J' * b t := by
    funext t; rw [he]; field_simp
  have key : ∀ t ∈ Ioo 0 T, i' t < J' / J * i t := fun t ht => by
    have := (compare (u := fun _ => Real.log (J' / J)) S.T_pos.le hd (mul_pos h0 S.ℓ_pos) (S.up S.hg h1)
      (S.up S.hw h1) (S.rate h0.le (hJ.le.trans (le_max_left _ _)) h1) measurable_const
      (fun _ => (abs_of_pos hd).le) hslow
      (ae_of_all _ fun t ht => mul_le_mul_of_nonneg_left (S.low t ht) h0.le) h (by rwa [e])
      ⟨ht.1, ht.2.le⟩).2
    rwa [he] at this
  have hi := h.dx.continuousOn S.T_pos.le
  have hi' := h'.dx.continuousOn S.T_pos.le
  have := S.integral_lt hi' (hi.const_mul (J' / J)) key
  have e2 : ∫ t in 0..T, H t * (J' / J * i t) = J' / J * ∫ t in 0..T, H t * i t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [e2, div_mul_eq_mul_div, lt_div_iff₀ h0] at this
  linarith

/-- **Uniqueness.** -/
theorem unique (S : Setting C T ℓ g w b H) (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t)
    {J J' : ℝ} (h0 : 0 < J) (h0' : 0 < J') {i r i' r' : ℝ → ℝ} (h : Cohort g w (fun t => J * b t) T i r)
    (h' : Cohort g w (fun t => J' * b t) T i' r') (e : ∫ t in 0..T, H t * i t = J)
    (e' : ∫ t in 0..T, H t * i' t = J') : J = J' := by
  rcases lt_trichotomy J J' with h1 | h1 | h1
  · have := S.lt_of_lt hslow h0 h1 h h'
    rw [e, e'] at this; linarith
  · exact h1
  · have := S.lt_of_lt hslow h0' h1 h' h
    rw [e, e'] at this; linarith

/-! ### The threshold -/

/-- `A` solves `A' = b - g * A`, `A 0 = 0`. -/
abbrev First (g w b : ℝ → ℝ) (T : ℝ) (A y : ℝ → ℝ) : Prop := Sys g w (fun _ => 0) b T A y

theorem first_nonneg (S : Setting C T ℓ g w b H) {A y : ℝ → ℝ} (h : First g w b T A y) {a : ℝ}
    (ha : a ∈ Icc 0 T) : 0 ≤ A a :=
  (h.dx.mono le_rfl ha.1 ha.2).nonneg_of_neg ha.1 (K := 0) (ae_of_all _ fun t _ hneg => by
    have := mul_nonneg (S.hg.nonneg t) (neg_nonneg.2 hneg.le)
    linarith [S.hb.nonneg t]) h.x_zero.ge

theorem le_first (S : Setting C T ℓ g w b H) {A y : ℝ → ℝ} (h : First g w b T A y) {J : ℝ} (h0 : 0 ≤ J)
    {i r : ℝ → ℝ} (hi : Cohort g w (fun t => J * b t) T i r) {a : ℝ} (ha : a ∈ Icc 0 T) :
    i a ≤ J * A a := by
  have h1 : (1 : ℝ) ≤ max J 1 := le_max_right _ _
  have := (((h.dx.const_mul J).sub hi.dx).mono le_rfl ha.1 ha.2).nonneg_of_neg ha.1 (K := 0)
    (ae_of_all _ fun t ht hneg => by
      obtain ⟨n1, n2, -⟩ := hi.shares_nonneg (S.up S.hg h1) (S.up S.hw h1)
        (S.rate h0 (le_max_left _ _) h1) ⟨ht.1.le, ht.2.le.trans ha.2⟩
      have n3 := mul_nonneg (S.hg.nonneg t) (neg_nonneg.2 hneg.le)
      have n4 := mul_nonneg (mul_nonneg h0 (S.hb.nonneg t)) (add_nonneg n1 n2)
      nlinarith) (by simp [h.x_zero, hi.x_zero])
  linarith

theorem first_le (S : Setting C T ℓ g w b H) {A y : ℝ → ℝ} (h : First g w b T A y) {J m : ℝ} (h0 : 0 ≤ J)
    {i r : ℝ → ℝ} (hi : Cohort g w (fun t => J * b t) T i r)
    (hm : ∀ t ∈ Icc 0 T, m ≤ 1 - i t - r t) {a : ℝ} (ha : a ∈ Icc 0 T) : m * J * A a ≤ i a := by
  have := ((hi.dx.sub (h.dx.const_mul (m * J))).mono le_rfl ha.1 ha.2).nonneg_of_neg ha.1 (K := 0)
    (ae_of_all _ fun t ht hneg => by
      have n1 := hm t ⟨ht.1.le, ht.2.le.trans ha.2⟩
      have n3 := mul_nonneg (S.hg.nonneg t) (neg_nonneg.2 hneg.le)
      have n4 := mul_nonneg (mul_nonneg h0 (S.hb.nonneg t)) (sub_nonneg.2 n1)
      nlinarith) (by simp [h.x_zero, hi.x_zero])
  linarith

/-- An equilibrium with infection needs a threshold above `1`. -/
theorem one_lt (S : Setting C T ℓ g w b H) (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t)
    {A y : ℝ → ℝ} (hA : First g w b T A y) {J : ℝ} (h0 : 0 < J) {i r : ℝ → ℝ}
    (h : Cohort g w (fun t => J * b t) T i r) (e : ∫ t in 0..T, H t * i t = J) :
    1 < ∫ t in 0..T, H t * A t := by
  have h1 : (1 : ℝ) ≤ max J 1 := le_max_right _ _
  obtain ⟨i', r', h'⟩ := exists_cohort S.T_pos.le (S.up S.hg h1) (S.up S.hw h1)
    (S.rate (J := J / 2) (by linarith) ((by linarith : J / 2 ≤ J).trans (le_max_left _ _)) h1)
  have h2 := S.lt_of_lt hslow (by linarith) (by linarith : J / 2 < J) h' h
  have h3 := S.integral_mono (h'.dx.continuousOn S.T_pos.le)
    ((hA.dx.continuousOn S.T_pos.le).const_mul (J / 2))
    fun t ht => S.le_first hA (by linarith) h' (Ioo_subset_Icc_self ht)
  have e2 : ∫ t in 0..T, H t * (J / 2 * A t) = J / 2 * ∫ t in 0..T, H t * A t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [e] at h2
  rw [e2] at h3
  have h4 := h2.trans_le (mul_le_mul_of_nonneg_left h3 h0.le)
  have h5 : J / 2 * J * 1 < J / 2 * J * ∫ t in 0..T, H t * A t := by linarith
  exact lt_of_mul_lt_mul_left h5 (by positivity)

/-- **Existence.** -/
theorem exists_balance (S : Setting C T ℓ g w b H) {A y : ℝ → ℝ} (hA : First g w b T A y)
    (hR : 1 < ∫ t in 0..T, H t * A t) :
    ∃ J i r, 0 < J ∧ Cohort g w (fun t => J * b t) T i r ∧ ∫ t in 0..T, H t * i t = J := by
  have hT := S.T_pos.le
  have hC := S.C_nonneg
  set N := ∫ t in 0..T, H t * 1 with hN
  have hN0 : 0 ≤ N := by
    have := S.integral_mono (f₁ := fun _ => 0) (f₂ := fun _ => 1) continuousOn_const continuousOn_const
      fun _ _ => zero_le_one
    simpa only [mul_zero, intervalIntegral.integral_zero] using this
  set M := N + 1 with hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hg := S.up S.hg hM1
  have hw := S.up S.hw hM1
  have hl : ∀ J ∈ Icc 0 M, Rate (C * M) (fun t => J * b t) := fun J hJ => S.rate hJ.1 hJ.2 hM1
  have hex : ∀ J, ∃ i r, J ∈ Icc 0 M → Cohort g w (fun t => J * b t) T i r := fun J => by
    by_cases hJ : J ∈ Icc 0 M
    · obtain ⟨i, r, h1⟩ := exists_cohort hT hg hw (hl J hJ); exact ⟨i, r, fun _ => h1⟩
    · exact ⟨0, 0, fun h => absurd h hJ⟩
  choose I R hI using hex
  have hIc : ∀ J ∈ Icc 0 M, ContinuousOn (I J) (Icc 0 T) := fun J hJ => (hI J hJ).dx.continuousOn hT
  set K := sysBound (C * M) T with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  -- the shares are Lipschitz in `J`
  have hclose : ∀ J ∈ Icc 0 M, ∀ J' ∈ Icc 0 M, ∀ t ∈ Icc 0 T,
      |I J' t - I J t| ≤ K * (C * |J' - J|) ∧ |R J' t - R J t| ≤ K * (C * |J' - J|) := by
    intro J hJ J' hJ' t ht
    refine (hI J hJ).close (hI J' hJ') hg hw (hl J hJ) (hl J' hJ') (by positivity) (ae_of_all _ fun t _ => ?_) ht
    rw [← sub_mul, abs_mul, abs_of_nonneg (S.hb.nonneg t), mul_comm]
    exact mul_le_mul_of_nonneg_right (S.hb.le t) (abs_nonneg _)
  set F : ℝ → ℝ := fun J => ∫ t in 0..T, H t * I J t with hF
  have hFc : ContinuousOn F (Icc 0 M) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K * C * N, by positivity⟩) fun J' hJ' J hJ => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, hF]
    change _ ≤ K * C * N * |J' - J|
    simp only
    rw [← intervalIntegral.integral_sub (S.int_mul (hIc J' hJ')) (S.int_mul (hIc J hJ))]
    have e : K * C * N * |J' - J| = ∫ t in 0..T, H t * (K * (C * |J' - J|)) := by
      rw [intervalIntegral.integral_mul_const, hN, intervalIntegral.integral_mul_const]; ring
    rw [e, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1
      (S.H_int.mul_const (K * (C * |J' - J|)))) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (S.H_nonneg t ht), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hclose J hJ J' hJ' t (Ioo_subset_Icc_self ht)).1 (S.H_nonneg t ht)
  -- above at the right end
  have hright : F M ≤ N := by
    have hMm : M ∈ Icc 0 M := ⟨hM0, le_rfl⟩
    refine S.integral_mono (hIc M hMm) continuousOn_const fun t ht => ?_
    obtain ⟨-, n2, n3⟩ := (hI M hMm).shares_nonneg hg hw (hl M hMm) (Ioo_subset_Icc_self ht)
    linarith
  -- below for small `J`
  set R₀ := ∫ t in 0..T, H t * A t
  set D := 2 * (K * C) with hD
  have hD0 : 0 ≤ D := by positivity
  set ε := min 1 ((R₀ - 1) / (2 * (D + 1) * R₀)) with hε
  have hRp : 0 < R₀ := by linarith
  have hε0 : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεM : ε ∈ Icc 0 M := ⟨hε0.le, hε1.trans hM1⟩
  have h0M : (0 : ℝ) ∈ Icc 0 M := ⟨le_rfl, hM0⟩
  have hzero : ∀ t ∈ Icc 0 T, I 0 t = 0 ∧ R 0 t = 0 := by
    have h1 : Cohort g w (fun t => 0 * b t) T (fun _ => 0) (fun _ => 0) :=
      ⟨rfl, rfl, (AEDeriv.const 0 0 T).congr_deriv fun t => by ring,
        (AEDeriv.const 0 0 T).congr_deriv fun t => by ring⟩
    exact fun t ht => h1.unique (hI 0 h0M) hg hw (hl 0 h0M) (hl 0 h0M) (ae_of_all _ fun _ _ => rfl) ht
  have hsus : ∀ t ∈ Icc 0 T, 1 - D * ε ≤ 1 - I ε t - R ε t := fun t ht => by
    obtain ⟨c1, c2⟩ := hclose 0 h0M ε hεM t ht
    rw [(hzero t ht).1, sub_zero, sub_zero, abs_of_pos hε0] at c1
    rw [(hzero t ht).2, sub_zero, sub_zero, abs_of_pos hε0] at c2
    rw [hD]; linarith [le_abs_self (I ε t), le_abs_self (R ε t)]
  have hleft : ε ≤ F ε := by
    have h1 := S.integral_mono ((hA.dx.continuousOn hT).const_mul ((1 - D * ε) * ε)) (hIc ε hεM)
      fun t ht => S.first_le hA hε0.le (hI ε hεM) hsus (Ioo_subset_Icc_self ht)
    have e2 : ∫ t in 0..T, H t * ((1 - D * ε) * ε * A t) = (1 - D * ε) * ε * R₀ := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
    rw [e2] at h1
    refine le_trans ?_ h1
    have h2 : ε * (2 * (D + 1) * R₀) ≤ R₀ - 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 : 1 ≤ (1 - D * ε) * R₀ := by nlinarith [mul_nonneg hε0.le hRp.le, mul_nonneg hD0 (mul_nonneg hε0.le hRp.le)]
    nlinarith
  obtain ⟨J, hJ, e⟩ := intermediate_value_Icc' hεM.2
    ((hFc.sub continuousOn_id).mono (Icc_subset_Icc_left hε0.le))
    (show (0 : ℝ) ∈ _ from ⟨sub_nonpos.2 (by simp only [id]; linarith), sub_nonneg.2 hleft⟩)
  have hJM : J ∈ Icc 0 M := ⟨hε0.le.trans hJ.1, hJ.2⟩
  exact ⟨J, I J, R J, hε0.trans_le hJ.1, hI J hJM, sub_eq_zero.1 e⟩

end Setting

end SIRS.AgeStructure
