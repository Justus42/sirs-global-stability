module

public import SIRS.ProtectionSpread.Sequence

@[expose] public section

/-!
# The equation of a small wave, solved with the implicit function theorem

A single unknown `x : W` carries everything. The coefficients at `1` and `-1` change the infectivity, the other ones are the
harmonics of the wave. The equation `wave a x = 0` has the solution `x = 0` for `a = 0`, and its derivative in `x` there is
multiplication of the coefficients by numbers that stay away from `0`.
-/

open Set Filter Topology
open scoped lp ENNReal ContDiff

namespace SIRS.ProtectionSpread

/-- The coefficient at `n` as a continuous linear map. -/
noncomputable def coord (n : ℤ) : W →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 n

lemma coord_apply (n : ℤ) (x : W) : coord n x = x n := rfl

/-- `0` at `1` and `-1`, `1` elsewhere. -/
noncomputable def off (n : ℤ) : ℂ := if n = 1 ∨ n = -1 then 0 else 1

lemma off_le (n : ℤ) : ‖off n‖ ≤ 1 := by unfold off; split_ifs <;> simp

/-- The coefficients of the cosine. -/
noncomputable def cosine : W := (1 / 2 : ℂ) • (e 1 + e (-1))

/-- The shape of the wave: the cosine and the harmonics in `x`. -/
noncomputable def shape (x : W) : W := cosine + mulOp off off_le x

/-- The coefficients of the kernels: `P` of the protection, `L` of the infectivity, `Rp` and `Rm` of the two complex functions
by which the infectivity is changed; `f` is the force of infection at the equilibrium. -/
structure Coeffs where
  P : ℤ → ℂ
  L : ℤ → ℂ
  Rp : ℤ → ℂ
  Rm : ℤ → ℂ
  f : ℝ
  C : ℝ
  P_le : ∀ n, ‖P n‖ ≤ C
  L_le : ∀ n, ‖L n‖ ≤ C
  Rp_le : ∀ n, ‖Rp n‖ ≤ C
  Rm_le : ∀ n, ‖Rm n‖ ≤ C
  P_conj : ∀ n, (starRingEnd ℂ) (P (-n)) = P n
  L_conj : ∀ n, (starRingEnd ℂ) (L (-n)) = L n
  Rp_conj : ∀ n, (starRingEnd ℂ) (Rp (-n)) = Rm n
  Rp_one : Rp 1 = 1
  Rp_neg_one : Rp (-1) = 0
  /-- There is a resonance at `1`. -/
  resonance : 1 + f * P 1 - L 1 = 0
  δ : ℝ
  δ_pos : 0 < δ
  /-- There is no other resonance. -/
  off_resonance : ∀ n, n ≠ 1 → n ≠ -1 → δ ≤ ‖1 + f * P n - L n‖

namespace Coeffs

variable (K : Coeffs)

lemma Rm_conj (n : ℤ) : (starRingEnd ℂ) (K.Rm (-n)) = K.Rp n := by
  rw [← K.Rp_conj, neg_neg, Complex.conj_conj]

lemma Rm_one : K.Rm 1 = 0 := by rw [← K.Rp_conj, K.Rp_neg_one, map_zero]
lemma Rm_neg_one : K.Rm (-1) = 1 := by rw [← K.Rp_conj, neg_neg, K.Rp_one, map_one]

/-- The coefficients of the infectivity changed by `x`, applied to `y`. -/
noncomputable def lamOp (x y : W) : W :=
  mulOp K.L K.L_le y + x 1 • mulOp K.Rp K.Rp_le y + x (-1) • mulOp K.Rm K.Rm_le y

/-- The left side of the equation of the wave with amplitude `a`, divided by `a`. -/
noncomputable def wave (q : ℂ × W) : W :=
  shape q.2 + (K.f : ℂ) • mulOp K.P K.P_le (shape q.2) - K.lamOp q.2 (shape q.2) +
    (q.1 * K.f) • conv (mulOp K.P K.P_le (shape q.2)) (K.lamOp q.2 (shape q.2))

lemma contDiff_shape : ContDiff ℂ 1 shape := by unfold shape; fun_prop

lemma contDiff_wave : ContDiff ℂ 1 K.wave := by
  have h1 : ContDiff ℂ 1 fun q : ℂ × W => shape q.2 := contDiff_shape.comp contDiff_snd
  have hc : ∀ n, ContDiff ℂ 1 fun q : ℂ × W => q.2 n := fun n => (coord n).contDiff.comp contDiff_snd
  have h2 : ContDiff ℂ 1 fun q : ℂ × W => K.lamOp q.2 (shape q.2) := by
    unfold lamOp
    exact (((ContinuousLinearMap.contDiff _).comp h1).add ((hc 1).smul ((ContinuousLinearMap.contDiff _).comp h1))).add
      ((hc (-1)).smul ((ContinuousLinearMap.contDiff _).comp h1))
  have h3 : ContDiff ℂ 1 fun q : ℂ × W => mulOp K.P K.P_le (shape q.2) := (ContinuousLinearMap.contDiff _).comp h1
  have h4 : ContDiff ℂ 1 fun q : ℂ × W => conv (mulOp K.P K.P_le (shape q.2)) := conv.contDiff.comp h3
  have h5 : ContDiff ℂ 1 fun q : ℂ × W => conv (mulOp K.P K.P_le (shape q.2)) (K.lamOp q.2 (shape q.2)) := h4.clm_apply h2
  have h6 : ContDiff ℂ 1 fun q : ℂ × W => q.1 * (K.f : ℂ) := contDiff_fst.mul contDiff_const
  have h7 : ContDiff ℂ 1 fun q : ℂ × W => (K.f : ℂ) • mulOp K.P K.P_le (shape q.2) := h3.const_smul (K.f : ℂ)
  exact ((h1.add h7).sub h2).add (h6.smul h5)

/-- The diagonal of the derivative in `x`. -/
noncomputable def diag (n : ℤ) : ℂ := if n = 1 ∨ n = -1 then -1 / 2 else 1 + K.f * K.P n - K.L n

lemma diag_le (n : ℤ) : ‖K.diag n‖ ≤ 1 + |K.f| * K.C + K.C := by
  have hC : 0 ≤ K.C := (norm_nonneg _).trans (K.P_le 0)
  have h0 : 0 ≤ |K.f| * K.C := by positivity
  unfold diag
  split_ifs with h
  · rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; linarith
  · refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (K.L_le n))
    rw [norm_one, norm_mul, Complex.norm_real]
    gcongr
    · exact le_rfl
    · exact K.P_le n

lemma diag_ge (n : ℤ) : min (1 / 2) K.δ ≤ ‖K.diag n‖ := by
  unfold diag
  split_ifs with h
  · rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; exact min_le_left _ _
  · push Not at h
    exact (min_le_right _ _).trans (K.off_resonance n h.1 h.2)

lemma diag_ne (n : ℤ) : K.diag n ≠ 0 :=
  norm_pos_iff.1 ((lt_min (by norm_num) K.δ_pos).trans_le (K.diag_ge n))

lemma diag_inv_le (n : ℤ) : ‖(K.diag n)⁻¹‖ ≤ (min (1 / 2) K.δ)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (lt_min (by norm_num) K.δ_pos) (K.diag_ge n)

/-- The derivative in `x`, as an equivalence. -/
noncomputable def diagEquiv : W ≃L[ℂ] W :=
  ContinuousLinearEquiv.ofContinuousLinearMap (mulOp K.diag K.diag_le) (mulOp (fun n => (K.diag n)⁻¹) K.diag_inv_le)
    (W.ext_clm fun n => by
      change mulOp K.diag K.diag_le (mulOp (fun n => (K.diag n)⁻¹) K.diag_inv_le (e n)) = e n
      rw [mulOp_e, map_smul, mulOp_e, smul_smul, inv_mul_cancel₀ (K.diag_ne n), one_smul])
    (W.ext_clm fun n => by
      change mulOp (fun n => (K.diag n)⁻¹) K.diag_inv_le (mulOp K.diag K.diag_le (e n)) = e n
      rw [mulOp_e, map_smul, mulOp_e, smul_smul, mul_inv_cancel₀ (K.diag_ne n), one_smul])

lemma shape_zero : shape 0 = cosine := by simp [shape]

lemma mulOp_cosine (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) :
    mulOp m hm cosine = (1 / 2 : ℂ) • (m 1 • e 1 + m (-1) • e (-1)) := by
  rw [cosine, map_smul, map_add, mulOp_e, mulOp_e]

lemma resonance_neg : 1 + K.f * K.P (-1) - K.L (-1) = 0 := by
  have := congrArg (starRingEnd ℂ) K.resonance
  have h1 := K.P_conj (-1); have h2 := K.L_conj (-1)
  rw [neg_neg] at h1 h2
  simpa [h1, h2] using this

lemma wave_zero : K.wave (0, 0) = 0 := by
  have h1 := K.resonance
  have h2 := K.resonance_neg
  simp only [wave, lamOp, shape_zero, mulOp_cosine, zero_mul, zero_smul, add_zero, FunLike.coe_zero, Pi.zero_apply]
  rw [cosine]
  have : (1 / 2 : ℂ) • (e 1 + e (-1)) + (K.f : ℂ) • (1 / 2 : ℂ) • (K.P 1 • e 1 + K.P (-1) • e (-1)) -
      (1 / 2 : ℂ) • (K.L 1 • e 1 + K.L (-1) • e (-1)) =
      (1 / 2 : ℂ) • ((1 + K.f * K.P 1 - K.L 1) • e 1 + (1 + K.f * K.P (-1) - K.L (-1)) • e (-1)) := by module
  rw [this, h1, h2]; simp

lemma hasFDerivAt_wave_snd : HasFDerivAt (fun x => K.wave (0, x)) (mulOp K.diag K.diag_le) 0 := by
  have hs : HasFDerivAt shape (mulOp off off_le) 0 := (mulOp off off_le).hasFDerivAt.const_add _
  have hP := (mulOp K.P K.P_le).hasFDerivAt.comp (0 : W) hs
  have hL := (mulOp K.L K.L_le).hasFDerivAt.comp (0 : W) hs
  have hRp := (coord 1).hasFDerivAt.smul ((mulOp K.Rp K.Rp_le).hasFDerivAt.comp (0 : W) hs)
  have hRm := (coord (-1)).hasFDerivAt.smul ((mulOp K.Rm K.Rm_le).hasFDerivAt.comp (0 : W) hs)
  have h := (hs.add (hP.const_smul (K.f : ℂ))).sub ((hL.add hRp).add hRm)
  have hf : (fun x => K.wave (0, x)) = fun x => shape x + (K.f : ℂ) • mulOp K.P K.P_le (shape x) - K.lamOp x (shape x) := by
    ext1 x; simp [wave]
  rw [hf]
  refine HasFDerivAt.congr_fderiv h ?_
  refine W.ext_clm fun n => ?_
  change mulOp off off_le (e n) + (K.f : ℂ) • mulOp K.P K.P_le (mulOp off off_le (e n)) -
    (mulOp K.L K.L_le (mulOp off off_le (e n)) +
      (coord 1 0 • mulOp K.Rp K.Rp_le (mulOp off off_le (e n)) + e n 1 • mulOp K.Rp K.Rp_le (shape 0)) +
      (coord (-1) 0 • mulOp K.Rm K.Rm_le (mulOp off off_le (e n)) + e n (-1) • mulOp K.Rm K.Rm_le (shape 0))) =
    mulOp K.diag K.diag_le (e n)
  simp only [shape_zero, map_zero, zero_smul, zero_add, mulOp_e, map_smul, mulOp_cosine, e_apply, K.Rp_one, K.Rp_neg_one,
    K.Rm_one, K.Rm_neg_one, one_smul, add_zero]
  by_cases h1 : n = 1
  · subst h1
    have a : off 1 = 0 := by simp [off]
    have b : K.diag 1 = -1 / 2 := by simp [diag]
    rw [a, b, ite_eq_left rfl, ite_eq_right (by norm_num)]
    module
  by_cases h2 : n = -1
  · subst h2
    have a : off (-1) = 0 := by simp [off]
    have b : K.diag (-1) = -1 / 2 := by simp [diag]
    rw [a, b, ite_eq_left rfl, ite_eq_right (by norm_num)]
    module
  have a : off n = 1 := by simp [off, h1, h2]
  have b : K.diag n = 1 + K.f * K.P n - K.L n := by simp [diag, h1, h2]
  rw [a, b, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
  module

lemma bar_cosine : bar cosine = cosine := by
  ext n
  simp only [bar_apply, cosine, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, e_apply, smul_eq_mul]
  simp only [neg_eq_iff_eq_neg, neg_neg]
  have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
  rw [map_mul, map_add]
  split_ifs <;> simp [h2]

lemma bar_shape (x : W) : bar (shape x) = shape (bar x) := by
  rw [shape, shape, bar_add, bar_cosine, bar_mulOp off_le off_le]
  intro n
  unfold off
  have : (-n = 1 ∨ -n = -1) ↔ (n = 1 ∨ n = -1) := by omega
  simp only [this]
  split_ifs <;> simp

lemma bar_lamOp (x y : W) : bar (K.lamOp x y) = K.lamOp (bar x) (bar y) := by
  rw [lamOp, lamOp, bar_add, bar_add, bar_smul, bar_smul, bar_mulOp K.L_le K.L_le K.L_conj, bar_mulOp K.Rp_le K.Rm_le K.Rp_conj,
    bar_mulOp K.Rm_le K.Rp_le K.Rm_conj, bar_apply, bar_apply, neg_neg]
  abel

/-- The equation does not change under conjugation. -/
lemma bar_wave (a : ℝ) (x : W) : bar (K.wave (a, x)) = K.wave (a, bar x) := by
  have hP : bar (mulOp K.P K.P_le (shape x)) = mulOp K.P K.P_le (shape (bar x)) := by
    rw [bar_mulOp K.P_le K.P_le K.P_conj, bar_shape]
  have hsub : ∀ y z : W, bar (y - z) = bar y - bar z := fun y z => by
    ext n; exact map_sub (starRingEnd ℂ) (y (-n)) (z (-n))
  unfold wave
  simp only
  rw [bar_add, hsub, bar_add, bar_smul, bar_smul, bar_conv, hP, bar_lamOp, bar_shape, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

/-- **Small waves.** For arbitrarily small amplitudes the equation has an arbitrarily small solution that stands for a real
function. -/
theorem exists_wave {ε : ℝ} (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧ a < ε ∧ ∃ x : W, ‖x‖ < ε ∧ bar x = x ∧ K.wave (a, x) = 0 := by
  have hcd : ContDiffAt ℂ 1 K.wave (0, 0) := K.contDiff_wave.contDiffAt
  have hinv : (fderiv ℂ K.wave (0, 0) ∘L .inr ℂ ℂ W).IsInvertible := by
    have h1 : HasFDerivAt (fun x : W => K.wave (0, x)) (fderiv ℂ K.wave (0, 0) ∘L .inr ℂ ℂ W) 0 :=
      ((hcd.differentiableAt one_ne_zero).hasFDerivAt).comp (0 : W) (ContinuousLinearMap.inr ℂ ℂ W).hasFDerivAt
    rw [h1.unique K.hasFDerivAt_wave_snd]
    exact ⟨K.diagEquiv, rfl⟩
  set ψ := hcd.implicitFunction one_ne_zero hinv with hψ
  have h0 : ψ 0 = 0 := hcd.implicitFunction_apply_self one_ne_zero hinv
  have hcont : ContinuousAt ψ 0 := (hcd.hasStrictFDerivAt_implicitFunction one_ne_zero hinv).continuousAt
  have h1 := hcd.eventually_apply_implicitFunction one_ne_zero hinv
  have h2 := hcd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  rw [K.wave_zero] at h1 h2
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖ψ z‖ < min r ε := by
    have := hcont.norm
    rw [ContinuousAt, h0, norm_zero] at this
    exact this.eventually_lt_const (lt_min hr hε)
  obtain ⟨s, hs, h5⟩ := Metric.eventually_nhds_iff.1 (h1.and h4)
  refine ⟨min s (min r ε) / 2, by positivity, ?_, ψ ((min s (min r ε) / 2 : ℝ) : ℂ), ?_⟩
  · linarith [min_le_right s (min r ε), min_le_right r ε, lt_min hs (lt_min hr hε)]
  set a := min s (min r ε) / 2 with ha
  have ha0 : 0 < a := by positivity
  have has : a < s := by linarith [min_le_left s (min r ε)]
  have har : a < r := by linarith [min_le_right s (min r ε), min_le_left r ε]
  have hd : dist (a : ℂ) 0 = a := by rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  obtain ⟨h6, h7⟩ := h5 (y := (a : ℂ)) (by rw [hd]; exact has)
  refine ⟨h7.trans_le (min_le_right _ _), ?_, h6⟩
  have h8 := h3 (y := ((a : ℂ), bar (ψ a))) (by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa only [hd] using har, ?_⟩
    simp only [dist_zero_right, norm_bar]
    exact h7.trans_le (min_le_left _ _))
  rw [← K.bar_wave, h6] at h8
  exact (h8.1 (by ext n; simp [bar_apply])).symm

end Coeffs

end SIRS.ProtectionSpread
