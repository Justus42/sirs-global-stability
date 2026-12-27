module

public import SIRS.ProtectionSpread.Protection
public import SIRS.ProtectionSpread.Infectivity
public import SIRS.ProtectionSpread.Solve

@[expose] public section

/-!
# A small solution of the equation is a wave of the model
-/

open Set Filter Topology MeasureTheory
open scoped lp ENNReal

namespace SIRS.ProtectionSpread

/-! ## Two general facts -/

/-- A periodic function with a limit is constant. -/
lemma eq_of_periodic_of_tendsto {f : ℝ → ℝ} {p l : ℝ} (hp : 0 < p) (hf : ∀ t, f (t + p) = f t) (h : Tendsto f atTop (𝓝 l)) (t : ℝ) :
    f t = l := by
  have h1 : ∀ n : ℕ, f (t + n * p) = f t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← hf (t + n * p)]; push_cast; ring_nf
  have h2 : Tendsto (fun n : ℕ => t + n * p) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  have h3 := h.comp h2
  simp only [Function.comp_def, h1] at h3
  exact tendsto_nhds_unique tendsto_const_nhds h3

/-- All infections before time `t`, split into those before time `0` and the later ones. -/
lemma integral_split {k J : ℝ → ℝ} {C : ℝ} (hk : IntegrableOn k (Ioi 0)) (hJ : Continuous J) (hJC : ∀ t, |J t| ≤ C) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ a in Ioi 0, k a * J (t - a) = (∫ u in Iio 0, k (t - u) * J u) + ∫ s in (0 : ℝ)..t, k (t - s) * J s := by
  have hi : IntegrableOn (fun a => k a * J (t - a)) (Ioi 0) :=
    hk.mul_bdd (c := C) (by fun_prop) (.of_forall fun a => hJC _)
  have e1 : ∀ u, indicator (Ioi 0) (fun a => k a * J (t - a)) (t - u) = indicator (Iio t) (fun u => k (t - u) * J u) u := by
    intro u
    simp only [indicator, mem_Ioi, mem_Iio, sub_pos, sub_sub_cancel]
  have h1 : Integrable (indicator (Iio t) (fun u => k (t - u) * J u)) := by
    have := ((integrable_indicator_iff measurableSet_Ioi).2 hi).comp_sub_left t
    simpa only [e1] using this
  have h2 : IntegrableOn (fun u => k (t - u) * J u) (Iio t) := (integrable_indicator_iff measurableSet_Iio).1 h1
  rw [← integral_indicator measurableSet_Ioi, ← integral_sub_left_eq_self _ _ t]
  simp_rw [e1]
  rw [integral_indicator measurableSet_Iio, ← Iio_union_Ico_eq_Iio ht,
    setIntegral_union (Set.disjoint_left.2 fun x (hx : x < 0) (hx2 : x ∈ Ico 0 t) => not_lt.2 hx2.1 hx) measurableSet_Ico
      (h2.mono_set (Iio_subset_Iio ht)) (h2.mono_set Ico_subset_Iio_self),
    intervalIntegral.integral_of_le ht, integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

/-- A wave `c * exp (ω * t * I)` with a small perturbation is not constant. -/
lemma not_constant {ω : ℝ} (hω : 0 < ω) {c : ℂ} {η : ℝ} (hη : η < ‖c‖) {f : ℝ → ℝ}
    (hf : ∀ t, |f t - (c * Complex.exp ((ω * t : ℝ) * Complex.I)).re| ≤ η) : ¬ ∃ l, ∀ t, f t = l := by
  rintro ⟨l, hl⟩
  have h1 := hf (-(Complex.arg c / ω))
  have h2 := hf ((Real.pi - Complex.arg c) / ω)
  have e1 : (c * Complex.exp ((ω * (-(Complex.arg c / ω)) : ℝ) * Complex.I)).re = ‖c‖ := by
    have : ω * (-(Complex.arg c / ω)) = -Complex.arg c := by field_simp
    rw [this]
    nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I c]
    rw [mul_assoc, ← Complex.exp_add]
    push_cast; simp
  have e2 : (c * Complex.exp ((ω * ((Real.pi - Complex.arg c) / ω) : ℝ) * Complex.I)).re = -‖c‖ := by
    have : ω * ((Real.pi - Complex.arg c) / ω) = Real.pi - Complex.arg c := by field_simp
    rw [this]
    nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I c]
    rw [mul_assoc, ← Complex.exp_add]
    have : (Complex.arg c * Complex.I + ((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]; simp
  rw [e1, hl] at h1; rw [e2, hl] at h2
  have := (abs_le.1 h1).1; have := (abs_le.1 h2).2
  linarith

/-! ## Sizes -/

lemma norm_mulOp_le (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) (x : W) : ‖mulOp m hm x‖ ≤ C * ‖x‖ := by
  rw [W.norm_eq, W.norm_eq, ← tsum_mul_left]
  have h1 : ∀ n, ‖mulOp m hm x n‖ ≤ C * ‖x n‖ := fun n => by
    rw [mulOp_apply, norm_mul]; exact mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _)
  exact Summable.tsum_le_tsum h1 (mulOp m hm x).summable_norm (x.summable_norm.mul_left C)

lemma norm_cosine_le : ‖cosine‖ ≤ 1 := by
  rw [cosine, norm_smul]
  have := norm_add_le (e 1) (e (-1))
  rw [norm_e, norm_e] at this
  norm_num at this ⊢
  linarith

lemma norm_shape_le (x : W) : ‖shape x‖ ≤ 1 + ‖x‖ :=
  (norm_add_le _ _).trans (add_le_add norm_cosine_le (by simpa using norm_mulOp_le off off_le x))

lemma ev_mulOp_cosine {ω : ℝ} (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) (hc : ∀ n, (starRingEnd ℂ) (m (-n)) = m n) (t : ℝ) :
    ev ω t (mulOp m hm cosine) = ((m 1 * Complex.exp ((ω * t : ℝ) * Complex.I)).re : ℂ) := by
  have h1 : m (-1) = (starRingEnd ℂ) (m 1) := by have := hc (-1); rw [neg_neg] at this; exact this.symm
  have h2 : Complex.exp (((-1 : ℤ) * (ω * t) : ℝ) * Complex.I) = (starRingEnd ℂ) (Complex.exp ((ω * t : ℝ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
  have h3 : Complex.exp (((1 : ℤ) * (ω * t) : ℝ) * Complex.I) = Complex.exp ((ω * t : ℝ) * Complex.I) := by simp
  rw [Coeffs.mulOp_cosine, map_smul, map_add, map_smul, map_smul, ev_e, ev_e, h2, h3, h1, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← map_mul,
    Complex.add_conj]
  push_cast; ring

/-! ## The wave -/

/-- An infectivity `l` of mass `1` that vanishes from `D` on, a function `r` that can be used to change it, and the coefficients
`K` of the equation. -/
structure Kernels (μ : Measure ℝ) (ω f : ℝ) where
  K : Coeffs
  l : ℝ → ℝ
  r : ℝ → ℂ
  D : ℝ
  δ : ℝ
  C₁ : ℝ
  f_eq : K.f = f
  P_eq : K.P = tr ω (fun a => (stillProtected μ a : ℂ))
  L_eq : K.L = tr ω (fun a => (l a : ℂ))
  Rp_eq : K.Rp = tr ω r
  Rm_eq : K.Rm = tr ω (fun a => (starRingEnd ℂ) (r a))
  C_pos : 1 ≤ K.C
  P_one_ne : K.P 1 ≠ 0
  L_one_ne : K.L 1 ≠ 0
  δ_pos : 0 < δ
  l_measurable : Measurable l
  r_measurable : Measurable r
  l_nonneg : ∀ a, 0 ≤ l a
  l_le : ∀ a, l a ≤ C₁
  r_le : ∀ a, ‖r a‖ ≤ C₁
  l_zero : ∀ a, D ≤ a → l a = 0
  r_zero : ∀ a, D ≤ a → r a = 0
  l_ge : ∀ a, r a ≠ 0 → δ ≤ l a
  protected_pos : 0 < stillProtected μ D
  l_integrable : IntegrableOn (fun a => (l a : ℂ)) (Ioi 0)
  r_integrable : IntegrableOn r (Ioi 0)
  l_mass : tr ω (fun a => (l a : ℂ)) 0 = 1
  r_mass : tr ω r 0 = 0

theorem exists_kernels {μ : Measure ℝ} (h : IsDuration μ) {ω : ℝ} (hω : 0 < ω) (hs : ∫ x, Real.sin (ω * x) ∂μ < 0) {R : ℝ}
    (hR : 1 < R) (hRb : R < waveBound μ ω) : Nonempty (Kernels μ ω ((R - 1) / mean μ)) := by
  have hp := Real.pi_pos
  have hT := h.mean_pos'
  set T := mean μ with hTd
  set Q := stillProtected μ with hQ
  set f := (R - 1) / T with hf
  have hf0 : 0 < f := div_pos (by linarith) hT
  have hR0 : 0 < R := by linarith
  have hQi : IntegrableOn (fun a => (Q a : ℂ)) (Ioi 0) := h.integrableOn.ofReal
  set P := tr ω (fun a => (Q a : ℂ)) with hP
  -- the first coefficient of the infectivity
  set s := ∫ x, Real.sin (ω * x) ∂μ with hsd
  set c := ∫ x, Real.cos (ω * x) ∂μ with hcd
  have hsq := h.sq_add_sq_le ω
  rw [← hsd, ← hcd] at hsq
  have hc1 : c < 1 := by nlinarith
  have hP1 : P 1 = ((s / ω : ℝ) : ℂ) - ((1 - c) / ω : ℝ) * Complex.I := h.tr_one hω
  set z : ℂ := 1 + f * P 1 with hz
  have hzre : z.re = 1 + f * (s / ω) := by
    simp only [hz, hP1, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.I_re]
    ring
  have hzim : z.im = -(f * ((1 - c) / ω)) := by
    simp only [hz, hP1, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, Complex.I_im]
    ring
  have hzi : z.im < 0 := by
    have : 0 < f * ((1 - c) / ω) := mul_pos hf0 (div_pos (by linarith) hω)
    linarith
  have hzn : ‖z‖ < 1 := by
    have h1 := Complex.sq_norm z
    rw [Complex.normSq_apply, hzre, hzim] at h1
    have hd : 0 < s ^ 2 + (1 - c) ^ 2 := by nlinarith
    have h2 : f * (s ^ 2 + (1 - c) ^ 2) < 2 * ω * (-s) := by
      have h3 : R - 1 < 2 * ω * T * (-s) / (s ^ 2 + (1 - c) ^ 2) := by
        have : R < 1 + 2 * ω * T * (-s) / (s ^ 2 + (1 - c) ^ 2) := hRb
        linarith
      rw [lt_div_iff₀ hd] at h3
      have h4 : f * (s ^ 2 + (1 - c) ^ 2) * T < 2 * ω * (-s) * T := by
        have : f * T = R - 1 := div_mul_cancel₀ _ hT.ne'
        calc _ = (f * T) * (s ^ 2 + (1 - c) ^ 2) := by ring
          _ < _ := by rw [this]; linarith
      exact lt_of_mul_lt_mul_right h4 hT.le
    have h5 : ‖z‖ ^ 2 = 1 + f / ω ^ 2 * (f * (s ^ 2 + (1 - c) ^ 2) - 2 * ω * (-s)) := by rw [h1]; field_simp; ring
    have h6 : f / ω ^ 2 * (f * (s ^ 2 + (1 - c) ^ 2) - 2 * ω * (-s)) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    nlinarith [norm_nonneg z]
  -- the infectivity
  obtain ⟨D, hD, hQD⟩ := h.exists_protected hω hs
  obtain ⟨l, r, δ, C₁, hδ, hlm, hrm, hl0, hlC, hrC, hlD, hrl, hl_zero, hl_one, hr_zero, hr_one, hr_neg, hres⟩ :=
    exists_kernel hω hD hzn hzi (fun n => 1 + f * P n)
  have hC₁ : 0 ≤ C₁ := (hl0 0).trans (hlC 0)
  have hD0 : 0 < D := lt_trans (by positivity) hD
  have hrD : ∀ a, D ≤ a → r a = 0 := fun a ha => by
    by_contra h1; have := hrl a h1; rw [hlD a ha] at this; linarith
  have hsupp : ∀ (g : ℝ → ℂ), Measurable g → (∀ a, ‖g a‖ ≤ C₁) → (∀ a, D ≤ a → g a = 0) → IntegrableOn g (Ioi 0) := by
    intro g hg hgC hgD
    have h1 : IntegrableOn g (Ioo 0 D) :=
      Measure.integrableOn_of_bounded (by simp) hg.aestronglyMeasurable (.of_forall hgC)
    refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ha => hgD a ?_
    by_contra h2; exact ha.2 ⟨ha.1, not_le.1 h2⟩
  have hli : IntegrableOn (fun a => (l a : ℂ)) (Ioi 0) := hsupp _ (Complex.measurable_ofReal.comp hlm)
    (fun a => by rw [Complex.norm_real, Real.norm_of_nonneg (hl0 a)]; exact hlC a) (fun a ha => by rw [hlD a ha]; simp)
  have hri : IntegrableOn r (Ioi 0) := hsupp r hrm hrC hrD
  set rm : ℝ → ℂ := fun a => (starRingEnd ℂ) (r a) with hrmd
  have hrmi : IntegrableOn rm (Ioi 0) := hsupp rm (Complex.continuous_conj.measurable.comp hrm)
    (fun a => by rw [hrmd]; simp only [Complex.norm_conj]; exact hrC a) (fun a ha => by simp only [hrmd, hrD a ha, map_zero])
  -- the bound for all coefficients
  obtain ⟨C, hC1, hPC, hLC, hRpC, hRmC⟩ : ∃ C : ℝ, 1 ≤ C ∧ (∀ n, ‖P n‖ ≤ C) ∧ (∀ n, ‖tr ω (fun a => (l a : ℂ)) n‖ ≤ C) ∧
      (∀ n, ‖tr ω r n‖ ≤ C) ∧ (∀ n, ‖tr ω rm n‖ ≤ C) := by
    set c₁ := ∫ a in Ioi (0 : ℝ), ‖(Q a : ℂ)‖
    set c₂ := ∫ a in Ioi (0 : ℝ), ‖(l a : ℂ)‖
    set c₃ := ∫ a in Ioi (0 : ℝ), ‖r a‖
    set c₄ := ∫ a in Ioi (0 : ℝ), ‖rm a‖
    have p1 : 0 ≤ c₁ := integral_nonneg fun a => norm_nonneg _
    have p2 : 0 ≤ c₂ := integral_nonneg fun a => norm_nonneg _
    have p3 : 0 ≤ c₃ := integral_nonneg fun a => norm_nonneg _
    have p4 : 0 ≤ c₄ := integral_nonneg fun a => norm_nonneg _
    refine ⟨1 + c₁ + c₂ + c₃ + c₄, by linarith, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩ <;>
    refine (norm_tr_le _ n).trans ?_ <;> linarith
  -- no resonance except at `1` and `-1`
  obtain ⟨δ', hδ', hoff⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ∀ n : ℤ, n ≠ 1 → n ≠ -1 → δ' ≤ ‖1 + f * P n - tr ω (fun a => (l a : ℂ)) n‖ := by
    have t1 : Tendsto (fun n : ℤ => ‖1 + f * P n - tr ω (fun a => (l a : ℂ)) n‖) cofinite (𝓝 1) := by
      have := (((tr_tendsto hω (fun a => (Q a : ℂ))).const_mul (f : ℂ)).const_add 1).sub (tr_tendsto hω (fun a => (l a : ℂ)))
      simpa using this.norm
    have hfin : {n : ℤ | ¬ 1 / 2 < ‖1 + f * P n - tr ω (fun a => (l a : ℂ)) n‖}.Finite :=
      t1.eventually_const_lt (by norm_num)
    have hne : ∀ n : ℤ, n ≠ 1 → n ≠ -1 → 0 < ‖1 + f * P n - tr ω (fun a => (l a : ℂ)) n‖ := by
      intro n h1 h2
      rw [norm_pos_iff]
      by_cases h0 : n = 0
      · subst h0
        have hP0 : P 0 = T := by
          rw [hP, tr_zero, hTd, ← h.integral_stillProtected]
          exact integral_ofReal (𝕜 := ℂ)
        rw [hl_zero, hP0]
        have : (f : ℂ) * T ≠ 0 := by exact_mod_cast (mul_pos hf0 hT).ne'
        simpa using this
      · exact sub_ne_zero.2 (hres n h0 h1 h2).symm
    set F := hfin.toFinset.filter (fun n => n ≠ 1 ∧ n ≠ -1)
    rcases F.eq_empty_or_nonempty with hF | hF
    · refine ⟨1 / 2, by norm_num, fun n h1 h2 => ?_⟩
      by_contra h3
      have : n ∈ F := by simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]; exact ⟨fun h4 => h3 h4.le, h1, h2⟩
      rw [hF] at this; simp at this
    · obtain ⟨m, hm, hmin⟩ := F.exists_min_image (fun n => ‖1 + f * P n - tr ω (fun a => (l a : ℂ)) n‖) hF
      have hm2 := (Finset.mem_filter.1 hm).2
      refine ⟨min (1 / 2) ‖1 + f * P m - tr ω (fun a => (l a : ℂ)) m‖, lt_min (by norm_num) (hne m hm2.1 hm2.2), fun n h1 h2 => ?_⟩
      by_cases h3 : 1 / 2 < ‖1 + f * P n - tr ω (fun a => (l a : ℂ)) n‖
      · exact (min_le_left _ _).trans h3.le
      · refine (min_le_right _ _).trans (hmin n ?_)
        simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]; exact ⟨h3, h1, h2⟩
  let K : Coeffs :=
    { P := P, L := tr ω (fun a => (l a : ℂ)), Rp := tr ω r, Rm := tr ω rm, f := f, C := C, P_le := hPC, L_le := hLC, Rp_le := hRpC
      Rm_le := hRmC, P_conj := tr_ofReal_conj Q, L_conj := tr_ofReal_conj l, Rp_conj := fun n => (tr_conj r n).symm
      Rp_one := hr_one, Rp_neg_one := hr_neg, resonance := by rw [hl_one, hz]; ring, δ := δ', δ_pos := hδ', off_resonance := hoff }
  refine ⟨⟨K, l, r, D, δ, C₁, rfl, rfl, rfl, rfl, rfl, hC1, ?_, ?_, hδ, hlm, hrm, hl0, hlC, hrC, hlD, hrD, hrl, hQD, hli, hri, hl_zero,
    hr_zero⟩⟩
  · change P 1 ≠ 0
    intro h0; rw [hz, h0, mul_zero, add_zero] at hzi; simp at hzi
  · change tr ω (fun a => (l a : ℂ)) 1 ≠ 0
    rw [hl_one]; intro h0; rw [h0] at hzi; simp at hzi

/-- The real functions of a small wave: the wave itself is `U`, the other two are its convolutions with the protection and the
infectivity `lam`. -/
structure Profile (μ : Measure ℝ) (ω f R : ℝ) where
  a : ℝ
  lam : ℝ → ℝ
  U : ℝ → ℝ
  PU : ℝ → ℝ
  LU : ℝ → ℝ
  a_pos : 0 < a
  infectivity : IsInfectivity (stillProtected μ) lam
  lam_integrable : IntegrableOn lam (Ioi 0)
  lam_mass : ∫ t in Ioi 0, lam t = R
  U_continuous : Continuous U
  PU_continuous : Continuous PU
  LU_continuous : Continuous LU
  U_periodic : ∀ t, U (t + 2 * Real.pi / ω) = U t
  PU_periodic : ∀ t, PU (t + 2 * Real.pi / ω) = PU t
  LU_periodic : ∀ t, LU (t + 2 * Real.pi / ω) = LU t
  U_le : ∀ t, |U t| ≤ 2
  aU_le : ∀ t, |a * U t| ≤ 1 / 2
  aLU_le : ∀ t, |a * LU t| ≤ 1 / 2
  aPU_le : ∀ t, |a * f * PU t| ≤ min (1 / 2) ((R - 1) / 2)
  PU_eq : ∀ t, ∫ b in Ioi 0, stillProtected μ b * U (t - b) = PU t
  LU_eq : ∀ t, ∫ b in Ioi 0, lam b * U (t - b) = R * LU t
  equation : ∀ t, U t + f * PU t - LU t + a * f * (PU t * LU t) = 0
  PU_varies : ¬ ∃ c, ∀ t, PU t = c
  LU_varies : ¬ ∃ c, ∀ t, LU t = c

theorem exists_profile {μ : Measure ℝ} (h : IsDuration μ) {ω f R : ℝ} (hω : 0 < ω) (hf0 : 0 < f) (hR : 1 < R)
    (N : Kernels μ ω f) : Nonempty (Profile μ ω f R) := by
  obtain ⟨K, l, r, D, δ, C₁, hKf, hKP, hKL, hKRp, hKRm, hC1, hP1n, hz0, hδ, hlm, hrm, hl0, hlC, hrC, hlD, hrD, hrl, hQD, hli, hri, hl_zero,
    hr_zero⟩ := N
  have hR0 : 0 < R := by linarith
  have hC₁ : 0 ≤ C₁ := (hl0 0).trans (hlC 0)
  set Q := stillProtected μ with hQ
  have hQi : IntegrableOn (fun a => (Q a : ℂ)) (Ioi 0) := h.integrableOn.ofReal
  set rm : ℝ → ℂ := fun a => (starRingEnd ℂ) (r a) with hrmd
  have hrmi : IntegrableOn rm (Ioi 0) := by
    refine (hri.norm.mono' (Complex.continuous_conj.measurable.comp hrm).aestronglyMeasurable (.of_forall fun a => ?_))
    simp [hrmd]
  set C := K.C with hC
  set P := K.P with hP
  set z := K.L 1 with hz
  rw [← norm_pos_iff] at hP1n hz0
  have hC0 : 0 < C := by linarith
  have hPC : ∀ n, ‖P n‖ ≤ C := K.P_le
  obtain ⟨ε, hε0, hε1, hεδ, hεP, hεz, hεa, hεS⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * C₁ * ε ≤ δ ∧ C * ε < ‖P 1‖ ∧ 5 * C * ε < ‖z‖ ∧
      ε * (6 * C + 2) ≤ 1 / 2 ∧ ε * (f * (2 * C)) ≤ min (1 / 2) ((R - 1) / 2) := by
    have hm : 0 < min (1 / 2) ((R - 1) / 2) := lt_min (by norm_num) (by linarith)
    have ev1 : ∀ (A B : ℝ), 0 < B → ∀ᶠ ε : ℝ in 𝓝[>] 0, A * ε < B := fun A B hB => by
      have : Tendsto (fun ε : ℝ => A * ε) (𝓝[>] 0) (𝓝 (A * 0)) := (tendsto_id.const_mul A).mono_left nhdsWithin_le_nhds
      rw [mul_zero] at this
      exact this.eventually_lt_const hB
    obtain ⟨ε, a0, a1, a2, a3, a4, a5, a6⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and ((ev1 1 1 one_pos).and
      ((ev1 (2 * C₁) δ hδ).and ((ev1 C _ hP1n).and ((ev1 (5 * C) _ hz0).and ((ev1 (6 * C + 2) (1 / 2) (by norm_num)).and
        (ev1 (f * (2 * C)) _ hm))))))).exists
    exact ⟨ε, a0, by linarith, a2.le, a3, a4, by linarith, by linarith⟩
  obtain ⟨a, ha0, haε, x, hxε, hxb, hx⟩ := K.exists_wave hε0
  have hx1 : ‖x‖ ≤ 1 := hxε.le.trans hε1
  have hxm : x (-1) = (starRingEnd ℂ) (x 1) := by
    have := congrArg (fun y : W => y (-1)) hxb
    simp only [bar_apply, neg_neg] at this
    exact this.symm
  have hx1n : ‖x 1‖ ≤ ‖x‖ := x.norm_apply_le 1
  have hxmn : ‖x (-1)‖ ≤ ‖x‖ := x.norm_apply_le (-1)
  have evQ : ∀ (y : W) (t : ℝ), ev ω t (mulOp P hPC y) = ∫ b in Ioi 0, (Q b : ℂ) * ev ω (t - b) y := by
    have := hPC; rw [hKP] at this
    intro y t
    have e := ev_mulOp hQi this y t
    rw [← e]; congr 2; ext n; rw [mulOp_apply, mulOp_apply, hKP]
  have evL : ∀ (y : W) (t : ℝ), ev ω t (mulOp K.L K.L_le y) = ∫ b in Ioi 0, (l b : ℂ) * ev ω (t - b) y := by
    intro y t
    rw [← ev_mulOp hli (C := C) (by rw [← hKL]; exact K.L_le) y t]; congr 2; ext n; rw [mulOp_apply, mulOp_apply, hKL]
  have evRp : ∀ (y : W) (t : ℝ), ev ω t (mulOp K.Rp K.Rp_le y) = ∫ b in Ioi 0, r b * ev ω (t - b) y := by
    intro y t
    rw [← ev_mulOp hri (C := C) (by rw [← hKRp]; exact K.Rp_le) y t]; congr 2; ext n; rw [mulOp_apply, mulOp_apply, hKRp]
  have evRm : ∀ (y : W) (t : ℝ), ev ω t (mulOp K.Rm K.Rm_le y) = ∫ b in Ioi 0, rm b * ev ω (t - b) y := by
    intro y t
    rw [← ev_mulOp hrmi (C := C) (by rw [← hKRm]; exact K.Rm_le) y t]; congr 2; ext n; rw [mulOp_apply, mulOp_apply, hKRm]
  -- the functions
  set v := shape x with hv
  have hvn : ‖v‖ ≤ 2 := (norm_shape_le x).trans (by linarith)
  set Pv := mulOp P hPC v with hPv
  set Lv := K.lamOp x v with hLv
  have hvb : bar v = v := by rw [hv, Coeffs.bar_shape, hxb]
  have hPb : bar Pv = Pv := by rw [hPv, bar_mulOp hPC hPC K.P_conj, hvb]
  have hLb : bar Lv = Lv := by rw [hLv, K.bar_lamOp, hxb, hvb]
  set U : ℝ → ℝ := fun t => (ev ω t v).re with hU
  set PU : ℝ → ℝ := fun t => (ev ω t Pv).re with hPU
  set LU : ℝ → ℝ := fun t => (ev ω t Lv).re with hLU
  have hUc : ∀ t, ((U t : ℝ) : ℂ) = ev ω t v := fun t => ev_real hvb ω t
  have hPUc : ∀ t, ((PU t : ℝ) : ℂ) = ev ω t Pv := fun t => ev_real hPb ω t
  have hLUc : ∀ t, ((LU t : ℝ) : ℂ) = ev ω t Lv := fun t => ev_real hLb ω t
  have heq : ∀ t, U t + f * PU t - LU t + a * f * (PU t * LU t) = 0 := by
    intro t
    have h1 := congrArg (ev ω t) hx
    have h2 : ev ω t (K.wave (a, x)) = ev ω t v + f * ev ω t Pv - ev ω t Lv + a * f * (ev ω t Pv * ev ω t Lv) := by
      rw [← ev_conv]
      rw [← hKf]
      change ev ω t (v + (K.f : ℂ) • Pv - Lv + ((a : ℂ) * K.f) • conv Pv Lv) = _
      rw [map_add, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [h2, map_zero, ← hUc, ← hPUc, ← hLUc] at h1
    exact_mod_cast h1
  have hre : ∀ (y : W) (t : ℝ), |(ev ω t y).re| ≤ ‖y‖ := fun y t => (Complex.abs_re_le_norm _).trans (norm_ev_le ω t y)
  have hUb : ∀ t, |U t| ≤ 2 := fun t => (hre v t).trans hvn
  have hPUb : ∀ t, |PU t| ≤ 2 * C := fun t =>
    (hre Pv t).trans ((norm_mulOp_le P hPC v).trans (by nlinarith))
  have hpert : ‖x 1 • mulOp K.Rp K.Rp_le v + x (-1) • mulOp K.Rm K.Rm_le v‖ ≤ 4 * C * ‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 : ‖mulOp K.Rp K.Rp_le v‖ ≤ 2 * C := (norm_mulOp_le _ _ v).trans (by change C * ‖v‖ ≤ _; nlinarith)
    have h2 : ‖mulOp K.Rm K.Rm_le v‖ ≤ 2 * C := (norm_mulOp_le _ _ v).trans (by change C * ‖v‖ ≤ _; nlinarith)
    have h3 := mul_le_mul hx1n h1 (norm_nonneg _) (norm_nonneg _)
    have h4 := mul_le_mul hxmn h2 (norm_nonneg _) (norm_nonneg _)
    linarith
  have hLUb : ∀ t, |LU t| ≤ 6 * C := fun t => by
    refine (hre Lv t).trans ?_
    rw [hLv, Coeffs.lamOp, add_assoc]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖mulOp K.L K.L_le v‖ ≤ 2 * C := (norm_mulOp_le _ _ v).trans (by change C * ‖v‖ ≤ _; nlinarith)
    have h2 : 4 * C * ‖x‖ ≤ 4 * C := mul_le_of_le_one_right (by positivity) hx1
    linarith
  have hUcont : Continuous U := Complex.continuous_re.comp (ev_continuous ω v)
  have hPUcont : Continuous PU := Complex.continuous_re.comp (ev_continuous ω Pv)
  have hLUcont : Continuous LU := Complex.continuous_re.comp (ev_continuous ω Lv)
  -- the infectivity of the wave
  set lam : ℝ → ℝ := fun t => R * (l t + 2 * (x 1 * r t).re) with hlam
  have hlamc : ∀ t, ((lam t : ℝ) : ℂ) = R * ((l t : ℂ) + x 1 * r t + x (-1) * rm t) := by
    intro t
    have h1 : (x (-1) * rm t : ℂ) = (starRingEnd ℂ) (x 1 * r t) := by rw [hxm, map_mul]
    rw [h1, add_assoc, Complex.add_conj, hlam]
    push_cast; ring
  have hlami : IntegrableOn (fun t => (lam t : ℂ)) (Ioi 0) := by
    simp_rw [hlamc]
    exact ((hli.add (hri.const_mul _)).add (hrmi.const_mul _)).const_mul _
  have hlamir : IntegrableOn lam (Ioi 0) := by
    have := hlami.re
    simpa using this
  have hxr : ∀ t, |2 * (x 1 * r t).re| ≤ 2 * C₁ * ε := by
    intro t
    rw [abs_mul, abs_two]
    have h1 := Complex.abs_re_le_norm (x 1 * r t)
    rw [norm_mul] at h1
    have h2 := mul_le_mul (hx1n.trans hxε.le) (hrC t) (norm_nonneg _) hε0.le
    linarith
  have hlam0 : ∀ t, 0 ≤ lam t := by
    intro t
    refine mul_nonneg hR0.le ?_
    by_cases hrt : r t = 0
    · rw [hrt, mul_zero, Complex.zero_re, mul_zero, add_zero]; exact hl0 t
    · linarith [hrl t hrt, (abs_le.1 (hxr t)).1]
  have hlam_int : ∫ t in Ioi 0, lam t = R := by
    have h1 : ((∫ t in Ioi 0, lam t : ℝ) : ℂ) = R := by
      refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
      have h2 : ∀ t, ((lam t : ℝ) : ℂ) = R * ((l t : ℂ) + x 1 * r t + x (-1) * rm t) := hlamc
      refine (integral_congr_ae (.of_forall fun t => h2 t)).trans ?_
      have h3 := tr_add (ω := ω) (hli.add (hri.const_mul (x 1))) (hrmi.const_mul (x (-1))) 0
      have h4 := tr_add (ω := ω) hli (hri.const_mul (x 1)) 0
      have h5 : tr ω rm 0 = 0 := by
        have := tr_conj (ω := ω) r 0
        rw [neg_zero, hr_zero, map_zero] at this
        exact this
      rw [tr_const_mul, h5, mul_zero, add_zero] at h3
      rw [tr_const_mul, hr_zero, mul_zero, add_zero, hl_zero] at h4
      have h6 := h3.trans h4
      rw [tr_zero] at h6
      rw [integral_const_mul]
      exact (congrArg (fun y => (R : ℂ) * y) h6).trans (mul_one _)
    exact_mod_cast h1
  have hQU : ∀ t, ∫ b in Ioi 0, Q b * U (t - b) = PU t := by
    intro t
    have h1 := evQ v t
    have h2 : ((∫ b in Ioi 0, Q b * U (t - b) : ℝ) : ℂ) = PU t := by
      refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
      rw [hPUc]
      refine Eq.trans (integral_congr_ae (.of_forall fun b => ?_)) h1.symm
      change ((Q b * U (t - b) : ℝ) : ℂ) = (Q b : ℂ) * ev ω (t - b) v
      rw [Complex.ofReal_mul, hUc]
    exact_mod_cast h2
  have hlU : ∀ t, ∫ b in Ioi 0, lam b * U (t - b) = R * LU t := by
    intro t
    have e1 := evL v t
    have e2 := evRp v t
    have e3 := evRm v t
    have bd : ∀ g : ℝ → ℂ, IntegrableOn g (Ioi 0) → IntegrableOn (fun b => g b * ev ω (t - b) v) (Ioi 0) := fun g hg =>
      hg.mul_bdd (c := ‖v‖) ((ev_continuous ω v).comp (continuous_sub_left t)).aestronglyMeasurable (.of_forall fun b => norm_ev_le _ _ _)
    have h2 : ((∫ b in Ioi 0, lam b * U (t - b) : ℝ) : ℂ) = R * LU t := by
      refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
      have h3 : ev ω t Lv = ev ω t (mulOp K.L K.L_le v) + x 1 * ev ω t (mulOp K.Rp K.Rp_le v) + x (-1) * ev ω t (mulOp K.Rm K.Rm_le v) := by
        rw [hLv, Coeffs.lamOp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h4 : ev ω t Lv = (∫ b in Ioi 0, (l b : ℂ) * ev ω (t - b) v) + x 1 * (∫ b in Ioi 0, r b * ev ω (t - b) v) +
          x (-1) * (∫ b in Ioi 0, rm b * ev ω (t - b) v) := by rw [h3, ← e1, ← e2, ← e3]
      rw [hLUc, h4, ← integral_const_mul, ← integral_const_mul]
      have i1 := bd _ hli; have i2 := (bd _ hri).const_mul (x 1); have i3 := (bd _ hrmi).const_mul (x (-1))
      have h5 := integral_add i1 i2
      have h6 := integral_add (i1.add i2) i3
      rw [← h5]
      refine Eq.trans ?_ (congrArg (fun y => (R : ℂ) * y) h6)
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun b => ?_)
      simp only [Pi.add_apply]
      have h7 := hlamc b
      have h8 := hUc (t - b)
      change ((lam b * U (t - b) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, h7, h8]
      ring
    exact_mod_cast h2
  have haU : ∀ t, |a * U t| ≤ 1 / 2 := fun t => by
    rw [abs_mul, abs_of_pos ha0]
    have := mul_le_mul haε.le (hUb t) (abs_nonneg _) hε0.le
    nlinarith
  have haL : ∀ t, |a * LU t| ≤ 1 / 2 := fun t => by
    rw [abs_mul, abs_of_pos ha0]
    have := mul_le_mul haε.le (hLUb t) (abs_nonneg _) hε0.le
    nlinarith
  have haP : ∀ t, |a * f * PU t| ≤ min (1 / 2) ((R - 1) / 2) := fun t => by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (hPUb t) (show 0 ≤ a * f by positivity)
    have h2 := mul_le_mul_of_nonneg_right haε.le (show 0 ≤ f * (2 * C) by positivity)
    linarith
  have hUp : ∀ t, U (t + 2 * Real.pi / ω) = U t := fun t => by simp only [hU]; rw [ev_periodic hω]
  have hPUp : ∀ t, PU (t + 2 * Real.pi / ω) = PU t := fun t => by simp only [hPU]; rw [ev_periodic hω]
  have hLUp : ∀ t, LU (t + 2 * Real.pi / ω) = LU t := fun t => by simp only [hLU]; rw [ev_periodic hω]
  -- the protected and the infectivity part vary
  have hPv' : ∀ t, |PU t - (P 1 * Complex.exp ((ω * t : ℝ) * Complex.I)).re| ≤ C * ε := by
    intro t
    have h1 : ev ω t Pv = ev ω t (mulOp P hPC cosine) + ev ω t (mulOp P hPC (mulOp off off_le x)) := by
      rw [hPv, hv, shape, map_add, map_add]
    simp only [hPU]
    rw [h1, ev_mulOp_cosine P hPC K.P_conj, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left]
    refine (hre _ t).trans ((norm_mulOp_le P hPC _).trans ?_)
    have h2 : ‖mulOp off off_le x‖ ≤ ‖x‖ := by simpa using norm_mulOp_le off off_le x
    exact mul_le_mul_of_nonneg_left (h2.trans hxε.le) hC0.le
  have hLv' : ∀ t, |LU t - (z * Complex.exp ((ω * t : ℝ) * Complex.I)).re| ≤ 5 * C * ε := by
    intro t
    have h1 : ev ω t Lv = ev ω t (mulOp K.L K.L_le cosine) + ev ω t (mulOp K.L K.L_le (mulOp off off_le x) +
        (x 1 • mulOp K.Rp K.Rp_le v + x (-1) • mulOp K.Rm K.Rm_le v)) := by
      rw [← map_add, ← add_assoc, ← map_add, hLv, Coeffs.lamOp, add_assoc]; rfl
    simp only [hLU]
    rw [h1, ev_mulOp_cosine K.L K.L_le K.L_conj, Complex.add_re, Complex.ofReal_re]
    rw [← hz, add_sub_cancel_left]
    refine (hre _ t).trans ((norm_add_le _ _).trans ?_)
    have h2 : ‖mulOp off off_le x‖ ≤ ‖x‖ := by simpa using norm_mulOp_le off off_le x
    have h4 : ‖mulOp K.L K.L_le (mulOp off off_le x)‖ ≤ C * ε :=
      (norm_mulOp_le _ _ _).trans (mul_le_mul_of_nonneg_left (h2.trans hxε.le) hC0.le)
    have h5 : 4 * C * ‖x‖ ≤ 4 * C * ε := mul_le_mul_of_nonneg_left hxε.le (by positivity)
    linarith
  refine ⟨⟨a, lam, U, PU, LU, ha0, ⟨?_, fun t _ => hlam0 t, ?_⟩, hlamir, hlam_int, hUcont, hPUcont, hLUcont, hUp, hPUp, hLUp, hUb, haU, haL,
    haP, hQU, hlU, heq, not_constant hω hεP hPv', not_constant hω hεz hLv'⟩⟩
  · exact ((hlm.add ((Complex.measurable_re.comp (hrm.const_mul (x 1))).const_mul 2)).const_mul R)
  · refine ⟨R * (C₁ + 2 * C₁ * ε) / Q D, fun t _ => ?_⟩
    by_cases hDt : D ≤ t
    · have : lam t = 0 := by simp only [hlam]; rw [hlD t hDt, hrD t hDt]; simp
      rw [this]
      have := stillProtected_nonneg μ t
      have := stillProtected_nonneg μ D
      positivity
    · have h1 : Q D ≤ Q t := h.antitone (not_le.1 hDt).le
      have h2 : lam t ≤ R * (C₁ + 2 * C₁ * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add (hlC t) ((le_abs_self _).trans (hxr t))) hR0.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hQD]
      exact mul_le_mul h2 h1 hQD.le (by positivity)

/-- **Permanent waves.** -/
theorem hasWave {μ : Measure ℝ} (h : IsDuration μ) {ω : ℝ} (hω : 0 < ω) (hs : ∫ x, Real.sin (ω * x) ∂μ < 0) {R : ℝ} (hR : 1 < R)
    (hRb : R < waveBound μ ω) : HasWave μ R (2 * Real.pi / ω) := by
  have hp := Real.pi_pos
  have hT := h.mean_pos'
  obtain ⟨N⟩ := exists_kernels h hω hs hR hRb
  set T := mean μ with hTd
  set Q := stillProtected μ with hQ
  set f := (R - 1) / T with hf
  have hf0 : 0 < f := div_pos (by linarith) hT
  have hR0 : 0 < R := by linarith
  obtain ⟨⟨a, lam, U, PU, LU, ha0, hinf, hlamir, hlam_int, hUcont, hPUcont, hLUcont, hUp, hPUp, hLUp, hUb, haU, haL, haP, hQU, hlU, heq,
    hPv', hLv'⟩⟩ := exists_profile h hω hf0 hR N
  -- the wave
  set J : ℝ → ℝ := fun t => f / R * (1 + a * U t) with hJ
  set S : ℝ → ℝ := fun t => (1 - a * f * PU t) / R with hS
  set F : ℝ → ℝ := fun t => f * (1 + a * LU t) with hF
  have hSF : ∀ t, S t * F t = J t := by
    intro t
    have := heq t
    simp only [hS, hF, hJ]
    field_simp
    linear_combination (-a) * this
  have hJc : Continuous J := by simp only [hJ]; fun_prop
  have hJ0 : ∀ t, 0 ≤ J t := fun t => by
    have := (abs_le.1 (haU t)).1
    exact mul_nonneg (by positivity) (by linarith)
  have hJb : ∀ t, |J t| ≤ f / R * 2 := fun t => by
    rw [abs_of_nonneg (hJ0 t)]
    have := (abs_le.1 (haU t)).2
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hconv : ∀ (k : ℝ → ℝ) (m : ℝ) (Y : ℝ → ℝ), IntegrableOn k (Ioi 0) → ∫ b in Ioi 0, k b = m →
      (∀ t, ∫ b in Ioi 0, k b * U (t - b) = Y t) → ∀ t, ∫ b in Ioi 0, k b * J (t - b) = f / R * (m + a * Y t) := by
    intro k m Y hk hm hY t
    have i2 : IntegrableOn (fun b => k b * U (t - b)) (Ioi 0) :=
      hk.mul_bdd (c := 2) (hUcont.comp (continuous_sub_left t)).aestronglyMeasurable (.of_forall fun b => hUb _)
    have e1 : ∀ b, k b * J (t - b) = f / R * (k b + a * (k b * U (t - b))) := fun b => by simp only [hJ]; ring
    simp_rw [e1]
    rw [integral_const_mul, integral_add hk (i2.const_mul a), integral_const_mul, hm, hY]
  have hSJ : ∀ t, ∫ b in Ioi 0, Q b * J (t - b) = 1 - S t := by
    intro t
    rw [hconv Q T PU h.integrableOn h.integral_stillProtected hQU]
    have : f * T = R - 1 := div_mul_cancel₀ _ hT.ne'
    simp only [hS]
    field_simp
    linear_combination this
  have hFJ : ∀ t, ∫ b in Ioi 0, lam b * J (t - b) = F t := by
    intro t
    rw [hconv lam R (fun t => R * LU t) hlamir hlam_int hlU]
    simp only [hF]
    field_simp
  have hS0 : ∀ t, 0 < S t := fun t => by
    have := (abs_le.1 ((haP t).trans (min_le_left _ _))).2
    exact div_pos (by linarith) hR0
  have hS1 : ∀ t, S t < 1 := fun t => by
    have := (abs_le.1 ((haP t).trans (min_le_right _ _))).1
    rw [hS]; simp only
    rw [div_lt_one hR0]; linarith
  have hF0 : ∀ t, 0 < F t := fun t => by
    have := (abs_le.1 (haL t)).1
    exact mul_pos hf0 (by linarith)
  have hper : 0 < 2 * Real.pi / ω := by positivity
  have hJp : ∀ t, J (t + 2 * Real.pi / ω) = J t := fun t => by simp only [hJ]; rw [hUp]
  have hSp : ∀ t, S (t + 2 * Real.pi / ω) = S t := fun t => by simp only [hS]; rw [hPUp]
  have hFp : ∀ t, F (t + 2 * Real.pi / ω) = F t := fun t => by simp only [hF]; rw [hLUp]
  have hsplit : ∀ {k : ℝ → ℝ}, IntegrableOn k (Ioi 0) → ∀ t, 0 ≤ t →
      ∫ b in Ioi 0, k b * J (t - b) = (∫ u in Iio 0, k (t - u) * J u) + ∫ s in (0 : ℝ)..t, k (t - s) * (S s * F s) := by
    intro k hk t ht
    simp_rw [hSF]
    exact integral_split hk hJc hJb ht
  refine ⟨lam, J, S, F, hinf, hlam_int, ⟨⟨hJc.measurable, fun u _ => hJ0 u, ⟨_, fun u _ => (le_abs_self _).trans (hJb u)⟩, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, hper, ?_, ?_, fun t _ => hSp t, fun t _ => hFp t, fun t _ => hS0 t, fun t _ => hS1 t, fun t _ => hF0 t, ?_, ?_⟩⟩
  · have h1 := hsplit h.integrableOn 0 le_rfl
    rw [hSJ, intervalIntegral.integral_same, add_zero] at h1
    simp only [zero_sub] at h1
    change ∫ u in Iio 0, Q (-u) * J u ≤ 1
    rw [← h1]; linarith [hS0 0]
  · exact (show Continuous S by simp only [hS]; fun_prop).continuousOn
  · exact (show Continuous F by simp only [hF]; fun_prop).measurable
  · intro _
    refine ⟨f * 2, fun t _ => ?_⟩
    rw [abs_of_pos (hF0 t)]
    have := (abs_le.1 (haL t)).2
    exact mul_le_mul_of_nonneg_left (by linarith) hf0.le
  · intro t ht
    have h1 := hsplit h.integrableOn t ht
    rw [hSJ] at h1
    linarith
  · intro t ht
    rw [← hFJ t]
    exact hsplit hlamir t ht
  · intro u _
    have := hJp (u - 2 * Real.pi / ω)
    rw [sub_add_cancel] at this
    exact this.symm
  · intro u _
    rw [hSF, hJp]
  · rintro ⟨s', hs'⟩
    refine hPv' ⟨(1 - R * s') / (a * f), fun t => ?_⟩
    have h1 := eq_of_periodic_of_tendsto hper hSp hs' t
    rw [← h1]
    simp only [hS]
    field_simp
    ring
  · rintro ⟨f', hf'⟩
    refine hLv' ⟨(f' / f - 1) / a, fun t => ?_⟩
    have h1 := eq_of_periodic_of_tendsto hper hFp hf' t
    rw [← h1]
    simp only [hF]
    field_simp
    ring

end SIRS.ProtectionSpread
