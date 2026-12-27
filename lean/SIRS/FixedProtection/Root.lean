module

public import SIRS.FixedProtection.Profile

@[expose] public section

/-!
# Parameters for which the profile satisfies the equation of the wave

For every `φ` between `1` and `π / 2` there is an `m` with `gap m φ = 0` (`exists_gap_eq_zero`). For `φ` close to `π / 2` the
profile then has large swings (`exists_large_swing`).
-/

open Set Filter Topology MeasureTheory

namespace SIRS.FixedProtection

variable {m φ : ℝ}

theorem cos_le_root (h1 : m ≤ 1) (θ : ℝ) : Real.cos θ ≤ root m θ := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.cos_sq']
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.sin θ))]

theorem cos_mono {θ : ℝ} (hφ' : φ < Real.pi / 2) (hθ : θ ∈ Icc 0 φ) : Real.cos φ ≤ Real.cos θ :=
  Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos]) hθ.2

theorem gap_continuousOn (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) : ContinuousOn (fun m => gap m φ) (Icc 0 1) := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hroot : Continuous fun p : ℝ × ℝ => root p.1 p.2 := by unfold root; fun_prop
  have hinv : Continuous fun p : ℝ × ℝ => (max (root p.1 p.2) (Real.cos φ))⁻¹ :=
    (hroot.max continuous_const).inv₀ fun p => (hc.trans_le (le_max_right _ _)).ne'
  have hr : ∀ m ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 φ, max (root m θ) (Real.cos φ) = root m θ := fun m hm θ hθ =>
    max_eq_left ((cos_mono hφ' hθ).trans (cos_le_root hm.2 θ))
  have ht : ContinuousOn (fun m => time m φ) (Icc 0 1) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun m θ =>
      (max (root m θ) (Real.cos φ))⁻¹) (μ := volume) hinv 0 φ).continuousOn.congr fun m hm => ?_
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hφ.le] at hθ
    simp only [hr m hm θ hθ]
  have he : ContinuousOn (fun m => excess m φ) (Icc 0 1) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun m θ =>
      m * Real.sin θ ^ 2 * (max (root m θ) (Real.cos φ))⁻¹) (μ := volume) (by
        exact ((continuous_fst.mul ((Real.continuous_sin.comp continuous_snd).pow 2)).mul hinv)) 0 φ).continuousOn.congr
      fun m hm => ?_
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hφ.le] at hθ
    simp only [hr m hm θ hθ]
  have hd : ContinuousOn (fun m => root m φ) (Icc 0 1) :=
    (hroot.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hl : ContinuousOn (fun m => level m φ) (Icc 0 1) := by
    unfold level
    refine ContinuousOn.div (ht.mul (by fun_prop)) (by fun_prop) fun m hm => ?_
    have := hc.trans_le (cos_le_root hm.2 φ)
    positivity
  exact (hl.sub (hl.pow 2)).add (ht.mul he)

theorem gap_zero_neg (hφ : 1 < φ) (hφ' : φ < Real.pi / 2) : gap 0 φ < 0 := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 1 < level 0 φ := by
    have e : level 0 φ = φ / (2 * Real.sin φ * Real.cos φ) := by simp [level, time, root]
    rw [e, lt_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.sin φ - Real.cos φ), Real.sin_sq_add_cos_sq φ]
  have e : gap 0 φ = level 0 φ - level 0 φ ^ 2 := by simp [gap, excess]
  rw [e]
  nlinarith

theorem gap_one_pos (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) : 0 < gap 1 φ := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hr : ∀ θ ∈ Icc 0 φ, root 1 θ = Real.cos θ := fun θ hθ => by
    rw [root, one_mul, ← Real.cos_sq', Real.sqrt_sq (hc.le.trans (cos_mono hφ' hθ))]
  have hne : ∀ θ ∈ uIcc 0 φ, Real.cos θ ≠ 0 := fun θ hθ => by
    rw [uIcc_of_le hφ.le] at hθ
    exact (hc.trans_le (cos_mono hφ' hθ)).ne'
  have hint : IntervalIntegrable (fun θ => (Real.cos θ)⁻¹) volume 0 φ :=
    (Real.continuous_cos.continuousOn.inv₀ hne).intervalIntegrable
  have ht : time 1 φ = ∫ θ in 0..φ, (Real.cos θ)⁻¹ := intervalIntegral.integral_congr fun θ hθ => by
    rw [uIcc_of_le hφ.le] at hθ
    simp only [hr θ hθ]
  have he : excess 1 φ = time 1 φ - Real.sin φ := by
    have h2 : ∫ θ in 0..φ, Real.cos θ = Real.sin φ := by simp
    rw [ht, ← h2, ← intervalIntegral.integral_sub hint (Real.continuous_cos.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have h3 := hne θ hθ
    rw [uIcc_of_le hφ.le] at hθ
    simp only [hr θ hθ, Real.sin_sq]
    field_simp
  have hpos : 0 < time 1 φ := by
    rw [ht]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun θ hθ => ?_) hφ
    exact inv_pos.2 (hc.trans_le (cos_mono hφ' ⟨hθ.1.le, hθ.2.le⟩))
  have hle : time 1 φ ≤ Real.sin φ / Real.cos φ ^ 2 := by
    have h2 : ∫ θ in 0..φ, Real.cos θ / Real.cos φ ^ 2 = Real.sin φ / Real.cos φ ^ 2 := by simp
    rw [ht, ← h2]
    refine intervalIntegral.integral_mono_on hφ.le hint
      ((Real.continuous_cos.div_const _).intervalIntegrable _ _) fun θ hθ => ?_
    have h3 := cos_mono hφ' hθ
    have h4 := hc.trans_le h3
    rw [inv_eq_one_div, div_le_div_iff₀ h4 (by positivity)]
    nlinarith
  rw [le_div_iff₀ (by positivity)] at hle
  have hl : level 1 φ = time 1 φ * (1 + Real.sin φ ^ 2) / (2 * Real.sin φ) := by
    have h5 : 1 - 1 * Real.sin φ ^ 4 = Real.cos φ ^ 2 * (1 + Real.sin φ ^ 2) := by rw [Real.cos_sq']; ring
    rw [level, hr φ ⟨hφ.le, le_rfl⟩, h5]
    field_simp
  have hw : gap 1 φ = time 1 φ * Real.cos φ ^ 2 / (2 * Real.sin φ) * (1 - time 1 φ * Real.cos φ ^ 2 / (2 * Real.sin φ)) := by
    rw [gap, hl, he, Real.cos_sq']
    field_simp
    ring
  rw [hw]
  refine mul_pos (by positivity) (sub_pos.2 ?_)
  rw [div_lt_one (by positivity)]
  linarith

/-- For every `φ` between `1` and `π / 2` there is a parameter with which the profile satisfies the equation of the wave. -/
theorem exists_gap_eq_zero (hφ : 1 < φ) (hφ' : φ < Real.pi / 2) : ∃ m ∈ Ioo (0 : ℝ) 1, gap m φ = 0 :=
  intermediate_value_Ioo zero_le_one (gap_continuousOn (by linarith) hφ')
    ⟨gap_zero_neg hφ hφ', gap_one_pos (by linarith) hφ'⟩

theorem excess_le_time (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 ≤ φ) : excess m φ ≤ time m φ := by
  have hc := inv_root_continuous h0 h1
  refine intervalIntegral.integral_mono_on hφ (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hc.intervalIntegrable _ _) fun θ _ => ?_
  exact mul_le_of_le_one_left (inv_pos.2 (root_pos h0 h1 θ)).le (by linarith [sub_sin_pos h0 h1 θ])

theorem swing_bound {q β c d : ℝ} (hq : 1 ≤ q) (hb : 0 < β) (hc : 0 < c) (hcd : c ≤ d) (hd1 : d ≤ 1) (hc1 : c ≤ 1 / 40)
    (hcq : c * (40 * q) ≤ 1) (hβ : 8 * q ≤ β)
    (h : β * (c ^ 2 + d ^ 2 - c ^ 2 * d ^ 2) ≤ (β + 1) * (2 * (c * d))) :
    q * (d - c + c * d) ^ 2 ≤ c ^ 2 + d ^ 2 - c ^ 2 * d ^ 2 := by
  have hd : 0 < d := hc.trans_le hcd
  have hcd2 : c * d ≤ d ^ 2 := by nlinarith
  have a1 : β * (d - c) ^ 2 ≤ 2 * (c * d) + β * (c ^ 2 * d ^ 2) := by linarith
  have a2 : (d - c + c * d) ^ 2 ≤ 2 * (d - c) ^ 2 + 2 * (c ^ 2 * d ^ 2) := by linarith [sq_nonneg (d - c - c * d)]
  have a3 : β * (d - c + c * d) ^ 2 ≤ 4 * d ^ 2 + 4 * (β * (c ^ 2 * d ^ 2)) := by
    have := mul_le_mul_of_nonneg_left a2 hb.le
    linarith
  have a4 : q * c ^ 2 ≤ 1 / 8 := by nlinarith
  have hβd : 0 ≤ β * d ^ 2 := by positivity
  have a5 := mul_le_mul_of_nonneg_right a4 hβd
  have a6 := mul_le_mul_of_nonneg_right hβ (sq_nonneg d)
  have a7 := mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hq)
  have a8 : β * (q * (d - c + c * d) ^ 2) ≤ β * d ^ 2 := by linarith
  have a9 : 0 ≤ c ^ 2 * (1 - d ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
  linarith [le_of_mul_le_mul_left a8 hb]

/-- **Large swings.** -/
theorem exists_large_swing (q : ℝ) : ∃ m ∈ Ioo (0 : ℝ) 1, ∃ φ, 0 < φ ∧ φ < Real.pi / 2 ∧ gap m φ = 0 ∧
    q * profile m φ (period m φ / 2) ≤ profile m φ (1 / 2) := by
  wlog hq : 1 ≤ q generalizing q
  · obtain ⟨m, hm, φ, h2, h3, h4, h5⟩ := this 1 le_rfl
    refine ⟨m, hm, φ, h2, h3, h4, le_trans ?_ h5⟩
    exact mul_le_mul_of_nonneg_right (not_le.1 hq).le (profile_pos hm.1.le hm.2 h2 h3 _).le
  set δ := Real.exp (-(8 * q)) / 5 with hδ
  have hδ0 : 0 < δ := by positivity
  have hexp : Real.exp (-(8 * q)) * (8 * q) ≤ 1 := by
    have h1 := Real.add_one_le_exp (8 * q)
    calc Real.exp (-(8 * q)) * (8 * q) ≤ Real.exp (-(8 * q)) * Real.exp (8 * q) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have hδ1 : δ * (40 * q) ≤ 1 := by rw [hδ]; linarith
  have hδ2 : δ ≤ 1 / 40 := by nlinarith
  have hpi := Real.pi_gt_three
  have hφ : 1 < Real.pi / 2 - δ := by linarith
  have hφ' : Real.pi / 2 - δ < Real.pi / 2 := by linarith
  obtain ⟨m, hm, hgap⟩ := exists_gap_eq_zero hφ hφ'
  have h0 := hm.1.le
  have h1 := hm.2
  refine ⟨m, hm, _, by linarith, hφ', hgap, ?_⟩
  have hφ0 : 0 < Real.pi / 2 - δ := by linarith
  have hcδ : Real.cos (Real.pi / 2 - δ) ≤ δ := by rw [Real.cos_pi_div_two_sub]; exact Real.sin_le hδ0.le
  set φ := Real.pi / 2 - δ with hφd
  obtain ⟨hs, he, hb⟩ := shape_pos h0 h1 hφ0 hφ'
  have hd := root_pos h0 h1 φ
  have hc : 0 < Real.cos φ := pos_of_mul_pos_left he hd.le
  have hcd := (cos_lt_root h0 h1 hφ0 hφ').le
  have hd1 := root_le_one h0 φ
  have hs1 := Real.sin_le_one φ
  have hbφ : 1 < time m φ := hφ.trans_le (le_time h0 h1 hφ0.le)
  have hlevel : level m φ ≤ time m φ + 1 := by
    have h2 := mul_le_mul_of_nonneg_left (excess_le_time h0 h1 hφ0.le) hb.le
    rw [gap] at hgap
    by_contra h
    nlinarith [not_le.1 h]
  rw [level_eq h0 h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hlevel
  have hdsq : root m φ ^ 2 = 1 - m * Real.sin φ ^ 2 := root_sq h0 h1 φ
  have h3 : time m φ * (Real.cos φ ^ 2 + root m φ ^ 2 - Real.cos φ ^ 2 * root m φ ^ 2) ≤
      (time m φ + 1) * (2 * (Real.cos φ * root m φ)) :=
    hlevel.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have h4 : root m φ ≤ 4 * Real.cos φ := by
    have h5 : Real.cos φ ^ 2 + root m φ ^ 2 - Real.cos φ ^ 2 * root m φ ^ 2 ≤ 4 * (Real.cos φ * root m φ) := by
      have h6 : (time m φ + 1) * (2 * (Real.cos φ * root m φ)) ≤ time m φ * (4 * (Real.cos φ * root m φ)) := by nlinarith
      exact le_of_mul_le_mul_left (h3.trans h6) hb
    have h7 : 0 ≤ Real.cos φ ^ 2 * (1 - root m φ ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    have h8 : root m φ * root m φ ≤ root m φ * (4 * Real.cos φ) := by nlinarith
    exact le_of_mul_le_mul_left h8 hd
  have htime : 8 * q ≤ time m φ := by
    have hden : ∀ θ ∈ Icc 0 φ, 0 < Real.pi / 2 + 4 * δ - θ := fun θ hθ => by linarith [hθ.2]
    have hint : ∫ θ in 0..φ, (Real.pi / 2 + 4 * δ - θ)⁻¹ = Real.log ((Real.pi / 2 + 4 * δ) / (5 * δ)) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => x⁻¹), sub_zero, integral_inv_of_pos (by linarith [hden φ ⟨hφ0.le, le_rfl⟩])
        (by linarith)]
      congr 2
      rw [hφd]; ring
    have h9 : 8 * q ≤ Real.log ((Real.pi / 2 + 4 * δ) / (5 * δ)) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity), hδ,
        show Real.exp (8 * q) * (5 * (Real.exp (-(8 * q)) / 5)) = Real.exp (8 * q) * Real.exp (-(8 * q)) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [Real.exp_pos (-(8 * q))]
    refine h9.trans (hint ▸ intervalIntegral.integral_mono_on hφ0.le ?_
      ((inv_root_continuous h0 h1).intervalIntegrable _ _) fun θ hθ => ?_)
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun θ hθ => ?_)
      rw [uIcc_of_le hφ0.le] at hθ
      exact (hden θ hθ).ne'
    · refine inv_anti₀ (root_pos h0 h1 θ) ?_
      have h10 := hc.le.trans (cos_mono hφ' hθ)
      have h11 : Real.cos θ ≤ Real.pi / 2 - θ := by
        rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le (by linarith [hθ.2])
      have h12 : root m θ ≤ Real.cos θ + root m φ := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [add_sq, hdsq, Real.cos_sq']
        have h13 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one φ) h0
        have h14 := mul_nonneg (mul_nonneg zero_le_two h10) hd.le
        have h15 := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 (Real.sin_sq_le_one θ))
        nlinarith
      linarith
  rw [profile_half h0 h1, level_eq h0 h1, profile_low h0 h1 hφ0 hφ', ← mul_assoc, mul_comm q, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact swing_bound hq hb hc hcd hd1 (hcδ.trans hδ2) (by nlinarith) htime h3

end SIRS.FixedProtection
