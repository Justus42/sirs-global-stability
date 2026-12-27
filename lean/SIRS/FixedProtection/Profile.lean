module

public import SIRS.FixedProtection.Elliptic

@[expose] public section

/-!
# The profile of the wave

`profile m φ` is an explicit positive function `U` with period `2 * K / time m φ`, and
`U t - ∫ s in t..t + 1, U s * U (s - 1) = gap m φ` for all `t`. So for `gap m φ = 0` it satisfies the equation of the wave.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.FixedProtection

/-- The part of the profile that does not depend on time. -/
noncomputable def level (m φ : ℝ) : ℝ :=
  time m φ * (1 - m * Real.sin φ ^ 4) / (2 * Real.sin φ * (Real.cos φ * root m φ))

/-- The profile of the wave. -/
noncomputable def profile (m φ t : ℝ) : ℝ :=
  level m φ - time m φ * m * Real.sin φ * (sn m (time m φ * (t - 1 / 2)) * sn m (time m φ * (t + 1 / 2)))

/-- The integral of `m sin² θ / √(1 - m sin² θ)` from `0` to `φ`. -/
noncomputable def excess (m φ : ℝ) : ℝ := ∫ θ in 0..φ, m * Real.sin θ ^ 2 * (root m θ)⁻¹

/-- The constant by which the profile misses the equation of the wave. -/
noncomputable def gap (m φ : ℝ) : ℝ := level m φ - level m φ ^ 2 + time m φ * excess m φ

variable {m φ : ℝ}

theorem sn_step (h0 : 0 ≤ m) (h1 : m < 1) (w : ℝ) :
    sn m (w + time m φ) * (1 - m * Real.sin φ ^ 2 * sn m w ^ 2) =
      sn m w * (Real.cos φ * root m φ) + Real.sin φ * cd m w := by
  have h := sn_add h0 h1 w (time m φ)
  rw [sn_time h0 h1, cd_time h0 h1] at h
  linarith

theorem sn_step_back (h0 : 0 ≤ m) (h1 : m < 1) (w : ℝ) :
    sn m (w - time m φ) * (1 - m * Real.sin φ ^ 2 * sn m w ^ 2) =
      sn m w * (Real.cos φ * root m φ) - Real.sin φ * cd m w := by
  have h := sn_add h0 h1 w (-time m φ)
  rw [sn_neg h0 h1, cd_neg h0 h1, sn_time h0 h1, cd_time h0 h1, ← sub_eq_add_neg] at h
  linarith

theorem step_pos (h0 : 0 ≤ m) (h1 : m < 1) (w : ℝ) : 0 < 1 - m * Real.sin φ ^ 2 * sn m w ^ 2 := by
  have h := one_sub_pos h0 h1 (time m φ) w
  rwa [sn_time h0 h1] at h

theorem ends_sq (h0 : 0 ≤ m) (h1 : m < 1) :
    (Real.cos φ * root m φ) ^ 2 = (1 - Real.sin φ ^ 2) * (1 - m * Real.sin φ ^ 2) := by
  rw [mul_pow, root_sq h0 h1, Real.cos_sq']

/-- The curve on which two values of `sn` at the distance `time m φ` lie. -/
theorem sn_curve (h0 : 0 ≤ m) (h1 : m < 1) (w : ℝ) :
    sn m w ^ 2 + sn m (w + time m φ) ^ 2 = Real.sin φ ^ 2 + 2 * (Real.cos φ * root m φ) * (sn m w * sn m (w + time m φ)) +
      m * Real.sin φ ^ 2 * sn m w ^ 2 * sn m (w + time m φ) ^ 2 := by
  have h := sn_step (φ := φ) h0 h1 w
  have hp := step_pos (φ := φ) h0 h1 w
  have he := ends_sq (φ := φ) h0 h1
  have hx := cd_sq h0 h1 w
  generalize sn m (w + time m φ) = y at *
  generalize sn m w = x at *
  generalize cd m w = a at *
  generalize Real.cos φ * root m φ = e at *
  generalize Real.sin φ = s at *
  have h2 : (1 - m * s ^ 2 * x ^ 2) *
      (x ^ 2 + y ^ 2 - (s ^ 2 + 2 * e * (x * y) + m * s ^ 2 * x ^ 2 * y ^ 2)) = 0 := by
    have h3 : (y * (1 - m * s ^ 2 * x ^ 2) - x * e) ^ 2 = s ^ 2 * a ^ 2 := by rw [h]; ring
    linear_combination h3 + s ^ 2 * hx - x ^ 2 * he
  linarith [(mul_eq_zero.1 h2).resolve_left hp.ne']

theorem shape_pos (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) :
    0 < Real.sin φ ∧ 0 < Real.cos φ * root m φ ∧ 0 < time m φ :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hφ (by linarith [Real.pi_pos]),
    mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'⟩) (root_pos h0 h1 φ),
    hφ.trans_le (le_time h0 h1 hφ.le)⟩

/-- The profile as a product. -/
theorem profile_eq (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (t : ℝ) :
    profile m φ t = time m φ / (2 * Real.sin φ * (Real.cos φ * root m φ)) *
      ((1 - m * Real.sin φ ^ 2 * sn m (time m φ * (t - 1 / 2)) ^ 2) *
        (1 - m * Real.sin φ ^ 2 * sn m (time m φ * (t + 1 / 2)) ^ 2)) := by
  obtain ⟨hs, he, hb⟩ := shape_pos h0 h1 hφ hφ'
  have h := sn_curve (φ := φ) h0 h1 (time m φ * (t - 1 / 2))
  rw [show time m φ * (t - 1 / 2) + time m φ = time m φ * (t + 1 / 2) by ring] at h
  unfold profile level
  generalize sn m (time m φ * (t - 1 / 2)) = x at *
  generalize sn m (time m φ * (t + 1 / 2)) = y at *
  generalize Real.cos φ * root m φ = e at *
  generalize Real.sin φ = s at *
  field_simp
  linear_combination m * s ^ 2 * h

theorem profile_pos (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (t : ℝ) : 0 < profile m φ t := by
  obtain ⟨hs, he, hb⟩ := shape_pos h0 h1 hφ hφ'
  rw [profile_eq h0 h1 hφ hφ']
  have := step_pos (φ := φ) h0 h1 (time m φ * (t - 1 / 2))
  have := step_pos (φ := φ) h0 h1 (time m φ * (t + 1 / 2))
  positivity

theorem profile_mul (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (t : ℝ) :
    profile m φ t * profile m φ (t - 1) =
      level m φ ^ 2 - time m φ ^ 2 * (m * sn m (time m φ * (t - 1 / 2)) ^ 2) := by
  obtain ⟨hs, he, hb⟩ := shape_pos h0 h1 hφ hφ'
  set w := time m φ * (t - 1 / 2) with hw
  have hy := sn_step (φ := φ) h0 h1 w
  have hz := sn_step_back (φ := φ) h0 h1 w
  have hx := cd_sq h0 h1 w
  have hE := ends_sq (φ := φ) h0 h1
  rw [profile_eq h0 h1 hφ hφ', profile_eq h0 h1 hφ hφ', ← hw,
    show time m φ * (t + 1 / 2) = w + time m φ by rw [hw]; ring,
    show time m φ * (t - 1 - 1 / 2) = w - time m φ by rw [hw]; ring,
    show time m φ * (t - 1 + 1 / 2) = w by rw [hw]; ring]
  have key : (1 - m * Real.sin φ ^ 2 * sn m w ^ 2) ^ 2 * ((1 - m * Real.sin φ ^ 2 * sn m (w + time m φ) ^ 2) *
      (1 - m * Real.sin φ ^ 2 * sn m (w - time m φ) ^ 2)) = (1 - m * Real.sin φ ^ 4) ^ 2 -
        4 * Real.sin φ ^ 2 * (Real.cos φ * root m φ) ^ 2 * m * sn m w ^ 2 := by
    have hp := step_pos (φ := φ) h0 h1 w
    generalize sn m (w + time m φ) = y at *
    generalize sn m (w - time m φ) = z at *
    generalize sn m w = x at *
    generalize cd m w = a at *
    generalize Real.cos φ * root m φ = e at *
    generalize Real.sin φ = s at *
    have hyz : y * z * (1 - m * s ^ 2 * x ^ 2) = x ^ 2 - s ^ 2 := by
      have h : (1 - m * s ^ 2 * x ^ 2) * (y * z * (1 - m * s ^ 2 * x ^ 2) - (x ^ 2 - s ^ 2)) = 0 := by
        have h2 : (y * (1 - m * s ^ 2 * x ^ 2)) * (z * (1 - m * s ^ 2 * x ^ 2)) = (x * e + s * a) * (x * e - s * a) := by
          rw [hy, hz]
        linear_combination h2 + x ^ 2 * hE - s ^ 2 * hx
      linarith [(mul_eq_zero.1 h).resolve_left hp.ne']
    have hy2 : (y * (1 - m * s ^ 2 * x ^ 2)) ^ 2 + (z * (1 - m * s ^ 2 * x ^ 2)) ^ 2 = 2 * x ^ 2 * e ^ 2 + 2 * s ^ 2 * a ^ 2 := by
      rw [hy, hz]; ring
    have h4 : (y * z * (1 - m * s ^ 2 * x ^ 2)) ^ 2 = (x ^ 2 - s ^ 2) ^ 2 := by rw [hyz]
    rw [hx, hE] at hy2
    rw [hE]
    linear_combination (-m * s ^ 2) * hy2 + m ^ 2 * s ^ 4 * h4
  unfold level
  generalize Real.cos φ * root m φ = e at *
  field_simp
  linear_combination key

theorem profile_deriv (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (t : ℝ) :
    HasDerivAt (profile m φ) (profile m φ t * (profile m φ (t + 1) - profile m φ (t - 1))) t := by
  obtain ⟨hs, he, hb⟩ := shape_pos h0 h1 hφ hφ'
  have i1 : HasDerivAt (fun t => time m φ * (t - 1 / 2)) (time m φ) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).sub_const (1 / 2)).const_mul (time m φ)
  have i2 : HasDerivAt (fun t => time m φ * (t + 1 / 2)) (time m φ) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).add_const (1 / 2)).const_mul (time m φ)
  have h := ((((sn_deriv h0 h1 _).comp t i1).mul ((sn_deriv h0 h1 _).comp t i2)).const_mul
    (time m φ * m * Real.sin φ)).const_sub (level m φ)
  refine h.congr_deriv ?_
  rw [profile_eq h0 h1 hφ hφ' t]
  simp only [profile, Function.comp]
  set w := time m φ * (t - 1 / 2) with hw
  rw [show time m φ * (t + 1 - 1 / 2) = w + time m φ by rw [hw]; ring,
    show time m φ * (t + 1 + 1 / 2) = w + time m φ + time m φ by rw [hw]; ring,
    show time m φ * (t + 1 / 2) = w + time m φ by rw [hw]; ring,
    show time m φ * (t - 1 - 1 / 2) = w - time m φ by rw [hw]; ring,
    show time m φ * (t - 1 + 1 / 2) = w by rw [hw]; ring]
  have hy := sn_step (φ := φ) h0 h1 w
  have hz := sn_step_back (φ := φ) h0 h1 w
  have hv := sn_step (φ := φ) h0 h1 (w + time m φ)
  have hx := sn_step_back (φ := φ) h0 h1 (w + time m φ)
  rw [add_sub_cancel_right] at hx
  generalize sn m (w + time m φ + time m φ) = v at *
  generalize sn m (w + time m φ) = y at *
  generalize sn m (w - time m φ) = z at *
  generalize sn m w = x at *
  generalize cd m w = a at *
  generalize cd m (w + time m φ) = b at *
  generalize Real.cos φ * root m φ = e at *
  generalize Real.sin φ = s at *
  generalize time m φ = β at *
  have e1 : z * (1 - m * s ^ 2 * x ^ 2) = 2 * x * e - y * (1 - m * s ^ 2 * x ^ 2) := by linarith
  have e2 : v * (1 - m * s ^ 2 * y ^ 2) = 2 * y * e - x * (1 - m * s ^ 2 * y ^ 2) := by linarith
  have e3 : s * a = y * (1 - m * s ^ 2 * x ^ 2) - x * e := by linarith
  have e4 : s * b = y * e - x * (1 - m * s ^ 2 * y ^ 2) := by linarith
  have key : (1 - m * s ^ 2 * x ^ 2) * (1 - m * s ^ 2 * y ^ 2) * (z * x - y * v) = -2 * e * (s * a * y + s * b * x) := by
    linear_combination x * (1 - m * s ^ 2 * y ^ 2) * e1 - y * (1 - m * s ^ 2 * x ^ 2) * e2 + 2 * e * y * e3 + 2 * e * x * e4
  field_simp
  linear_combination (-(β * m * s)) * key

theorem profile_continuous (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) : Continuous (profile m φ) :=
  continuous_iff_continuousAt.2 fun t => (profile_deriv h0 h1 hφ hφ' t).continuousAt

theorem sn_continuous (h0 : 0 ≤ m) (h1 : m < 1) : Continuous (sn m) :=
  continuous_iff_continuousAt.2 fun t => (sn_deriv h0 h1 t).continuousAt

/-- The integral of `m sn²`, written as an integral over the angle. -/
theorem integral_sn_sq (h0 : 0 ≤ m) (h1 : m < 1) (φ : ℝ) : ∫ u in 0..time m φ, m * sn m u ^ 2 = excess m φ := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := φ) (f := time m) (f' := fun θ => (root m θ)⁻¹)
    (g := fun u => m * sn m u ^ 2) (fun θ _ => time_deriv h0 h1 θ) (inv_root_continuous h0 h1).continuousOn
    (((sn_continuous h0 h1).pow 2).const_mul m)
  rw [time_zero] at h
  rw [← h]
  simp only [Function.comp, sn_time h0 h1, excess]

theorem profile_half (h0 : 0 ≤ m) (h1 : m < 1) : profile m φ (1 / 2) = level m φ := by
  rw [profile, sub_self, mul_zero, sn_zero h0 h1, zero_mul, mul_zero, sub_zero]

/-- **The equation of the wave**, up to a constant. -/
theorem profile_integral (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (t : ℝ) :
    profile m φ t - ∫ s in t..t + 1, profile m φ s * profile m φ (s - 1) = gap m φ := by
  have hU := profile_continuous h0 h1 hφ hφ'
  set g : ℝ → ℝ := fun s => profile m φ s * profile m φ (s - 1) with hg
  have hgc : Continuous g := hU.mul (hU.comp (continuous_id.sub continuous_const))
  have hprim : ∀ t, HasDerivAt (fun t => ∫ s in 0..t, g s) (g t) t := fun t =>
    (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have e : ∀ t, ∫ s in t..t + 1, g s = (∫ s in 0..t + 1, g s) - ∫ s in 0..t, g s := fun t =>
    (intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)).symm
  have hd : ∀ t, HasDerivAt (fun t => profile m φ t - ∫ s in t..t + 1, g s) 0 t := fun t => by
    simp only [e]
    have h2 : HasDerivAt (fun t => ∫ s in 0..t + 1, g s) (g (t + 1)) t := by
      simpa only [mul_one] using (hprim (t + 1)).comp_add_const t 1
    refine ((profile_deriv h0 h1 hφ hφ' t).sub (h2.sub (hprim t))).congr_deriv ?_
    simp only [hg, add_sub_cancel_right]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t (1 / 2)
  rw [hc, profile_half h0 h1]
  have h3 : ∫ s in (1 / 2 : ℝ)..1 / 2 + 1, g s = level m φ ^ 2 - time m φ * excess m φ := by
    have h4 : ∀ s, g s = level m φ ^ 2 - time m φ * (time m φ * (m * sn m (time m φ * s - time m φ * (1 / 2)) ^ 2)) :=
      fun s => by
        simp only [hg]
        rw [profile_mul h0 h1 hφ hφ', mul_sub]
        ring
    have hb := (shape_pos h0 h1 hφ hφ').2.2
    simp only [h4]
    have hcs : Continuous fun s => time m φ * (m * sn m (time m φ * s - time m φ * (1 / 2)) ^ 2) := by
      have := sn_continuous h0 h1
      fun_prop
    rw [intervalIntegral.integral_sub (by simp) ((hcs.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub (fun u => m * sn m u ^ 2) hb.ne']
    rw [sub_self, show time m φ * (1 / 2 + 1) - time m φ * (1 / 2) = time m φ by ring, integral_sn_sq h0 h1]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [h3, gap]
  ring

/-- The period of the profile. -/
noncomputable def period (m φ : ℝ) : ℝ := 2 * time m (Real.pi / 2) / time m φ

theorem profile_period (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (t : ℝ) :
    profile m φ (t + period m φ) = profile m φ t := by
  have hb := (shape_pos h0 h1 hφ hφ').2.2.ne'
  have e : ∀ a, time m φ * (t + period m φ + a) = time m φ * (t + a) + time m Real.pi := fun a => by
    rw [time_pi h0 h1, period]; field_simp; ring
  unfold profile
  rw [sub_eq_add_neg (t + period m φ), e, e, sn_add_half h0 h1, sn_add_half h0 h1, neg_mul_neg, ← sub_eq_add_neg]

theorem two_lt_period (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) : 2 < period m φ := by
  have hb := (shape_pos h0 h1 hφ hφ').2.2
  rw [period, lt_div_iff₀ hb]
  linarith [time_strictMono h0 h1 hφ']

theorem level_eq (h0 : 0 ≤ m) (h1 : m < 1) : level m φ = time m φ / (2 * Real.sin φ * (Real.cos φ * root m φ)) *
    (Real.cos φ ^ 2 + root m φ ^ 2 - Real.cos φ ^ 2 * root m φ ^ 2) := by
  have e : 1 - m * Real.sin φ ^ 4 = Real.cos φ ^ 2 + root m φ ^ 2 - Real.cos φ ^ 2 * root m φ ^ 2 := by
    rw [root_sq h0 h1, Real.cos_sq']; ring
  rw [level, e]; ring

theorem cos_lt_root (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) : Real.cos φ < root m φ := by
  have hs := (shape_pos h0 h1 hφ hφ').1
  refine lt_of_pow_lt_pow_left₀ 2 (root_pos h0 h1 φ).le ?_
  rw [root_sq h0 h1, Real.cos_sq']
  nlinarith [pow_pos hs 2]

/-- The value of the profile after half a period. -/
theorem profile_low (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) :
    profile m φ (period m φ / 2) = time m φ / (2 * Real.sin φ * (Real.cos φ * root m φ)) *
      (root m φ - Real.cos φ + Real.cos φ * root m φ) ^ 2 := by
  obtain ⟨hs, he, hb⟩ := shape_pos h0 h1 hφ hφ'
  have hK := time_pi h0 h1
  set v := time m φ * (period m φ / 2 - 1 / 2) with hv
  have e2 : time m φ * (period m φ / 2 + 1 / 2) = v + time m φ := by rw [hv]; ring
  have e3 : v + time m φ = -v + time m Real.pi := by
    rw [hv, hK, period]; field_simp; ring
  have e4 : sn m (v + time m φ) = sn m v := by rw [e3, sn_add_half h0 h1, sn_neg h0 h1, neg_neg]
  have hcurve := sn_curve (φ := φ) h0 h1 v
  have hle := sn_sq_le m v
  rw [profile_eq h0 h1 hφ hφ', ← hv, e2, e4]
  rw [e4] at hcurve
  have hr := root_sq h0 h1 φ
  have hc := Real.cos_sq' φ
  have hcd := cos_lt_root h0 h1 hφ hφ'
  have hcp : 0 < Real.cos φ := pos_of_mul_pos_left he (root_pos h0 h1 φ).le
  have hd1 := root_le_one h0 φ
  have key : 1 - m * Real.sin φ ^ 2 * sn m v ^ 2 = root m φ - Real.cos φ + Real.cos φ * root m φ := by
    generalize sn m v = x at *
    generalize root m φ = d at *
    generalize Real.cos φ = c at *
    generalize Real.sin φ = s at *
    have h2 : ((1 - d) * x ^ 2 - (1 - c)) * ((1 + d) * x ^ 2 - (1 + c)) = 0 := by
      linear_combination (-1) * hcurve - x ^ 4 * hr - hc
    rcases mul_eq_zero.1 h2 with h | h
    · nlinarith
    · linear_combination (-(1 - d)) * h - x ^ 2 * hr
  rw [key]
  ring

end SIRS.FixedProtection
