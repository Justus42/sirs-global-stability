module

public import Mathlib

@[expose] public section

/-!
# The elliptic function `sn`

For a parameter `m ∈ [0, 1)`: `time m φ` is the integral of `1 / √(1 - m sin² θ)` from `0` to `φ`, `angle m` is its inverse
function, `sn m = sin ∘ angle m` and `cd m` is the derivative of `sn m` (the product `cn * dn`). `sn_add` is the addition theorem.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.FixedProtection

/-- `√(1 - m sin² θ)` -/
noncomputable def root (m θ : ℝ) : ℝ := √(1 - m * Real.sin θ ^ 2)

/-- The incomplete elliptic integral of the first kind. -/
noncomputable def time (m φ : ℝ) : ℝ := ∫ θ in 0..φ, (root m θ)⁻¹

section

variable {m : ℝ}

theorem sub_sin_pos (h0 : 0 ≤ m) (h1 : m < 1) (θ : ℝ) : 0 < 1 - m * Real.sin θ ^ 2 := by
  nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]

theorem root_pos (h0 : 0 ≤ m) (h1 : m < 1) (θ : ℝ) : 0 < root m θ := Real.sqrt_pos.2 (sub_sin_pos h0 h1 θ)

theorem root_sq (h0 : 0 ≤ m) (h1 : m < 1) (θ : ℝ) : root m θ ^ 2 = 1 - m * Real.sin θ ^ 2 :=
  Real.sq_sqrt (sub_sin_pos h0 h1 θ).le

theorem root_le_one (h0 : 0 ≤ m) (θ : ℝ) : root m θ ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [mul_nonneg h0 (sq_nonneg (Real.sin θ))])

theorem root_continuous (m : ℝ) : Continuous (root m) := by unfold root; fun_prop

theorem inv_root_continuous (h0 : 0 ≤ m) (h1 : m < 1) : Continuous fun θ => (root m θ)⁻¹ :=
  (root_continuous m).inv₀ fun θ => (root_pos h0 h1 θ).ne'

theorem time_deriv (h0 : 0 ≤ m) (h1 : m < 1) (φ : ℝ) : HasDerivAt (time m) (root m φ)⁻¹ φ :=
  (inv_root_continuous h0 h1).integral_hasStrictDerivAt 0 φ |>.hasDerivAt

theorem time_continuous (h0 : 0 ≤ m) (h1 : m < 1) : Continuous (time m) :=
  continuous_iff_continuousAt.2 fun φ => (time_deriv h0 h1 φ).continuousAt

theorem time_strictMono (h0 : 0 ≤ m) (h1 : m < 1) : StrictMono (time m) :=
  strictMono_of_hasDerivAt_pos (time_deriv h0 h1) fun φ => inv_pos.2 (root_pos h0 h1 φ)

@[simp] theorem time_zero : time m 0 = 0 := by simp [time]

theorem time_neg (φ : ℝ) : time m (-φ) = -time m φ := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := φ) fun θ => (root m θ)⁻¹
  rw [neg_zero] at h
  have e : ∀ θ, root m (-θ) = root m θ := fun θ => by simp [root]
  simp only [e] at h
  unfold time
  rw [h, intervalIntegral.integral_symm]

theorem le_time (h0 : 0 ≤ m) (h1 : m < 1) {φ : ℝ} (hφ : 0 ≤ φ) : φ ≤ time m φ := by
  have h : ∫ _ in 0..φ, (1 : ℝ) ≤ time m φ :=
    intervalIntegral.integral_mono_on hφ (by simp) ((inv_root_continuous h0 h1).intervalIntegrable _ _)
      fun θ _ => (one_le_inv₀ (root_pos h0 h1 θ)).2 (root_le_one h0 θ)
  simpa using h

theorem time_add_pi (h0 : 0 ≤ m) (h1 : m < 1) (φ : ℝ) : time m (φ + Real.pi) = time m φ + time m Real.pi := by
  have hc := inv_root_continuous h0 h1
  have e : ∀ θ, root m (θ + Real.pi) = root m θ := fun θ => by simp [root, Real.sin_add_pi]
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := φ) (fun θ => (root m θ)⁻¹) Real.pi
  simp only [e, zero_add] at h
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 Real.pi)
    (hc.intervalIntegrable Real.pi (φ + Real.pi))
  unfold time
  linarith

theorem time_pi (h0 : 0 ≤ m) (h1 : m < 1) : time m Real.pi = 2 * time m (Real.pi / 2) := by
  have h := time_add_pi h0 h1 (-(Real.pi / 2))
  rw [time_neg, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h
  linarith

theorem time_surjective (h0 : 0 ≤ m) (h1 : m < 1) : Function.Surjective (time m) := by
  refine (time_continuous h0 h1).surjective ?_ ?_
  · exact tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun φ hφ => le_time h0 h1 hφ) tendsto_id
  · refine tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono fun φ hφ => ?_) tendsto_id
    have := le_time h0 h1 (neg_nonneg.2 hφ)
    rw [time_neg] at this
    simpa using this

/-- The inverse function of `time m`. -/
noncomputable def angle (m : ℝ) : ℝ → ℝ := Function.invFun (time m)

theorem time_angle (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : time m (angle m u) = u :=
  Function.invFun_eq (time_surjective h0 h1 u)

theorem angle_time (h0 : 0 ≤ m) (h1 : m < 1) (φ : ℝ) : angle m (time m φ) = φ :=
  (time_strictMono h0 h1).injective (time_angle h0 h1 _)

theorem angle_continuous (h0 : 0 ≤ m) (h1 : m < 1) : Continuous (angle m) := by
  have hm : StrictMono (angle m) := fun a b hab => by
    rw [← (time_strictMono h0 h1).lt_iff_lt, time_angle h0 h1, time_angle h0 h1]; exact hab
  exact hm.monotone.continuous_of_surjective fun φ => ⟨_, angle_time h0 h1 φ⟩

theorem angle_deriv (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : HasDerivAt (angle m) (root m (angle m u)) u := by
  have h := HasDerivAt.of_local_left_inverse (angle_continuous h0 h1).continuousAt (time_deriv h0 h1 (angle m u))
    (inv_pos.2 (root_pos h0 h1 _)).ne' (Eventually.of_forall (time_angle h0 h1))
  rwa [inv_inv] at h

/-- The elliptic function `sn`. -/
noncomputable def sn (m u : ℝ) : ℝ := Real.sin (angle m u)

/-- The product `cn * dn`, the derivative of `sn`. -/
noncomputable def cd (m u : ℝ) : ℝ := Real.cos (angle m u) * root m (angle m u)

theorem sn_deriv (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : HasDerivAt (sn m) (cd m u) u :=
  (Real.hasDerivAt_sin _).comp u (angle_deriv h0 h1 u)

theorem root_deriv (h0 : 0 ≤ m) (h1 : m < 1) (θ : ℝ) :
    HasDerivAt (root m) (-(m * Real.sin θ * Real.cos θ) / root m θ) θ := by
  have h := (((Real.hasDerivAt_sin θ).pow 2).const_mul m).const_sub 1 |>.sqrt (sub_sin_pos h0 h1 θ).ne'
  refine h.congr_deriv ?_
  have := (root_pos h0 h1 θ).ne'
  change _ / (2 * root m θ) = _
  field_simp
  simp
  ring

theorem cd_deriv (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : HasDerivAt (cd m) (-(1 + m) * sn m u + 2 * m * sn m u ^ 3) u := by
  have h := ((Real.hasDerivAt_cos _).comp u (angle_deriv h0 h1 u)).mul
    ((root_deriv h0 h1 _).comp u (angle_deriv h0 h1 u))
  refine h.congr_deriv ?_
  have h2 := (root_pos h0 h1 (angle m u)).ne'
  have h3 := root_sq h0 h1 (angle m u)
  have h4 := Real.sin_sq_add_cos_sq (angle m u)
  simp only [Function.comp, sn]
  rw [div_mul_cancel₀ _ h2]
  linear_combination (-Real.sin (angle m u)) * h3 - m * Real.sin (angle m u) * h4

theorem cd_sq (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : cd m u ^ 2 = (1 - sn m u ^ 2) * (1 - m * sn m u ^ 2) := by
  rw [cd, mul_pow, root_sq h0 h1, Real.cos_sq', sn]

theorem sn_sq_le (m u : ℝ) : sn m u ^ 2 ≤ 1 := Real.sin_sq_le_one _

theorem sn_time (h0 : 0 ≤ m) (h1 : m < 1) (φ : ℝ) : sn m (time m φ) = Real.sin φ := by rw [sn, angle_time h0 h1]

theorem cd_time (h0 : 0 ≤ m) (h1 : m < 1) (φ : ℝ) : cd m (time m φ) = Real.cos φ * root m φ := by
  rw [cd, angle_time h0 h1]

theorem angle_zero (h0 : 0 ≤ m) (h1 : m < 1) : angle m 0 = 0 := by simpa using angle_time h0 h1 0

theorem sn_zero (h0 : 0 ≤ m) (h1 : m < 1) : sn m 0 = 0 := by rw [sn, angle_zero h0 h1, Real.sin_zero]

theorem cd_zero (h0 : 0 ≤ m) (h1 : m < 1) : cd m 0 = 1 := by simp [cd, angle_zero h0 h1, root]

theorem angle_neg (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : angle m (-u) = -angle m u := by
  apply (time_strictMono h0 h1).injective
  rw [time_angle h0 h1, time_neg, time_angle h0 h1]

theorem sn_neg (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : sn m (-u) = -sn m u := by
  rw [sn, angle_neg h0 h1, Real.sin_neg, sn]

theorem cd_neg (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : cd m (-u) = cd m u := by
  simp [cd, angle_neg h0 h1, root]

theorem sn_add_half (h0 : 0 ≤ m) (h1 : m < 1) (u : ℝ) : sn m (u + time m Real.pi) = -sn m u := by
  have h : angle m (u + time m Real.pi) = angle m u + Real.pi := by
    apply (time_strictMono h0 h1).injective
    rw [time_angle h0 h1, time_add_pi h0 h1, time_angle h0 h1]
  rw [sn, h, Real.sin_add_pi, sn]

theorem one_sub_pos (h0 : 0 ≤ m) (h1 : m < 1) (u v : ℝ) : 0 < 1 - m * sn m u ^ 2 * sn m v ^ 2 := by
  have h2 : sn m u ^ 2 * sn m v ^ 2 ≤ 1 := by nlinarith [sn_sq_le m u, sn_sq_le m v, sq_nonneg (sn m u), sq_nonneg (sn m v)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]

/-- **The addition theorem.** -/
theorem sn_add (h0 : 0 ≤ m) (h1 : m < 1) (u v : ℝ) :
    sn m (u + v) * (1 - m * sn m u ^ 2 * sn m v ^ 2) = sn m u * cd m v + sn m v * cd m u := by
  set w := u + v with hw
  let N : ℝ → ℝ := fun u => sn m u * cd m (w - u) + sn m (w - u) * cd m u
  let D : ℝ → ℝ := fun u => 1 - m * sn m u ^ 2 * sn m (w - u) ^ 2
  have hD : ∀ u, 0 < D u := fun u => one_sub_pos h0 h1 _ _
  have hin : ∀ u : ℝ, HasDerivAt (fun u => w - u) (-1) u := fun u => (hasDerivAt_id u).const_sub w
  have hd : ∀ u, HasDerivAt (fun u => N u / D u) 0 u := fun u => by
    have a := sn_deriv h0 h1 u
    have b := cd_deriv h0 h1 u
    have a' := (sn_deriv h0 h1 (w - u)).comp u (hin u)
    have b' := (cd_deriv h0 h1 (w - u)).comp u (hin u)
    have hN := (a.mul b').add (a'.mul b)
    have hE := (((a.pow 2).const_mul m).mul (a'.pow 2)).const_sub 1
    refine (hN.div hE (hD u).ne').congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    have e1 := cd_sq h0 h1 u
    have e2 := cd_sq h0 h1 (w - u)
    simp only [Function.comp, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    generalize sn m u = A at *
    generalize sn m (w - u) = B at *
    generalize cd m u = a at *
    generalize cd m (w - u) = b at *
    push_cast
    linear_combination 2 * m * A * B * (B ^ 2 * e1 - A ^ 2 * e2)
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) u 0
  have e : w - u = v := by rw [hw]; ring
  simp only [N, D, e, sub_zero, sn_zero h0 h1, cd_zero h0 h1] at hc
  rw [div_eq_iff (one_sub_pos h0 h1 u v).ne'] at hc
  rw [hc]
  simp

end

end SIRS.FixedProtection
