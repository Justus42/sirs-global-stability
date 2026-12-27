module

public import Mathlib

@[expose] public section

/-!
# The distribution with the least variation

The density `π (1 - x) sin (π x)` on `[0, 1]`: total mass `1`, mean `4 / π²`, second moment `2 / π²`, and the mean of `sin (ω x)`
is nonnegative for every `ω > 0`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.ProtectionSpread

/-- The density on `[0, 1]`. -/
noncomputable def sharpDensity (x : ℝ) : ℝ := Real.pi * (1 - x) * Real.sin (Real.pi * x)

/-- The distribution with this density. -/
noncomputable def sharp : Measure ℝ := (volume.restrict (Ioc 0 1)).withDensity fun x => ENNReal.ofReal (sharpDensity x)

lemma sharpDensity_nonneg {x : ℝ} (h : x ∈ Ioc (0 : ℝ) 1) : 0 ≤ sharpDensity x :=
  mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith [h.2]))
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h.1.le) (by nlinarith [h.2, Real.pi_pos]))

lemma sharpDensity_continuous : Continuous sharpDensity := by unfold sharpDensity; fun_prop

lemma integral_sharp (f : ℝ → ℝ) : ∫ x, f x ∂sharp = ∫ x in (0 : ℝ)..1, sharpDensity x * f x := by
  rw [sharp, integral_withDensity_eq_integral_toReal_smul (by unfold sharpDensity; fun_prop) (by simp),
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp [ENNReal.toReal_ofReal (sharpDensity_nonneg hx)]

lemma integral_poly {F f : ℝ → ℝ} (h : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) :
    ∫ x in (0 : ℝ)..1, f x = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hf.intervalIntegrable _ _)

lemma hasDerivAt_sin_mul (a x : ℝ) : HasDerivAt (fun x => Real.sin (a * x)) (a * Real.cos (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).sin

lemma hasDerivAt_cos_mul (a x : ℝ) : HasDerivAt (fun x => Real.cos (a * x)) (-(a * Real.sin (a * x))) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).cos

lemma sharp_mass : ∫ x in (0 : ℝ)..1, sharpDensity x = 1 := by
  have hp := Real.pi_ne_zero
  rw [integral_poly (F := fun x => -(1 - x) * Real.cos (Real.pi * x) - Real.sin (Real.pi * x) / Real.pi) (fun x => ?_)
    sharpDensity_continuous]
  · simp
  · have h1 := (((hasDerivAt_id x).const_sub 1).neg.mul (hasDerivAt_cos_mul Real.pi x)).sub
      ((hasDerivAt_sin_mul Real.pi x).div_const Real.pi)
    refine h1.congr_deriv ?_
    simp only [sharpDensity, id, Pi.neg_apply]
    field_simp
    ring

lemma sharp_mean : ∫ x in (0 : ℝ)..1, sharpDensity x * x = 4 / Real.pi ^ 2 := by
  have hp := Real.pi_ne_zero
  rw [integral_poly (F := fun x => -(x - x ^ 2) * Real.cos (Real.pi * x) + (1 - 2 * x) * Real.sin (Real.pi * x) / Real.pi -
    2 / Real.pi ^ 2 * Real.cos (Real.pi * x)) (fun x => ?_) (by have := sharpDensity_continuous; fun_prop)]
  · simp; ring
  · have h1 := ((((hasDerivAt_id x).sub (hasDerivAt_pow 2 x)).neg.mul (hasDerivAt_cos_mul Real.pi x)).add
      ((((hasDerivAt_id x).const_mul 2).const_sub 1).mul (hasDerivAt_sin_mul Real.pi x) |>.div_const Real.pi)).sub
      ((hasDerivAt_cos_mul Real.pi x).const_mul (2 / Real.pi ^ 2))
    refine h1.congr_deriv ?_
    simp only [sharpDensity, id, Pi.neg_apply, Pi.sub_apply]
    field_simp
    push_cast
    ring

lemma sharp_second : ∫ x in (0 : ℝ)..1, sharpDensity x * x ^ 2 = 2 / Real.pi ^ 2 := by
  have hp := Real.pi_ne_zero
  rw [integral_poly (F := fun x => -(x ^ 2 - x ^ 3) * Real.cos (Real.pi * x) +
    (2 * x - 3 * x ^ 2) * Real.sin (Real.pi * x) / Real.pi + (2 - 6 * x) * Real.cos (Real.pi * x) / Real.pi ^ 2 +
    6 / Real.pi ^ 3 * Real.sin (Real.pi * x)) (fun x => ?_) (by have := sharpDensity_continuous; fun_prop)]
  · simp; ring
  · have h1 := (((((hasDerivAt_pow 2 x).sub (hasDerivAt_pow 3 x)).neg.mul (hasDerivAt_cos_mul Real.pi x)).add
      (((((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 3)).mul
        (hasDerivAt_sin_mul Real.pi x)).div_const Real.pi)).add
      ((((hasDerivAt_id x).const_mul 6).const_sub 2).mul (hasDerivAt_cos_mul Real.pi x) |>.div_const (Real.pi ^ 2))).add
      ((hasDerivAt_sin_mul Real.pi x).const_mul (6 / Real.pi ^ 3))
    refine h1.congr_deriv ?_
    simp only [sharpDensity, id, Pi.neg_apply, Pi.sub_apply]
    field_simp
    push_cast
    ring

/-- The cosine transform of the triangle. -/
lemma triangle (a : ℝ) (ha : a ≠ 0) : ∫ x in (0 : ℝ)..1, (1 - x) * Real.cos (a * x) = (1 - Real.cos a) / a ^ 2 := by
  rw [integral_poly (F := fun x => (1 - x) * Real.sin (a * x) / a - Real.cos (a * x) / a ^ 2) (fun x => ?_) (by fun_prop)]
  · simp; ring
  · have h1 := ((((hasDerivAt_id x).const_sub 1).mul (hasDerivAt_sin_mul a x)).div_const a).sub
      ((hasDerivAt_cos_mul a x).div_const (a ^ 2))
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp
    ring

lemma sharp_sine {ω : ℝ} (hω : 0 < ω) : 0 ≤ ∫ x in (0 : ℝ)..1, sharpDensity x * Real.sin (ω * x) := by
  have hp := Real.pi_pos
  have e : ∀ x, sharpDensity x * Real.sin (ω * x) =
      Real.pi / 2 * ((1 - x) * Real.cos ((Real.pi - ω) * x)) - Real.pi / 2 * ((1 - x) * Real.cos ((Real.pi + ω) * x)) := by
    intro x
    rw [sub_mul Real.pi, add_mul Real.pi, Real.cos_sub, Real.cos_add, sharpDensity]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, triangle (Real.pi + ω) (by positivity), ← mul_sub]
  refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
  have hc : Real.cos (Real.pi + ω) = -Real.cos ω := by rw [add_comm, Real.cos_add_pi]
  rcases eq_or_ne ω Real.pi with rfl | h
  · have : Real.cos (Real.pi + Real.pi) = 1 := by rw [← two_mul, Real.cos_two_pi]
    rw [this]
    simp only [sub_self, zero_div]
    exact intervalIntegral.integral_nonneg zero_le_one fun x hx => by simp [hx.2]
  · rw [triangle _ (sub_ne_zero.2 h.symm), Real.cos_pi_sub, hc]
    have h1 : 0 < (Real.pi - ω) ^ 2 := by have := sub_ne_zero.2 h.symm; positivity
    have h2 := Real.neg_one_le_cos ω
    apply div_le_div_of_nonneg_left (by linarith) h1
    nlinarith

end SIRS.ProtectionSpread
