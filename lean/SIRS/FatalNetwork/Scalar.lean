module

public import SIRS.VaccinatedNetwork.City

@[expose] public section

/-!
# Inequalities for the logarithm

Used in the inequalities for one city, `SIRS/FatalNetwork/EndZero.lean` and `SIRS/FatalNetwork/EndTop.lean`.
Here `hfun q = q - 1 - log q`.
-/

open Real

namespace SIRS.FatalNetwork

/-- `1 - 1 / x ≤ log x`, with a bound for `1 / x`. -/
theorem log_ge_of_mul {x r : ℝ} (hx : 0 < x) (h : 1 ≤ r * x) : 1 - r ≤ log x := by
  have h1 := one_sub_inv_le_log_of_pos hx
  have h2 : x⁻¹ ≤ r := by rw [inv_le_iff_one_le_mul₀ hx]; exact h
  linarith

theorem log_ge_of_mul_lt {x r : ℝ} (hx : 0 < x) (h : 1 < r * x) : 1 - r < log x := by
  have h1 := one_sub_inv_le_log_of_pos hx
  have h2 : x⁻¹ < r := by rw [inv_lt_iff_one_lt_mul₀ hx]; exact h
  linarith

/-- The tangent of `-log` at the point `c`. -/
theorem neg_log_tangent {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : -log c + 1 - x / c ≤ -log x := by
  have h := log_le_sub_one_of_pos (div_pos hx hc)
  rw [log_div hx.ne' hc.ne'] at h
  linarith

theorem neg_log_one_sub_ge {g : ℝ} (h0 : 0 ≤ g) (h1 : g < 1) : 2 * g / (2 - g) ≤ -log (1 - g) := by
  have h2 : 0 < 1 - g := by linarith
  have h := le_log_one_add_of_nonneg (div_nonneg h0 h2.le)
  have h3 : 1 + g / (1 - g) = (1 - g)⁻¹ := by field_simp; ring
  rw [h3, log_inv] at h
  refine le_trans (le_of_eq ?_) h
  have : 0 < 2 - g := by linarith
  have : 0 < g + 2 * (1 - g) := by linarith
  field_simp
  ring

theorem neg_log_one_sub_gt {g : ℝ} (h0 : 0 < g) (h1 : g < 1) : g + g ^ 2 / 2 < -log (1 - g) := by
  refine lt_of_lt_of_le ?_ (neg_log_one_sub_ge h0.le h1)
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [pow_pos h0 3]

theorem neg_log_one_sub_add_log {g : ℝ} (h0 : 0 < g) (h1 : g < 1) :
    2 * g < -log (1 - g) + log (1 + g) := by
  have h2 := neg_log_one_sub_ge h0.le h1
  have h3 := le_log_one_add_of_nonneg h0.le
  have h4 : 2 * g < 2 * g / (2 - g) + 2 * g / (g + 2) := by
    rw [div_add_div _ _ (by linarith) (by linarith), lt_div_iff₀ (by nlinarith)]
    nlinarith [pow_pos h0 3]
  linarith

theorem hfun_one_add {X : ℝ} : hfun (1 + X) = X - log (1 + X) := by unfold hfun; ring

theorem hfun_one_add_le {X : ℝ} (h0 : 0 ≤ X) : hfun (1 + X) ≤ X ^ 2 / 2 := by
  have h := le_log_one_add_of_nonneg h0
  have h1 : X - X ^ 2 / 2 ≤ 2 * X / (X + 2) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg h0 3]
  rw [hfun_one_add]; linarith

theorem hfun_one_add_mono {X Y : ℝ} (h0 : 0 ≤ X) (h : X ≤ Y) : hfun (1 + X) ≤ hfun (1 + Y) :=
  VaccinatedNetwork.hfun_mono (by linarith) (by linarith)

/-- `hfun (1 + X)` grows at most at the rate `1`. -/
theorem hfun_one_add_add_le {X d : ℝ} (h0 : 0 ≤ X) (hd : 0 ≤ d) :
    hfun (1 + (X + d)) ≤ hfun (1 + X) + d := by
  rw [hfun_one_add, hfun_one_add]
  have := log_le_log (by linarith : 0 < 1 + X) (by linarith : 1 + X ≤ 1 + (X + d))
  linarith

theorem hfun_inv_eq {s : ℝ} : hfun (1 / s) = 1 / s - 1 + log s := by
  rw [hfun, one_div, log_inv]; ring

/-- A quadratic concave function that is positive at two points is positive between them. -/
theorem concave_pos {A B C x y z : ℝ} (hC : 0 ≤ C) (h1 : 0 < A + B * x - C * x ^ 2)
    (h2 : 0 < A + B * y - C * y ^ 2) (hx : x ≤ z) (hy : z ≤ y) : 0 < A + B * z - C * z ^ 2 := by
  rcases eq_or_lt_of_le (hx.trans hy) with h | h
  · have : z = x := by linarith
    rw [this]; exact h1
  · have h3 : (y - x) * (A + B * z - C * z ^ 2) = (y - z) * (A + B * x - C * x ^ 2)
        + (z - x) * (A + B * y - C * y ^ 2) + C * (y - x) * ((y - z) * (z - x)) := by ring
    have h4 : 0 < (y - x) * (A + B * z - C * z ^ 2) := by
      rw [h3]
      have h5 := mul_nonneg (mul_nonneg hC (sub_pos.2 h).le) (mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hx))
      rcases eq_or_lt_of_le hx with h6 | h6
      · have h7 := mul_pos (sub_pos.2 (h6 ▸ h)) h1
        have h8 := mul_nonneg (sub_nonneg.2 hx) h2.le
        linarith
      · have h7 := mul_nonneg (sub_nonneg.2 hy) h1.le
        have h8 := mul_pos (sub_pos.2 h6) h2
        linarith
    exact (mul_pos_iff_of_pos_left (sub_pos.2 h)).1 h4

end SIRS.FatalNetwork
