module

public import SIRS.Unordered.Scalar

@[expose] public section

/-!
# Inequalities in one variable for condition (Z)

Bounds for `h r = r - 1 - log r` and for the exponential function that are used in
`DoubleCell.lean`, `DoubleLoss.lean` and `DoubleCases.lean`. There `q > 0`, `v = 1 / q` and `t = log q`, so that
`h v = v - 1 + t`, `h (v ^ 2) = v ^ 2 - 1 + 2 * t` and `h (q ^ 2) = q ^ 2 - 1 - 2 * t`.
-/

open Set

namespace SIRS.Unified.Unordered.Double

/-! ### The logarithm -/

theorem log_upper {v : ℝ} (hv : 1 ≤ v) : 2 * v * Real.log v ≤ v ^ 2 - 1 := by
  have h0 : 0 < v := by linarith
  have h2 := Real.self_le_sinh_iff.2 (Real.log_nonneg hv)
  rw [Real.sinh_log h0] at h2
  have h3 : v * v⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * v)
  linarith

/-- `log q ≥ (q ^ 2 - 1) / (q ^ 2 + 1)`. -/
theorem log_lower {q : ℝ} (hq : 1 ≤ q) : q ^ 2 - 1 ≤ (q ^ 2 + 1) * Real.log q := by
  have h1 := Real.le_log_one_add_of_nonneg (x := q ^ 2 - 1) (by nlinarith)
  rw [show 1 + (q ^ 2 - 1) = q ^ 2 by ring, Real.log_pow, div_le_iff₀ (by nlinarith)] at h1
  push_cast at h1
  linarith

/-- `log q ≥ y + y ^ 2 / 2` for `y = 1 - 1 / q`. -/
theorem log_lower_two {q v : ℝ} (hq : 1 ≤ q) (hv : q * v = 1) :
    (1 - v) + (1 - v) ^ 2 / 2 ≤ Real.log q := by
  have h0 : 0 < q := by linarith
  have hv0 : 0 < v := pos_of_mul_pos_right (by rw [hv]; exact one_pos) h0.le
  have hv1 : v ≤ 1 := by nlinarith
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - v)
    (by rw [abs_lt]; constructor <;> linarith)
  have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by
    have : 0 ≤ 1 - v := by linarith
    positivity) h1
  have h3 : Real.log q = -Real.log (1 - (1 - v)) := by
    rw [sub_sub_cancel, ← Real.log_inv, eq_inv_of_mul_eq_one_left hv]
  rw [h3]
  refine le_trans (le_of_eq ?_) h2
  norm_num [Finset.sum_range_succ]

/-! ### Bounds for `h`

`H = h (1 / q ^ 2) = v ^ 2 - 1 + 2 * t` and `H' = h (q ^ 2) = q ^ 2 - 1 - 2 * t`. -/

section
variable {q v t : ℝ}

theorem v_pos (hq : 0 < q) (hv : q * v = 1) : 0 < v :=
  pos_of_mul_pos_right (by rw [hv]; exact one_pos) hq.le

theorem log_le (hq : 0 < q) (ht : t = Real.log q) : t ≤ q - 1 := by
  rw [ht]; exact Real.log_le_sub_one_of_pos hq

theorem one_sub_le_log (hq : 0 < q) (hv : q * v = 1) (ht : t = Real.log q) : 1 - v ≤ t := by
  have h := Real.log_le_sub_one_of_pos (v_pos hq hv)
  rw [eq_inv_of_mul_eq_one_right hv, Real.log_inv, ← ht, ← eq_inv_of_mul_eq_one_right hv] at h
  linarith

/-- `h (1 / p) ≥ 2 (1 - v) ^ 2` for `q ≥ 1`. -/
theorem H_ge (hq : 1 ≤ q) (hv : q * v = 1) (ht : t = Real.log q) :
    2 * (1 - v) ^ 2 ≤ v ^ 2 - 1 + 2 * t := by
  have := log_lower_two hq hv
  rw [← ht] at this
  linarith

/-- `(1 - 1 / p) * log p / 2 ≤ h (1 / p)` for `q ≥ 1`. -/
theorem mul_log_le_H (hq : 1 ≤ q) (hv : q * v = 1) (ht : t = Real.log q) :
    (1 - v ^ 2) * t ≤ v ^ 2 - 1 + 2 * t := by
  have h1 := log_lower hq
  rw [← ht] at h1
  have h2 : v ^ 2 * (q ^ 2 - 1) = 1 - v ^ 2 := by linear_combination (q * v + 1) * hv
  have h3 : v ^ 2 * ((q ^ 2 + 1) * t) = (1 + v ^ 2) * t := by linear_combination (q * v + 1) * t * hv
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg v)
  rw [h2, h3] at h4
  linarith

/-- `h p ≥ (p - 1) ^ 2 / (2 p)` for `q ≥ 1`, without division. -/
theorem H'_ge (hq : 1 ≤ q) (ht : t = Real.log q) :
    (q ^ 2 - 1) ^ 2 ≤ 2 * q ^ 2 * (q ^ 2 - 1 - 2 * t) := by
  have h1 := log_upper (v := q ^ 2) (by nlinarith)
  rw [Real.log_pow, ← ht] at h1
  push_cast at h1
  linarith

theorem sq_le_H' (hq : 0 < q) (ht : t = Real.log q) : (q - 1) ^ 2 ≤ q ^ 2 - 1 - 2 * t := by
  linarith [log_le hq ht]

theorem v_le_one (hq : 1 ≤ q) (hv : q * v = 1) : v ≤ 1 := by
  nlinarith [v_pos (by linarith) hv]

theorem one_le_v (hq0 : 0 < q) (hq : q ≤ 1) (hv : q * v = 1) : 1 ≤ v := by
  nlinarith [v_pos hq0 hv]

/-- `h (1 / p) ≥ (v - 1) ^ 2 * (1 + q)` for `q ≤ 1`. -/
theorem H_ge_of_le (hq0 : 0 < q) (hq : q ≤ 1) (hv : q * v = 1) (ht : t = Real.log q) :
    (v - 1) ^ 2 * (1 + q) ≤ v ^ 2 - 1 + 2 * t := by
  have h1 := log_upper (one_le_v hq0 hq hv)
  rw [eq_inv_of_mul_eq_one_right hv, Real.log_inv, ← ht, ← eq_inv_of_mul_eq_one_right hv] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
  have h3 : q * (2 * v * -t) = -2 * t := by linear_combination -2 * t * hv
  have h4 : q * (v ^ 2 - 1) = v - q := by linear_combination v * hv
  have h5 : (v - 1) ^ 2 * (1 + q) = v ^ 2 - 1 - v + q := by linear_combination (v - 2) * hv
  linarith

/-- `h v ≥ (v - 1) ^ 2 / (2 v)` for `q ≤ 1`. -/
theorem h_ge_of_le (hq0 : 0 < q) (hq : q ≤ 1) (hv : q * v = 1) (ht : t = Real.log q) :
    (v - 1) ^ 2 * q ≤ 2 * (v - 1 + t) := by
  have h1 := H_ge_of_le hq0 hq hv ht
  linarith

/-- `(1 - p) * log (1 / p) / 2 ≤ h (1 / p)` for `q ≤ 1`. -/
theorem mul_log_le_H_of_le (hq0 : 0 < q) (hq : q ≤ 1) (hv : q * v = 1) (ht : t = Real.log q) :
    (1 - q ^ 2) * -t ≤ v ^ 2 - 1 + 2 * t := by
  have hv1 := one_le_v hq0 hq hv
  have h1 := H_ge_of_le hq0 hq hv ht
  have h2 := one_sub_le_log hq0 hv ht
  have h3 : (1 - q ^ 2) * -t ≤ (1 - q ^ 2) * (v - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
  have h4 : 1 - q ≤ v - 1 := by nlinarith [sq_nonneg (v - 1)]
  have h5 : (1 - q) * ((v - 1) * (1 + q)) ≤ (v - 1) * ((v - 1) * (1 + q)) :=
    mul_le_mul_of_nonneg_right h4 (mul_nonneg (by linarith) (by linarith))
  linarith

end

/-! ### The exponential function -/

theorem sq_le_exp (l : ℝ) : l ^ 2 ≤ Real.exp l + Real.exp (-l) - 2 := by
  have key : ∀ l : ℝ, 0 ≤ l → l ^ 2 ≤ Real.exp l + Real.exp (-l) - 2 := fun l hl => by
    have h1 : 0 ≤ l / 2 := by linarith
    have h2 := Real.self_le_sinh_iff.2 h1
    have h3 := pow_le_pow_left₀ h1 h2 2
    rw [Real.sinh_eq] at h3
    have e1 : Real.exp (l / 2) ^ 2 = Real.exp l := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-(l / 2)) ^ 2 = Real.exp (-l) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (l / 2) * Real.exp (-(l / 2)) = 1 := by rw [← Real.exp_add]; simp
    linarith
  rcases le_total 0 l with h | h
  · exact key l h
  · have := key (-l) (by linarith)
    rw [neg_neg] at this
    linarith

theorem sq_half_le_exp {l : ℝ} (hl : 0 ≤ l) : l ^ 2 / 2 ≤ Real.exp l - 1 - l := by
  linarith [Real.quadratic_le_exp_of_nonneg hl]

/-- The tangent of the exponential function at `log S`. -/
theorem tangent_le_exp {S : ℝ} (hS : 0 < S) (l : ℝ) : S * (1 + l - Real.log S) ≤ Real.exp l := by
  have h1 := Real.add_one_le_exp (l - Real.log S)
  rw [Real.exp_sub, Real.exp_log hS, le_div_iff₀ hS] at h1
  linarith

theorem exp_neg_lower {z : ℝ} (hz : 0 ≤ z) :
    1 - z + z ^ 2 / 2 - z ^ 3 / 6 ≤ Real.exp (-z) := by
  have h1 : ∀ z : ℝ, 0 ≤ z → Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := fun z hz => by
    have h2 := Real.quadratic_le_exp_of_nonneg hz
    have h3 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-z)
    have h5 : 0 < 1 - z + z ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
    have h6 := mul_le_mul_of_nonneg_right h2 h5.le
    have h7 : 1 ≤ Real.exp z * (1 - z + z ^ 2 / 2) := by nlinarith [sq_nonneg (z ^ 2)]
    have h8 := mul_le_mul_of_nonneg_right h7 h4.le
    rw [mul_right_comm, h3] at h8
    linarith
  have hmono : MonotoneOn (fun z : ℝ => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6)) (Ici 0) := by
    have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => Real.exp (-z) - (1 - z + z ^ 2 / 2 - z ^ 3 / 6))
        (-Real.exp (-z) + (1 - z + z ^ 2 / 2)) z := fun z => by
      have d1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
        simpa using (hasDerivAt_neg z).exp
      have d2 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2 - z ^ 3 / 6)
          (-1 + z - z ^ 2 / 2) z := by
        refine ((((hasDerivAt_id z).const_sub 1).add ((hasDerivAt_pow 2 z).div_const 2)).sub
          ((hasDerivAt_pow 3 z).div_const 6)).congr_deriv ?_
        push_cast; ring
      exact (d1.sub d2).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Ici] at hz
    rw [(hd z).deriv]
    linarith [h1 z (le_of_lt hz)]
  have h2 := hmono self_mem_Ici hz hz
  simp only [neg_zero, Real.exp_zero] at h2
  linarith

section
variable {q v t : ℝ}

theorem H_ge_cubic (hq : 1 ≤ q) (hv : q * v = 1) (ht : t = Real.log q) :
    2 * t ^ 2 - 4 / 3 * t ^ 3 ≤ v ^ 2 - 1 + 2 * t := by
  have h0 : 0 < q := by linarith
  have h1 := exp_neg_lower (z := 2 * t) (by rw [ht]; linarith [Real.log_nonneg hq])
  have h2 : Real.exp (-(2 * t)) = v ^ 2 := by
    rw [eq_inv_of_mul_eq_one_right hv, show -(2 * t) = 2 * -t by ring, two_mul, Real.exp_add,
      Real.exp_neg, ht, Real.exp_log h0]; ring
  rw [h2] at h1
  linarith

theorem H'_ge_sq (hq : 1 ≤ q) (ht : t = Real.log q) : 2 * t ^ 2 ≤ q ^ 2 - 1 - 2 * t := by
  have h0 : 0 < q := by linarith
  have h1 := Real.quadratic_le_exp_of_nonneg (x := 2 * t) (by rw [ht]; linarith [Real.log_nonneg hq])
  have h2 : Real.exp (2 * t) = q ^ 2 := by rw [two_mul, Real.exp_add, ht, Real.exp_log h0]; ring
  rw [h2] at h1
  linarith

end

/-! ### The part of the loss that depends on `z`

In the following `l` is free, `a, c, C, r ≥ 0`. -/

theorem loss_square {r a c C : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hC : 0 ≤ C) (l : ℝ) :
    -(C ^ 2 * c ^ 2 / (4 * r)) ≤ r * (Real.exp l + Real.exp (-l) - 2)
      + C * (a * (Real.exp l - 1 - l) - c * l) := by
  have h1 := mul_le_mul_of_nonneg_left (sq_le_exp l) hr.le
  have h2 : 0 ≤ C * (a * (Real.exp l - 1 - l)) :=
    mul_nonneg hC (mul_nonneg ha (by linarith [Real.add_one_le_exp l]))
  have h3 : r * l ^ 2 - C * c * l + C ^ 2 * c ^ 2 / (4 * r) = r * (l - C * c / (2 * r)) ^ 2 := by
    field_simp; ring
  have h4 : 0 ≤ r * (l - C * c / (2 * r)) ^ 2 := by positivity
  linarith

/-- Two bounds that do not get worse for small `r`. -/
theorem loss_linear {r a c C q : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hC : 0 ≤ C)
    (hq : 0 < q) (h : C ≤ (r + C * a) * q) (l : ℝ) :
    -(C * q / 2) ≤ r * (Real.exp l + Real.exp (-l) - 2) + C * (a * (Real.exp l - 1 - l) - c * l) ∧
    -(C * Real.log (1 + q))
      ≤ r * (Real.exp l + Real.exp (-l) - 2) + C * (a * (Real.exp l - 1 - l) - c * l) := by
  have hlog : 0 ≤ Real.log (1 + q) := Real.log_nonneg (by linarith)
  have e0 : 0 ≤ Real.exp l - 1 - l := by linarith [Real.add_one_le_exp l]
  rcases le_total l 0 with hl | hl
  · have h1 : 0 ≤ r * (Real.exp l + Real.exp (-l) - 2) :=
      mul_nonneg hr ((sq_nonneg l).trans (sq_le_exp l))
    have h2 : 0 ≤ C * (a * (Real.exp l - 1 - l) - c * l) :=
      mul_nonneg hC (by linarith [mul_nonneg ha e0, mul_nonneg hc0 (neg_nonneg.2 hl)])
    constructor
    · linarith [mul_nonneg hC hq.le]
    · linarith [mul_nonneg hC hlog]
  · have h1 : r * (Real.exp l - 1 - l) ≤ r * (Real.exp l + Real.exp (-l) - 2) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-l)]) hr
    have h2 : C * (c * l) ≤ C * l := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl hc1) hC
    -- so the loss is at most that of `C * ((exp l - 1 - l) / q - l)`
    have h3 : C / q * (Real.exp l - 1 - l) ≤ (r + C * a) * (Real.exp l - 1 - l) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).2 h) e0
    have hCq : 0 ≤ C / q := div_nonneg hC hq.le
    constructor
    · have h4 := mul_le_mul_of_nonneg_left (sq_half_le_exp hl) hCq
      have h5 : C / q * (l ^ 2 / 2) - C * l + C * q / 2 = C / q * ((l - q) ^ 2 / 2) := by
        field_simp; ring
      have h6 : 0 ≤ C / q * ((l - q) ^ 2 / 2) := by positivity
      linarith
    · have h4 := mul_le_mul_of_nonneg_left (tangent_le_exp (by linarith : 0 < 1 + q) l) hCq
      have h5 : C / q * ((1 + q) * (1 + l - Real.log (1 + q)) - 1 - l) - C * l
          + C * Real.log (1 + q) = C / q * (q - Real.log (1 + q)) := by field_simp; ring
      have h6 := mul_nonneg hCq (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + q)] :
        0 ≤ q - Real.log (1 + q))
      linarith

/-- The other sign of `C`. -/
theorem loss_neg {r a c C : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hC : 0 ≤ C) (h : C * a ≤ r) (l : ℝ) :
    -(C ^ 2 * c ^ 2 / (2 * r)) ≤ r * (Real.exp l + Real.exp (-l) - 2)
      - C * (a * (Real.exp l - 1 - l) - c * l) := by
  have e0 : 0 ≤ Real.exp l - 1 - l := by linarith [Real.add_one_le_exp l]
  have h1 := mul_le_mul_of_nonneg_right h e0
  have h0 : 0 ≤ C ^ 2 * c ^ 2 / (2 * r) := by positivity
  rcases le_total 0 l with hl | hl
  · have h2 : 0 ≤ r * (Real.exp (-l) - 1 + l) :=
      mul_nonneg hr.le (by linarith [Real.add_one_le_exp (-l)])
    have h3 : 0 ≤ C * (c * l) := mul_nonneg hC (mul_nonneg hc0 hl)
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (sq_half_le_exp (neg_nonneg.2 hl)) hr.le
    have h3 : r * ((-l) ^ 2 / 2) + C * c * l + C ^ 2 * c ^ 2 / (2 * r)
        = r / 2 * (l + C * c / r) ^ 2 := by field_simp; ring
    have h4 : 0 ≤ r / 2 * (l + C * c / r) ^ 2 := by positivity
    linarith

/-- Better constants for the same sign, with `C = ε * w`. -/
theorem loss_neg_sharp {r a c w ε : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hw : 0 ≤ w) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : w * a ≤ r) (l : ℝ) :
    -((ε * w) ^ 2 / (2 * (2 - ε) * r)) ≤ r * (Real.exp l + Real.exp (-l) - 2)
      - ε * w * (a * (Real.exp l - 1 - l) - c * l) ∧
    ∀ q, 0 < q → w ≤ r * q → 1 ≤ 2 * (ε * q) → -(ε * w * Real.log (1 + 2 * (ε * q)))
      ≤ r * (Real.exp l + Real.exp (-l) - 2) - ε * w * (a * (Real.exp l - 1 - l) - c * l) := by
  have hεw : 0 ≤ ε * w := mul_nonneg hε0 hw
  have h2ε : 0 < 2 - ε := by linarith
  have e0 : 0 ≤ Real.exp l - 1 - l := by linarith [Real.add_one_le_exp l]
  have h0 : 0 ≤ (ε * w) ^ 2 / (2 * (2 - ε) * r) := by positivity
  rcases le_total 0 l with hl | hl
  · have h1 : ε * w * a ≤ r := by
      have := mul_le_of_le_one_left (mul_nonneg hw ha) hε1
      linarith
    have h2 := loss_neg (c := 0) hr le_rfl hεw h1 l
    have h3 : 0 ≤ ε * w * (c * l) := mul_nonneg hεw (mul_nonneg hc0 hl)
    have h4 : -((ε * w) ^ 2 * (0:ℝ) ^ 2 / (2 * r)) = 0 := by ring
    rw [h4] at h2
    refine ⟨by linarith, fun q hq _ _ => ?_⟩
    have h5 : 0 ≤ Real.log (1 + 2 * (ε * q)) := Real.log_nonneg (by linarith [mul_nonneg hε0 hq.le])
    linarith [mul_nonneg hεw h5]
  · obtain ⟨b, rfl⟩ : ∃ b, l = -b := ⟨-l, by ring⟩
    have hb : 0 ≤ b := by linarith
    rw [neg_neg]
    have h1 : Real.exp (-b) - 1 + b ≤ (Real.exp b + Real.exp (-b) - 2) / 2 := by
      have := Real.self_le_sinh_iff.2 hb
      rw [Real.sinh_eq] at this
      linarith
    have h2 : ε * w * (a * (Real.exp (-b) - 1 - -b))
        ≤ ε * r * ((Real.exp b + Real.exp (-b) - 2) / 2) := by
      have h3 : w * a * (Real.exp (-b) - 1 + b) ≤ r * ((Real.exp b + Real.exp (-b) - 2) / 2) :=
        mul_le_mul h h1 (by linarith) hr.le
      have := mul_le_mul_of_nonneg_left h3 hε0
      linarith
    have h3 : ε * w * (c * b) ≤ ε * w * b :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb hc1) hεw
    have hS := sq_le_exp b
    constructor
    · have h4 := mul_le_mul_of_nonneg_left hS (mul_nonneg h2ε.le hr.le)
      have h5 : (2 - ε) * r * b ^ 2 / 2 - ε * w * b + (ε * w) ^ 2 / (2 * (2 - ε) * r)
          = (2 - ε) * r / 2 * (b - ε * w / ((2 - ε) * r)) ^ 2 := by field_simp; ring
      have h6 : 0 ≤ (2 - ε) * r / 2 * (b - ε * w / ((2 - ε) * r)) ^ 2 := by positivity
      linarith
    · intro q hq hwq hεq
      have h4 : 0 ≤ (1 - ε) * r * ((Real.exp b + Real.exp (-b) - 2) / 2) := by
        refine mul_nonneg (mul_nonneg (by linarith) hr.le) ?_
        linarith [sq_nonneg b]
      -- it remains to bound `r * S / 2 - ε * w * b` from below
      obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 + 2 * (ε * q)) := ⟨_, rfl⟩
      rw [← hL]
      have h5 : -(ε * w * L) ≤ r * ((Real.exp b + Real.exp (-b) - 2) / 2) - ε * w * b := by
        rcases le_total b L with hbL | hbL
        · have h6 := mul_le_mul_of_nonneg_left hbL hεw
          have h7 : 0 ≤ r * ((Real.exp b + Real.exp (-b) - 2) / 2) :=
            mul_nonneg hr.le (by linarith [sq_nonneg b])
          linarith
        · have h6 := tangent_le_exp (by linarith : 0 < 1 + 2 * (ε * q)) b
          rw [← hL] at h6
          have h7 : ε * q * (b - L) ≤ (Real.exp b + Real.exp (-b) - 2) / 2 := by
            linarith [Real.exp_pos (-b)]
          have h8 := mul_le_mul_of_nonneg_left h7 hr.le
          have h9 := mul_le_mul_of_nonneg_right hwq (mul_nonneg hε0 (sub_nonneg.2 hbL))
          linarith
      linarith

end SIRS.Unified.Unordered.Double
