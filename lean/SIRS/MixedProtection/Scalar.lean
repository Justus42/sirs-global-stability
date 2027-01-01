module

public import SIRS.MixedProtection.Poly

@[expose] public section

/-!
# The inequality for three numbers

`key` is the pointwise inequality behind the Lyapunov function, `ERWEITERUNG.md`, Lemma 7, here with a small margin. Notation as
there: `q = s - 1`, `i = 1 - u`, `W ≥ h² / Y`, and `9` is the bound in `Params.LongestBounded`.
-/

open Real

namespace SIRS.MixedProtection

/-! ## Bounds for the logarithm -/

theorem nonneg_of_deriv {f f' : ℝ → ℝ} {x : ℝ} (hf : ∀ y, 0 ≤ y → HasDerivAt f (f' y) y) (h0 : f 0 = 0) (h' : ∀ y, 0 ≤ y → 0 ≤ f' y)
    (hx : 0 ≤ x) : 0 ≤ f x := by
  rw [← h0]
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_) Set.self_mem_Ici (Set.mem_Ici.2 hx) hx
  · rw [interior_Ici] at hy
    exact (hf y (le_of_lt hy)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hy
    rw [(hf y (le_of_lt hy)).deriv]
    exact h' y (le_of_lt hy)

theorem log_one_add_ge {q : ℝ} (hq : 0 ≤ q) : 3 * q * (2 + q) / (6 + 6 * q + q ^ 2) ≤ log (1 + q) := by
  have h := nonneg_of_deriv (f := fun q => log (1 + q) - 3 * q * (2 + q) / (6 + 6 * q + q ^ 2))
    (f' := fun q => q ^ 4 / ((1 + q) * (6 + 6 * q + q ^ 2) ^ 2)) (fun y hy => ?_) (by simp) (fun y hy => by positivity) hq
  · simpa using h
  · have h1 : (1 + y) ≠ 0 := by positivity
    have h2 : 6 + 6 * y + y ^ 2 ≠ 0 := by positivity
    have e1 := ((hasDerivAt_id y).const_add 1).log h1
    have e2 : HasDerivAt (fun q : ℝ => 3 * q * (2 + q)) (6 + 6 * y) y :=
      (((hasDerivAt_id y).const_mul 3).mul ((hasDerivAt_id y).const_add 2)).congr_deriv (by simp only [id]; ring)
    have e3 : HasDerivAt (fun q : ℝ => 6 + 6 * q + q ^ 2) (6 + 2 * y) y :=
      ((((hasDerivAt_id y).const_mul 6).const_add 6).add (hasDerivAt_pow 2 y)).congr_deriv (by simp)
    refine (e1.sub (e2.div e3 h2)).congr_deriv ?_
    simp only [id]
    field_simp
    ring

theorem neg_two_log_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : -(2 * log t) ≤ (1 - t) * (1 + 5 * t) / (t * (2 + t)) := by
  have hz : 0 ≤ 1 / t - 1 := by rw [sub_nonneg, le_div_iff₀ h0]; linarith
  have h := nonneg_of_deriv (f := fun z => z * (6 + z) / (4 * z + 6) - log (1 + z))
    (f' := fun z => z ^ 3 / ((1 + z) * (2 * z + 3) ^ 2)) (fun y hy => ?_) (by simp) (fun y hy => by positivity) hz
  · rw [show 1 + (1 / t - 1) = t⁻¹ by rw [one_div]; ring, log_inv] at h
    have e : (1 - t) * (1 + 5 * t) / (t * (2 + t)) = 2 * ((1 / t - 1) * (6 + (1 / t - 1)) / (4 * (1 / t - 1) + 6)) := by
      have : 4 * (1 / t - 1) + 6 = (4 + 2 * t) / t := by field_simp; ring
      rw [this]
      field_simp
      ring
    rw [e]
    linarith
  · have h1 : (1 + y) ≠ 0 := by positivity
    have h2 : 4 * y + 6 ≠ 0 := by positivity
    have h3 : 2 * y + 3 ≠ 0 := by positivity
    have e1 := ((hasDerivAt_id y).const_add 1).log h1
    have e2 : HasDerivAt (fun z : ℝ => z * (6 + z)) (6 + 2 * y) y :=
      ((hasDerivAt_id y).mul ((hasDerivAt_id y).const_add 6)).congr_deriv (by simp only [id]; ring)
    have e3 : HasDerivAt (fun z : ℝ => 4 * z + 6) 4 y :=
      (((hasDerivAt_id y).const_mul 4).add_const 6).congr_deriv (by ring)
    refine ((e2.div e3 h2).sub e1).congr_deriv ?_
    simp only [id]
    rw [show 4 * y + 6 = 2 * (2 * y + 3) by ring]
    field_simp
    ring

theorem log_high {q : ℝ} (hq : 2 ≤ q) :
    1098 / 1000 + 3 * (q - 2) * (4 + q) / (54 + 18 * (q - 2) + (q - 2) ^ 2) ≤ log (1 + q) := by
  have h1 := log_one_add_ge (q := (q - 2) / 3) (by linarith)
  have e : log (1 + q) = log 3 + log (1 + (q - 2) / 3) := by
    rw [← log_mul (by norm_num) (by linarith)]; congr 1; ring
  have h2 := log_three_gt_d9
  have e2 : 3 * ((q - 2) / 3) * (2 + (q - 2) / 3) / (6 + 6 * ((q - 2) / 3) + ((q - 2) / 3) ^ 2) =
      3 * (q - 2) * (4 + q) / (54 + 18 * (q - 2) + (q - 2) ^ 2) := by
    have h3 : 0 < 54 + 18 * (q - 2) + (q - 2) ^ 2 := by nlinarith
    rw [show 6 + 6 * ((q - 2) / 3) + ((q - 2) / 3) ^ 2 = (54 + 18 * (q - 2) + (q - 2) ^ 2) / 9 by ring]
    field_simp
    ring
  rw [e2] at h1
  rw [e]
  linarith

/-- The logarithm between `1` and `10`, in the form used in case 1. -/
theorem log_case_one {q : ℝ} (h0 : 0 ≤ q) (h9 : q ≤ 9) :
    q ^ 2 / (1 + q) ^ 2 * (1 / 2 + q / 8) ≤ log (1 + q) - q / (1 + q) := by
  have hs : 0 < 1 + q := by linarith
  rcases le_or_gt q 2 with h2 | h2
  · refine le_trans ?_ (sub_le_sub_right (log_one_add_ge h0) _)
    rw [← sub_nonneg]
    have hp : 0 < 6 + 6 * q + q ^ 2 := by positivity
    have e : 3 * q * (2 + q) / (6 + 6 * q + q ^ 2) - q / (1 + q) - q ^ 2 / (1 + q) ^ 2 * (1 / 2 + q / 8) =
        q ^ 3 * (10 + 6 * q - q ^ 2) / (8 * (1 + q) ^ 2 * (6 + 6 * q + q ^ 2)) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ 10 + 6 * q - q ^ 2 := by nlinarith
    positivity
  · refine le_trans ?_ (sub_le_sub_right (log_high h2.le) _)
    rw [← sub_nonneg]
    have hp : 0 < 54 + 18 * (q - 2) + (q - 2) ^ 2 := by nlinarith
    have e : 1098 / 1000 + 3 * (q - 2) * (4 + q) / (54 + 18 * (q - 2) + (q - 2) ^ 2) - q / (1 + q) -
        q ^ 2 / (1 + q) ^ 2 * (1 / 2 + q / 8) =
        (1248 - 2528 * q - 16 * q ^ 2 + 38544 * q ^ 3 + 6784 * q ^ 4 - 1000 * q ^ 5) /
          (8000 * (1 + q) ^ 2 * (54 + 18 * (q - 2) + (q - 2) ^ 2)) := by
      field_simp; ring
    rw [e]
    exact div_nonneg (Poly.one_log h2.le h9) (by positivity)

/-! ## Elementary steps -/

/-- A quadratic form without real roots is not negative. -/
theorem quad_nonneg {A B C x : ℝ} (hA : 0 < A) (h : C ^ 2 ≤ 4 * A * B) : 0 ≤ A * x ^ 2 - C * x + B := by
  refine nonneg_of_mul_nonneg_right ?_ hA
  nlinarith [sq_nonneg (2 * A * x - C)]

/-- Completing the square if `W` is at least `h ^ 2 / Y`. -/
theorem drift_bound {Y W h x : ℝ} (hY : 0 ≤ Y) (hW : 0 ≤ W) (h2 : h ^ 2 ≤ Y * W) : 0 ≤ W + x * h + x ^ 2 * Y / 4 := by
  rcases hY.eq_or_lt with rfl | hY
  · have : h = 0 := by nlinarith [sq_nonneg h]
    simp [this, hW]
  · refine nonneg_of_mul_nonneg_right ?_ hY
    nlinarith [sq_nonneg (h + x * Y / 2)]

/-- The part of the inequality without the logarithm of `s`. -/
noncomputable def form (β u s h W : ℝ) : ℝ :=
  u * (s - 1) ^ 2 / s + 3 / 20 * (β - (s - 1) - h) * (1 - u) ^ 2 / u + (3 / (3 + β) - 3 / 20) * β * (1 - u) ^ 2 +
    β / (3 + β) * (1 - u) * (h + (s - 1)) + W

/-! ## Case 1: `1 ≤ u`, or `s ≥ 1` and `s - 1` is at most `7 / 5 * β` -/

theorem case_one_poly {β q : ℝ} (hβ : 0 ≤ β) (hβ9 : β ≤ 9) (h0 : 0 ≤ q) (h1 : q ≤ 7 / 5 * β) :
    (3 * q - β) ^ 2 ≤ 999 / 1000 * (2 + q / 2) * (β * (153 / 20 - 3 / 20 * β + β ^ 2 / 10)) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · have : q = 0 := by linarith
    simp [this]
  set G := 153 / 20 - 3 / 20 * β + β ^ 2 / 10 with hG
  have e0 : 0 ≤ 999 / 1000 * 2 * G - β := by rw [hG]; nlinarith [sq_nonneg (β - 6)]
  have e1 : 0 ≤ 999 / 1000 * (2 + 7 / 10 * β) * G - 256 / 25 * β := by
    rw [hG]
    rcases le_total β (9 / 2) with h | h
    · linarith [Poly.one_end1 hβ.le h]
    · linarith [Poly.one_end2 h hβ9]
  have h2 : 0 ≤ 7 / 5 * β - q := by linarith
  have h3 := mul_nonneg (mul_nonneg h2 hβ.le) e0
  have h4 := mul_nonneg (mul_nonneg h0 hβ.le) e1
  have h5 := mul_nonneg (mul_nonneg h0 h2) hβ.le
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 7 / 5 * β)
  linarith

theorem case_one {β Y u s h W : ℝ} (hβ : 0 < β) (hY : 0 ≤ Y) (hβY : β + Y ≤ 9) (hs : 0 < s) (hq : s - 1 ≤ 9) (hW : 0 ≤ W)
    (h2 : h ^ 2 ≤ Y * W) (hu : 0 < u) (hc : 0 ≤ β - (s - 1) - h) (hcase : 1 ≤ u ∨ 1 ≤ s ∧ s - 1 ≤ 7 / 5 * β) :
    1 / 1000 * (log s - 1 + 1 / s) ≤ form β u s h W - (s - 1) + log s := by
  have hn : 0 < 3 + β := by linarith
  have ha : 0 ≤ log s - 1 + 1 / s := by
    have := log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [log_inv] at this
    rw [one_div]; linarith
  set P := (s - 1) * (3 * (s - 1) - β) / (s * (3 + β)) with hP
  set B := (3 / (3 + β) - 3 / 20) * β - (β / (3 + β)) ^ 2 * Y / 4 with hB
  set G := 153 / 20 - 3 / 20 * β + β ^ 2 / 10 with hG
  have hG0 : 0 < G := by rw [hG]; nlinarith [sq_nonneg (β - 3 / 4)]
  have hBG : β * G / (3 + β) ^ 2 ≤ B := by
    have e : B - β * G / (3 + β) ^ 2 = β ^ 2 * (9 - β - Y) / (4 * (3 + β) ^ 2) := by rw [hB, hG]; field_simp; ring
    have : 0 ≤ β ^ 2 * (9 - β - Y) / (4 * (3 + β) ^ 2) := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
    linarith
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hBG
  -- reduction to a quadratic form in `1 - u`
  have h3 : log s - 1 + 1 / s - P * (1 - u) + B * (1 - u) ^ 2 ≤ form β u s h W - (s - 1) + log s := by
    have h4 := drift_bound (x := β / (3 + β) * (1 - u)) hY hW h2
    have h5 : 0 ≤ 3 / 20 * (β - (s - 1) - h) * (1 - u) ^ 2 / u := by positivity
    have e : form β u s h W - (s - 1) + log s - (log s - 1 + 1 / s - P * (1 - u) + B * (1 - u) ^ 2) =
        3 / 20 * (β - (s - 1) - h) * (1 - u) ^ 2 / u +
          (W + β / (3 + β) * (1 - u) * h + (β / (3 + β) * (1 - u)) ^ 2 * Y / 4) := by
      rw [form, hP, hB]; field_simp; ring
    linarith
  refine le_trans ?_ h3
  by_cases hsign : 1 ≤ u ∧ 0 ≤ P
  · have h4 := mul_nonneg hsign.2 (sub_nonneg.2 hsign.1)
    have h5 := mul_nonneg hB0.le (sq_nonneg (1 - u))
    linarith
  -- otherwise `s ≥ 1` and the discriminant is not positive
  have h4 : 0 ≤ s - 1 ∧ s - 1 ≤ 7 / 5 * β := by
    rcases hcase with h | h
    · have hP' : P < 0 := not_le.1 fun h' => hsign ⟨h, h'⟩
      have h6 : (s - 1) * (3 * (s - 1) - β) < 0 := by
        by_contra hno
        exact absurd (div_nonneg (not_lt.1 hno) (by positivity)) (not_le.2 hP')
      constructor
      · by_contra hno
        have : 0 < (s - 1) * (3 * (s - 1) - β) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith
      · by_contra hno
        have : 0 < (s - 1) * (3 * (s - 1) - β) := mul_pos (by linarith) (by linarith)
        linarith
    · exact ⟨by linarith [h.1], h.2⟩
  have h5 := log_case_one h4.1 hq
  rw [show 1 + (s - 1) = s by ring] at h5
  have h6 : (s - 1) ^ 2 / s ^ 2 * (1 / 2 + (s - 1) / 8) ≤ log s - 1 + 1 / s := by
    have : log s - (s - 1) / s = log s - 1 + 1 / s := by field_simp; ring
    linarith
  have h7 := case_one_poly hβ.le (by linarith) h4.1 h4.2
  have hdisc : P ^ 2 ≤ 4 * B * (999 / 1000 * (log s - 1 + 1 / s)) := by
    calc P ^ 2 = (s - 1) ^ 2 / (s ^ 2 * (3 + β) ^ 2) * (3 * (s - 1) - β) ^ 2 := by rw [hP]; field_simp
      _ ≤ (s - 1) ^ 2 / (s ^ 2 * (3 + β) ^ 2) * (999 / 1000 * (2 + (s - 1) / 2) * (β * G)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 4 * (β * G / (3 + β) ^ 2) * (999 / 1000 * ((s - 1) ^ 2 / s ^ 2 * (1 / 2 + (s - 1) / 8))) := by field_simp; ring
      _ ≤ 4 * B * (999 / 1000 * (log s - 1 + 1 / s)) := by
          refine mul_le_mul (by linarith) (by linarith) ?_ (by linarith)
          have := h4.1
          positivity
  have := quad_nonneg (x := 1 - u) hB0 hdisc
  linarith

end SIRS.MixedProtection
