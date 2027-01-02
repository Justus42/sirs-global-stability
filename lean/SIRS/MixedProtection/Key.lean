module

public import SIRS.MixedProtection.Scalar

@[expose] public section

/-!
# The inequality for three numbers, cases 2 and 3

Case 2 is `u < 1` and `s - 1 > 7 / 5 * β`, case 3 is `u < 1` and `s < 1`. `key` puts the cases together.
-/

open Real

namespace SIRS.MixedProtection

/-! ## Case 2 -/

/-- The remaining inequality of case 2, for a lower bound `N / D` of `log (1 + q)`. -/
theorem case_two_form {β q N D ℓ : ℝ} (hβ : 0 < β) (hq : 0 < q) (hr : 0 < q - β) (hD : 0 < D) (hℓ : N / D ≤ ℓ)
    (hpos : 0 ≤ β * (3 - 3 / 20 * (3 + β)) * (12 + 6 * (q - β)) ^ 2 + 9 * (5 * (q - β)) ^ 2 * (3 + β))
    (h : 0 ≤ 4 * (999 / 1000) * (N * (1 + q) - q * D) * (1 + q) * (3 + β) * (12 + 6 * (q - β)) ^ 2 *
        (β * (3 - 3 / 20 * (3 + β)) * (12 + 6 * (q - β)) ^ 2 + 9 * (5 * (q - β)) ^ 2 * (3 + β)) -
      D * (q ^ 2 * (3 + β) * (12 + 6 * (q - β)) ^ 2 - β ^ 2 * (1 + q) * (12 + 6 * (q - β)) ^ 2 -
        (2 * (5 * (q - β)) * (12 + 6 * (q - β)) - (5 * (q - β)) ^ 2) * (q - β) * (1 + q) * (3 + β) +
        9 * (5 * (q - β)) ^ 2 * (1 + q) * (3 + β)) ^ 2) :
    (q ^ 2 / (1 + q) - β / (3 + β) * β - (2 * (5 * (q - β) / (12 + 6 * (q - β))) - (5 * (q - β) / (12 + 6 * (q - β))) ^ 2) * (q - β) +
        9 * (5 * (q - β) / (12 + 6 * (q - β))) ^ 2) ^ 2 ≤
      4 * ((3 / (3 + β) - 3 / 20) * β + 9 * (5 * (q - β) / (12 + 6 * (q - β))) ^ 2) * (999 / 1000 * (ℓ - q / (1 + q))) := by
  have hn : 0 < 3 + β := by linarith
  have hs : 0 < 1 + q := by linarith
  have hZ : 0 < 12 + 6 * (q - β) := by linarith
  have e1 : (3 / (3 + β) - 3 / 20) * β + 9 * (5 * (q - β) / (12 + 6 * (q - β))) ^ 2 =
      (β * (3 - 3 / 20 * (3 + β)) * (12 + 6 * (q - β)) ^ 2 + 9 * (5 * (q - β)) ^ 2 * (3 + β)) /
        ((3 + β) * (12 + 6 * (q - β)) ^ 2) := by
    generalize 12 + 6 * (q - β) = Z at *
    field_simp
  have e2 : q ^ 2 / (1 + q) - β / (3 + β) * β - (2 * (5 * (q - β) / (12 + 6 * (q - β))) -
      (5 * (q - β) / (12 + 6 * (q - β))) ^ 2) * (q - β) + 9 * (5 * (q - β) / (12 + 6 * (q - β))) ^ 2 =
      (q ^ 2 * (3 + β) * (12 + 6 * (q - β)) ^ 2 - β ^ 2 * (1 + q) * (12 + 6 * (q - β)) ^ 2 -
        (2 * (5 * (q - β)) * (12 + 6 * (q - β)) - (5 * (q - β)) ^ 2) * (q - β) * (1 + q) * (3 + β) +
        9 * (5 * (q - β)) ^ 2 * (1 + q) * (3 + β)) / ((1 + q) * (3 + β) * (12 + 6 * (q - β)) ^ 2) := by
    generalize 12 + 6 * (q - β) = Z at *
    field_simp
  rw [e1, e2]
  set Z := 12 + 6 * (q - β) with hZd
  set V := β * (3 - 3 / 20 * (3 + β)) * Z ^ 2 + 9 * (5 * (q - β)) ^ 2 * (3 + β) with hV
  set U := q ^ 2 * (3 + β) * Z ^ 2 - β ^ 2 * (1 + q) * Z ^ 2 -
    (2 * (5 * (q - β)) * Z - (5 * (q - β)) ^ 2) * (q - β) * (1 + q) * (3 + β) + 9 * (5 * (q - β)) ^ 2 * (1 + q) * (3 + β) with hU
  have h1 : (U / ((1 + q) * (3 + β) * Z ^ 2)) ^ 2 ≤ 4 * (V / ((3 + β) * Z ^ 2)) * (999 / 1000 * (N / D - q / (1 + q))) := by
    rw [← sub_nonneg]
    have e : 4 * (V / ((3 + β) * Z ^ 2)) * (999 / 1000 * (N / D - q / (1 + q))) - (U / ((1 + q) * (3 + β) * Z ^ 2)) ^ 2 =
        (4 * (999 / 1000) * (N * (1 + q) - q * D) * (1 + q) * (3 + β) * Z ^ 2 * V - D * U ^ 2) /
          (D * ((1 + q) * (3 + β) * Z ^ 2) ^ 2) := by
      field_simp
    rw [e]
    exact div_nonneg h (by positivity)
  refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) ?_)
  exact mul_nonneg (by norm_num) (div_nonneg hpos (by positivity))

theorem case_two_scalar {β q : ℝ} (hβ : 0 < β) (hq : 7 / 5 * β < q) (h9 : q ≤ 9) :
    (q ^ 2 / (1 + q) - β / (3 + β) * β - (2 * (5 * (q - β) / (12 + 6 * (q - β))) - (5 * (q - β) / (12 + 6 * (q - β))) ^ 2) * (q - β) +
        9 * (5 * (q - β) / (12 + 6 * (q - β))) ^ 2) ^ 2 ≤
      4 * ((3 / (3 + β) - 3 / 20) * β + 9 * (5 * (q - β) / (12 + 6 * (q - β))) ^ 2) *
        (999 / 1000 * (log (1 + q) - q / (1 + q))) := by
  have hq0 : 0 < q := by linarith
  have hpos : 0 ≤ β * (3 - 3 / 20 * (3 + β)) * (12 + 6 * (q - β)) ^ 2 + 9 * (5 * (q - β)) ^ 2 * (3 + β) := by
    have : 0 ≤ 3 - 3 / 20 * (3 + β) := by linarith
    positivity
  obtain ⟨y, hy⟩ : ∃ y, β = q * y := ⟨β / q, by field_simp⟩
  have hy0 : 0 ≤ y := by
    by_contra hno
    nlinarith
  have hy1 : y ≤ 5 / 7 := by
    by_contra hno
    nlinarith
  rcases le_or_gt q 2 with h2 | h2
  · refine case_two_form hβ hq0 (by linarith) (by positivity) (log_one_add_ge hq0.le) hpos ?_
    have h3 := mul_nonneg (pow_nonneg hq0.le 3) (Poly.two_low hq0.le h2 hy0 hy1)
    rw [hy]
    refine nonneg_of_mul_nonneg_right (h3.trans (le_of_eq ?_)) (by norm_num : (0 : ℝ) < 625)
    ring
  · have hD : 0 < 54 + 18 * (q - 2) + (q - 2) ^ 2 := by nlinarith
    have h1 := log_high h2.le
    have e : 1098 / 1000 + 3 * (q - 2) * (4 + q) / (54 + 18 * (q - 2) + (q - 2) ^ 2) =
        (1098 / 1000 * (54 + 18 * (q - 2) + (q - 2) ^ 2) + 3 * (q - 2) * (4 + q)) / (54 + 18 * (q - 2) + (q - 2) ^ 2) := by
      field_simp
    rw [e] at h1
    refine case_two_form hβ hq0 (by linarith) hD h1 hpos ?_
    have h3 := mul_nonneg hq0.le (Poly.two_high h2.le h9 hy0 hy1)
    rw [hy]
    refine nonneg_of_mul_nonneg_right (h3.trans (le_of_eq ?_)) (by norm_num : (0 : ℝ) < 156250)
    ring

theorem case_two {β Y u s h W : ℝ} (hβ : 0 < β) (hβ9 : β ≤ 9) (hq : 7 / 5 * β < s - 1) (h9 : s - 1 ≤ 9)
    (hW : 0 ≤ W) (h2 : h ^ 2 ≤ Y * W) (hu : 0 < u) (hu1 : u < 1) (hc : 0 ≤ β - (s - 1) - h) (h4 : Y * (1 - u) ≤ 9 * u - h) :
    1 / 1000 * (log s - 1 + 1 / s) ≤ form β u s h W - (s - 1) + log s := by
  have hn : 0 < 3 + β := by linarith
  have hs : 0 < s := by linarith
  have h1 := case_two_scalar hβ hq h9
  rw [show 1 + (s - 1) = s by ring] at h1
  set r := s - 1 - β with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hZ : 0 < 12 + 6 * r := by linarith
  set a := 5 * r / (12 + 6 * r) with ha
  have ha0 : 0 < a := by positivity
  have hg : r ≤ -h := by rw [hr]; linarith
  -- the drift
  have h5 : (1 - u) * (2 * a * -h - a ^ 2 * (9 * u - h)) ≤ W := by
    have h6 : 0 < 9 * u - h := by linarith
    refine le_of_mul_le_mul_left ?_ h6
    have h7 : (1 - u) * h ^ 2 ≤ (9 * u - h) * W := by
      have := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hu1).le
      have := mul_le_mul_of_nonneg_right h4 hW
      linarith
    have h8 := mul_nonneg (sub_pos.2 hu1).le (sq_nonneg (-h - a * (9 * u - h)))
    linarith
  -- the coefficient of `-h`
  have h6 : (1 - a) ^ 2 ≤ 3 / (3 + β) := by
    have e : 1 - a = (12 + r) / (12 + 6 * r) := by rw [ha]; field_simp; ring
    rw [e, div_pow, div_le_div_iff₀ (by positivity) hn]
    have hβr : β ≤ 5 / 2 * r := by rw [hr]; linarith
    rcases le_or_gt r 3 with h3 | h3
    · have h7 : (12 + r) ^ 2 * (3 + β) ≤ (12 + r) ^ 2 * (3 + 5 / 2 * r) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h8 : 0 ≤ r ^ 2 * (45 - 5 / 2 * r) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    · have h7 : (12 + r) ^ 2 * (3 + β) ≤ (12 + r) ^ 2 * 12 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      nlinarith
  have h7 : 0 ≤ (1 - u) * ((3 / (3 + β) - (1 - a) ^ 2) * (-h - r)) :=
    mul_nonneg (sub_pos.2 hu1).le (mul_nonneg (by linarith) (by linarith))
  have h8 : 0 ≤ 3 / 20 * (β - (s - 1) - h) * (1 - u) ^ 2 / u := by positivity
  set M := (s - 1) ^ 2 / s - β / (3 + β) * β - (2 * a - a ^ 2) * r + 9 * a ^ 2 with hM
  set B := (3 / (3 + β) - 3 / 20) * β + 9 * a ^ 2 with hB
  have hB0 : 0 < B := by
    have : 0 < 3 / (3 + β) - 3 / 20 := by rw [sub_pos, div_lt_div_iff₀ (by norm_num) hn]; linarith
    positivity
  have h9 := quad_nonneg (x := 1 - u) hB0 h1
  have h10 : log s - (s - 1) / s = log s - 1 + 1 / s := by field_simp; ring
  rw [h10] at h9
  have e : form β u s h W - (s - 1) + log s - (log s - 1 + 1 / s - M * (1 - u) + B * (1 - u) ^ 2) =
      3 / 20 * (β - (s - 1) - h) * (1 - u) ^ 2 / u + (1 - u) * ((3 / (3 + β) - (1 - a) ^ 2) * (-h - r)) +
        (W - (1 - u) * (2 * a * -h - a ^ 2 * (9 * u - h))) := by
    have e1 : β / (3 + β) = 1 - 3 / (3 + β) := by field_simp; ring
    have e2 : u * (s - 1) ^ 2 / s = (s - 1) - 1 + 1 / s - (1 - u) * ((s - 1) ^ 2 / s) := by field_simp; ring
    rw [form, hM, hB, e1, e2, hr]
    ring
  linarith

/-! ## Case 3 -/

/-- `s - 1 - log s` for `s = t ^ 2`, bounded by a rational function. -/
theorem excess_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    t ^ 2 - 1 - log (t ^ 2) ≤ ((1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t))) / (t * (2 + t)) := by
  have h := neg_two_log_le h0 h1
  rw [log_pow, sub_div, mul_div_cancel_right₀ _ (by positivity)]
  push_cast
  linarith

/-- The last step of case 3: from a quadratic polynomial in `u` with discriminant at most `0`. -/
theorem case_three_end {F A B C u : ℝ} (hu : 0 < u) (hA : 0 < A) (h : C ^ 2 ≤ 4 * A * B) (hF : F = A * u + B / u - C) : 0 ≤ F := by
  have h1 := quad_nonneg (x := u) hA h
  rw [hF, show A * u + B / u - C = (A * u ^ 2 - C * u + B) / u by field_simp; ring]
  positivity

/-- The number `ℓ` of `excess_le`, with the margin. -/
noncomputable def ell (t : ℝ) : ℝ := 1001 / 1000 * (((1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t))) / (t * (2 + t)))

theorem case_three_mid_scalar {t h : ℝ} (h0 : 0 < t) (h1 : t < 1) (hh : 0 ≤ h) (hd : h ≤ 1 - t ^ 2) :
    (2 * (3 / 20 * (1 - t ^ 2 - h)) + h ^ 2 / 9 + (1 - t ^ 2 - h) ^ 2 / 16 + ell t) ^ 2 ≤
      4 * ((1 - t ^ 2) ^ 2 / t ^ 2 + 3 / 20 * (1 - t ^ 2 - h)) * (3 / 20 * (1 - t ^ 2 - h) + h ^ 2 / 9) := by
  have hd0 : 0 < 1 - t ^ 2 := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, h = (1 - t ^ 2) * y := ⟨h / (1 - t ^ 2), by field_simp⟩
  have hy0 : 0 ≤ y := by
    by_contra hno
    nlinarith
  have hy1 : y ≤ 1 := by
    by_contra hno
    nlinarith
  have h2 : 0 ≤ 324000000 * (4 * ((1 - t ^ 2) ^ 2 + 3 / 20 * (1 - t ^ 2 - h) * t ^ 2) * (3 / 20 * (1 - t ^ 2 - h) + h ^ 2 / 9) *
      (2 + t) ^ 2 - ((2 * (3 / 20 * (1 - t ^ 2 - h)) + h ^ 2 / 9 + (1 - t ^ 2 - h) ^ 2 / 16) * (t * (2 + t)) +
        1001 / 1000 * ((1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t)))) ^ 2) := by
    have h3 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith) 3
    rw [hy]
    rcases le_total t (1 / 2) with ht | ht
    · rcases le_total y (1 / 2) with hy2 | hy2
      · exact (mul_nonneg h3 (Poly.three_mid1 h0.le ht hy0 hy2)).trans (le_of_eq (by ring))
      · rcases le_total t (1 / 4) with ht2 | ht2
        · exact (mul_nonneg h3 (Poly.three_mid2 h0.le ht2 hy2 hy1)).trans (le_of_eq (by ring))
        · exact (mul_nonneg h3 (Poly.three_mid3 ht2 ht hy2 hy1)).trans (le_of_eq (by ring))
    · rcases le_total y (1 / 2) with hy2 | hy2
      · exact (mul_nonneg h3 (Poly.three_mid4 ht h1.le hy0 hy2)).trans (le_of_eq (by ring))
      · exact (mul_nonneg h3 (Poly.three_mid5 ht h1.le hy2 hy1)).trans (le_of_eq (by ring))
  have h3 := nonneg_of_mul_nonneg_right h2 (by norm_num)
  rw [← sub_nonneg]
  have e : 4 * ((1 - t ^ 2) ^ 2 / t ^ 2 + 3 / 20 * (1 - t ^ 2 - h)) * (3 / 20 * (1 - t ^ 2 - h) + h ^ 2 / 9) -
      (2 * (3 / 20 * (1 - t ^ 2 - h)) + h ^ 2 / 9 + (1 - t ^ 2 - h) ^ 2 / 16 + ell t) ^ 2 =
      (4 * ((1 - t ^ 2) ^ 2 + 3 / 20 * (1 - t ^ 2 - h) * t ^ 2) * (3 / 20 * (1 - t ^ 2 - h) + h ^ 2 / 9) *
      (2 + t) ^ 2 - ((2 * (3 / 20 * (1 - t ^ 2 - h)) + h ^ 2 / 9 + (1 - t ^ 2 - h) ^ 2 / 16) * (t * (2 + t)) +
        1001 / 1000 * ((1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t)))) ^ 2) / (t * (2 + t)) ^ 2 := by
    rw [ell]
    generalize 2 * (3 / 20 * (1 - t ^ 2 - h)) + h ^ 2 / 9 + (1 - t ^ 2 - h) ^ 2 / 16 = C
    generalize 3 / 20 * (1 - t ^ 2 - h) + h ^ 2 / 9 = B
    generalize (1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t)) = L
    have : 2 + t ≠ 0 := by positivity
    field_simp
  rw [e]
  exact div_nonneg h3 (by positivity)

theorem case_three_neg_scalar {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (2 * (3 / 20 * (1 - t ^ 2)) + (1 - t ^ 2) ^ 2 / 7 + ell t) ^ 2 ≤
      4 * ((1 - t ^ 2) ^ 2 / t ^ 2 + 3 / 20 * (1 - t ^ 2)) * (3 / 20 * (1 - t ^ 2)) := by
  have h2 : 0 ≤ 49000000 * (4 * ((1 - t ^ 2) ^ 2 + 3 / 20 * (1 - t ^ 2) * t ^ 2) * (3 / 20 * (1 - t ^ 2)) * (2 + t) ^ 2 -
      ((2 * (3 / 20 * (1 - t ^ 2)) + (1 - t ^ 2) ^ 2 / 7) * (t * (2 + t)) +
        1001 / 1000 * ((1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t)))) ^ 2) :=
    (mul_nonneg (pow_nonneg (sub_pos.2 h1).le 3) (Poly.three_neg h0.le h1.le)).trans (le_of_eq (by ring))
  have h3 := nonneg_of_mul_nonneg_right h2 (by norm_num)
  rw [← sub_nonneg]
  have e : 4 * ((1 - t ^ 2) ^ 2 / t ^ 2 + 3 / 20 * (1 - t ^ 2)) * (3 / 20 * (1 - t ^ 2)) -
      (2 * (3 / 20 * (1 - t ^ 2)) + (1 - t ^ 2) ^ 2 / 7 + ell t) ^ 2 =
      (4 * ((1 - t ^ 2) ^ 2 + 3 / 20 * (1 - t ^ 2) * t ^ 2) * (3 / 20 * (1 - t ^ 2)) * (2 + t) ^ 2 -
      ((2 * (3 / 20 * (1 - t ^ 2)) + (1 - t ^ 2) ^ 2 / 7) * (t * (2 + t)) +
        1001 / 1000 * ((1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t)))) ^ 2) / (t * (2 + t)) ^ 2 := by
    rw [ell]
    generalize 2 * (3 / 20 * (1 - t ^ 2)) + (1 - t ^ 2) ^ 2 / 7 = C
    generalize (1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t)) = L
    have : 2 + t ≠ 0 := by positivity
    field_simp
  rw [e]
  exact div_nonneg h3 (by positivity)

theorem case_three_big_scalar {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ell t ≤ (1 - t ^ 2) ^ 2 * (2 / (3 * t) - 1 / 9) := by
  have h2 : 0 ≤ 9000 * ((2 / 3 - t / 9) * (2 + t) * (1 - t ^ 2) ^ 2 -
      1001 / 1000 * ((1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t)))) :=
    (mul_nonneg (pow_nonneg (sub_pos.2 h1).le 2) (Poly.three_big h0.le h1.le)).trans (le_of_eq (by ring))
  have h3 := nonneg_of_mul_nonneg_right h2 (by norm_num)
  rw [← sub_nonneg]
  have e : (1 - t ^ 2) ^ 2 * (2 / (3 * t) - 1 / 9) - ell t = ((2 / 3 - t / 9) * (2 + t) * (1 - t ^ 2) ^ 2 -
      1001 / 1000 * ((1 - t) * (1 + 5 * t) - (1 - t ^ 2) * (t * (2 + t)))) / (t * (2 + t)) := by
    rw [ell]
    have : 2 + t ≠ 0 := by positivity
    field_simp
  rw [e]
  exact div_nonneg h3 (by positivity)

theorem case_three {β Y u s h W : ℝ} (hβ : 0 < β) (hY : 0 ≤ Y) (hβY : β + Y ≤ 9) (hs : 0 < s) (hs1 : s < 1) (hW : 0 ≤ W)
    (h2 : h ^ 2 ≤ Y * W) (hu : 0 < u) (hu1 : u < 1) (hc : 0 ≤ β - (s - 1) - h) (h4 : Y * (1 - u) ≤ 9 * u - h) :
    1 / 1000 * (s - 1 - log s) ≤ form β u s h W - (s - 1) + log s := by
  have hn : 0 < 3 + β := by linarith
  obtain ⟨t, ht0, rfl⟩ : ∃ t > 0, s = t ^ 2 := ⟨√s, sqrt_pos.2 hs, (sq_sqrt hs.le).symm⟩
  have ht1 : t < 1 := by nlinarith
  have hℓ : 1001 / 1000 * (t ^ 2 - 1 - log (t ^ 2)) ≤ ell t := mul_le_mul_of_nonneg_left (excess_le ht0 ht1.le) (by norm_num)
  have hi : 0 < 1 - u := by linarith
  have hd : 0 < 1 - t ^ 2 := by linarith
  set δ := β / (3 + β) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 3 / 4 := by rw [hδ, div_le_div_iff₀ hn (by norm_num)]; linarith
  have eκ : (3 / (3 + β) - 3 / 20) * β = 3 * δ - 3 / 20 * β := by rw [hδ]; ring
  -- the part of `W` that (4) gives
  have hWu : 0 ≤ h → (1 - u) * h ^ 2 ≤ 9 * u * W := fun hh => by
    have h5 := mul_le_mul_of_nonneg_left h2 hi.le
    have h6 := mul_le_mul_of_nonneg_right h4 hW
    have h7 := mul_nonneg hh hW
    linarith
  have ef : form β u (t ^ 2) h W = u * (1 - t ^ 2) ^ 2 / t ^ 2 + 3 / 20 * (β + (1 - t ^ 2 - h)) * ((1 - u) ^ 2 / u) +
      (3 * δ - 3 / 20 * β) * (1 - u) ^ 2 - δ * (1 - u) * (1 - t ^ 2 - h) + W := by
    rw [form, eκ]; ring
  have hβu : 3 / 20 * β * (1 - u) ^ 2 ≤ 3 / 20 * β * ((1 - u) ^ 2 / u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ hu]
    nlinarith [sq_nonneg (1 - u)]
  rcases lt_or_ge (1 - t ^ 2) h with hh | hh
  · -- `h > 1 - s`
    have h5 := case_three_big_scalar ht0 ht1
    have h6 : (1 - t ^ 2) ^ 2 * (1 - u) / (9 * u) ≤ W := by
      rw [div_le_iff₀ (by positivity)]
      have h7 := hWu (by linarith)
      have h8 : (1 - t ^ 2) ^ 2 * (1 - u) ≤ h ^ 2 * (1 - u) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hh.le 2) hi.le
      linarith
    have h7 : (1 - t ^ 2) ^ 2 * (2 / (3 * t) - 1 / 9) ≤ u * (1 - t ^ 2) ^ 2 / t ^ 2 + (1 - t ^ 2) ^ 2 * (1 - u) / (9 * u) := by
      have e : u * (1 - t ^ 2) ^ 2 / t ^ 2 + (1 - t ^ 2) ^ 2 * (1 - u) / (9 * u) - (1 - t ^ 2) ^ 2 * (2 / (3 * t) - 1 / 9) =
          (1 - t ^ 2) ^ 2 * (u / t - 1 / 3) ^ 2 / u := by field_simp; ring
      have : 0 ≤ (1 - t ^ 2) ^ 2 * (u / t - 1 / 3) ^ 2 / u := by positivity
      linarith
    have h8 : 0 ≤ 3 / 20 * (β + (1 - t ^ 2 - h)) * ((1 - u) ^ 2 / u) :=
      mul_nonneg (by linarith) (by positivity)
    have h9 : 0 ≤ (3 * δ - 3 / 20 * β) * (1 - u) ^ 2 := by
      rw [← eκ]
      have : 0 ≤ 3 / (3 + β) - 3 / 20 := by rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hn]; linarith
      positivity
    have h10 : 0 ≤ δ * (1 - u) * (h - (1 - t ^ 2)) := mul_nonneg (by positivity) (by linarith)
    rw [ef]
    linarith
  rcases le_or_gt 0 h with h0 | h0
  · -- `0 ≤ h ≤ 1 - s`
    have h5 := case_three_mid_scalar ht0 ht1 h0 hh
    have h6 : (1 - u) * h ^ 2 / (9 * u) ≤ W := by rw [div_le_iff₀ (by positivity)]; linarith [hWu h0]
    have h7 : -((1 - t ^ 2 - h) ^ 2 / 16) ≤ 3 * δ * (1 - u) ^ 2 - δ * (1 - u) * (1 - t ^ 2 - h) := by
      have h8 := mul_nonneg hδ0.le (sq_nonneg (1 - u - (1 - t ^ 2 - h) / 6))
      have h9 := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg (1 - t ^ 2 - h))
      linarith
    have h8 := case_three_end (F := _) hu (A := (1 - t ^ 2) ^ 2 / t ^ 2 + 3 / 20 * (1 - t ^ 2 - h)) (by
      have : 0 ≤ 1 - t ^ 2 - h := by linarith
      positivity) h5 rfl
    have e1 : u * (1 - t ^ 2) ^ 2 / t ^ 2 = (1 - t ^ 2) ^ 2 / t ^ 2 * u := by ring
    have e2 : 3 / 20 * (1 - t ^ 2 - h) * ((1 - u) ^ 2 / u) + (1 - u) * h ^ 2 / (9 * u) =
        3 / 20 * (1 - t ^ 2 - h) * u + (3 / 20 * (1 - t ^ 2 - h) + h ^ 2 / 9) / u - 2 * (3 / 20 * (1 - t ^ 2 - h)) - h ^ 2 / 9 := by
      field_simp; ring
    rw [ef, e1]
    linarith
  · -- `h < 0`
    have h5 := case_three_neg_scalar ht0 ht1
    have h6 : h ^ 2 / 9 ≤ W := by
      have := mul_le_mul_of_nonneg_right (show Y ≤ 9 by linarith) hW
      linarith
    have h7 : -((1 - t ^ 2) ^ 2 / 7) ≤ 3 * δ * (1 - u) ^ 2 - δ * (1 - u) * (1 - t ^ 2 - h) + h ^ 2 / 9 := by
      have h8 := mul_nonneg hδ0.le (sq_nonneg (1 - u - 8 / 21 * (1 - t ^ 2)))
      have h9 := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg (1 - t ^ 2))
      have h10 := sq_nonneg (h / 3 + 3 / 2 * δ * (1 - u))
      have h11 := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hδ0.le (sq_nonneg (1 - u)))
      linarith
    have h8 := case_three_end (F := _) hu (A := (1 - t ^ 2) ^ 2 / t ^ 2 + 3 / 20 * (1 - t ^ 2)) (by positivity) h5 rfl
    have h9 : 3 / 20 * (1 - t ^ 2) * ((1 - u) ^ 2 / u) ≤ 3 / 20 * (1 - t ^ 2 - h) * ((1 - u) ^ 2 / u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e1 : u * (1 - t ^ 2) ^ 2 / t ^ 2 = (1 - t ^ 2) ^ 2 / t ^ 2 * u := by ring
    have e2 : 3 / 20 * (1 - t ^ 2) * ((1 - u) ^ 2 / u) =
        3 / 20 * (1 - t ^ 2) * u + 3 / 20 * (1 - t ^ 2) / u - 2 * (3 / 20 * (1 - t ^ 2)) := by field_simp; ring
    rw [ef, e1]
    linarith

/-! ## All cases -/

/-- The gain: not negative, and zero only for `s = 1`. -/
noncomputable def gain (s : ℝ) : ℝ := 1 / 1000 * min (log s - 1 + 1 / s) (s - 1 - log s)

theorem gain_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ gain s := by
  have h1 := log_le_sub_one_of_pos (inv_pos.2 hs)
  have h2 := log_le_sub_one_of_pos hs
  rw [log_inv] at h1
  refine mul_nonneg (by norm_num) (le_min ?_ (by linarith))
  rw [one_div]; linarith

theorem eq_one_of_gain {s : ℝ} (hs : 0 < s) (h : gain s = 0) : s = 1 := by
  by_contra hne
  have h1 := log_lt_sub_one_of_pos (inv_pos.2 hs) (fun h => hne (inv_eq_one.1 h))
  have h2 := log_lt_sub_one_of_pos hs hne
  rw [log_inv] at h1
  have h3 : 0 < min (log s - 1 + 1 / s) (s - 1 - log s) := lt_min (by rw [one_div]; linarith) (by linarith)
  rw [gain] at h
  linarith

theorem gain_continuousOn : ContinuousOn gain (Set.Ioi 0) := by
  have h1 : ContinuousOn log (Set.Ioi 0) := continuousOn_log.mono fun x hx => ne_of_gt hx
  have h2 : ContinuousOn (fun s : ℝ => 1 / s) (Set.Ioi 0) := continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx
  unfold gain
  exact continuousOn_const.mul (ContinuousOn.inf ((h1.sub continuousOn_const).add h2) ((continuousOn_id.sub continuousOn_const).sub h1))

/-- **The inequality for three numbers.** -/
theorem key {β Y u s h W : ℝ} (hβ : 0 < β) (hY : 0 ≤ Y) (hβY : β + Y ≤ 9) (hs : 0 < s) (hq : s - 1 ≤ 9) (hW : 0 ≤ W)
    (h2 : h ^ 2 ≤ Y * W) (hu : 0 < u) (hc : 0 ≤ β - (s - 1) - h) (h4 : Y * (1 - u) ≤ 9 * u - h) :
    gain s ≤ form β u s h W - (s - 1) + log s := by
  have h1 : gain s ≤ 1 / 1000 * (log s - 1 + 1 / s) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have h3 : gain s ≤ 1 / 1000 * (s - 1 - log s) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  rcases le_or_gt 1 u with hu1 | hu1
  · exact h1.trans (case_one hβ hY hβY hs hq hW h2 hu hc (Or.inl hu1))
  rcases lt_or_ge s 1 with hs1 | hs1
  · exact h3.trans (case_three hβ hY hβY hs hs1 hW h2 hu hu1 hc h4)
  rcases le_or_gt (s - 1) (7 / 5 * β) with hb | hb
  · exact h1.trans (case_one hβ hY hβY hs hq hW h2 hu hc (Or.inr ⟨hs1, hb⟩))
  · exact h1.trans (case_two hβ (by linarith) hb hq hW h2 hu hu1 hc h4)

/-! ## Mixtures -/

/-- The function `H` of `ERWEITERUNG.md`. -/
noncomputable def hfun (β x : ℝ) : ℝ := (3 / (3 + β) - 3 / 20) * (x - 1) + 3 / 20 * (1 - 1 / x)

/-- The tangent of the convex function `x ↦ hfun β x * (x - v)`. -/
theorem hfun_tangent {β v x u : ℝ} (hκ : 0 ≤ 3 / (3 + β) - 3 / 20) (hv : 0 ≤ v) (hx : 0 < x) (hu : 0 < u) :
    hfun β u * (u - v) + ((3 / (3 + β) - 3 / 20) * (2 * u - 1 - v) + 3 / 20 * (1 - v / u ^ 2)) * (x - u) ≤ hfun β x * (x - v) := by
  have e : hfun β x * (x - v) - (hfun β u * (u - v) +
      ((3 / (3 + β) - 3 / 20) * (2 * u - 1 - v) + 3 / 20 * (1 - v / u ^ 2)) * (x - u)) =
      (3 / (3 + β) - 3 / 20) * (x - u) ^ 2 + 3 / 20 * (v * (x - u) ^ 2 / (x * u ^ 2)) := by
    unfold hfun
    generalize 3 / (3 + β) - 3 / 20 = κ
    field_simp
    ring
  have : 0 ≤ 3 / 20 * (v * (x - u) ^ 2 / (x * u ^ 2)) := by positivity
  nlinarith [mul_nonneg hκ (sq_nonneg (x - u))]

open Finset in
/-- **The inequality for mixtures.** Type `i` has the probability `p i` and the mean duration `r i` after the infectious stage, in
units of the infectious stage. -/
theorem mixture {ι : Type*} [Fintype ι] {p r u : ι → ℝ} {β v : ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hr : ∀ i, 0 ≤ r i)
    (hβ : 0 < β) (hv : 0 < v) (hu : ∀ i, 0 < u i) (h9 : β + β * ∑ i, p i * r i ≤ 9)
    (hr9 : ∀ i, 0 < p i → β * r i ≤ β * (∑ i, p i * r i) + 9) {s m G : ℝ} (hG : G = ∑ i, p i * r i * (u i - 1))
    (hm : m = (1 - ∑ i, p i) * v + ∑ i, p i * u i) (hse : s = 1 + β * (1 - v - G)) (hs : 0 < s) (hq : s - 1 ≤ 9) :
    gain s ≤ log s - m * (1 - 1 / s) - (β * ∑ i, p i * (hfun β (u i) * (v - u i)) +
      β * ∑ i, p i * r i * ((u i - 1) * (v - u i)) - β * G * (v - m)) := by
  set θ := ∑ i, p i * r i with hθ
  set W := β * ∑ i, p i * r i * (u i - 1) ^ 2 with hWd
  have hσ : ∀ i, 0 ≤ p i * r i := fun i => mul_nonneg (hp i) (hr i)
  have hθ0 : 0 ≤ θ := sum_nonneg fun i _ => hσ i
  have hW : 0 ≤ W := mul_nonneg hβ.le (sum_nonneg fun i _ => mul_nonneg (hσ i) (sq_nonneg _))
  have hn : 0 < 3 + β := by linarith
  have hκ : 0 ≤ 3 / (3 + β) - 3 / 20 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hn]
    linarith [mul_nonneg hβ.le hθ0]
  have hm0 : 0 < m := by
    rw [hm]
    have h1 : 0 ≤ ∑ i, p i * u i := sum_nonneg fun i _ => mul_nonneg (hp i) (hu i).le
    rcases hp1.lt_or_eq with h | h
    · have := mul_pos (sub_pos.2 h) hv
      linarith
    · rw [h, sub_self, zero_mul, zero_add]
      refine lt_of_le_of_ne h1 fun h0 => ?_
      have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i) (hu i).le).1 h0.symm
      have h3 : ∑ i, p i = 0 := sum_eq_zero fun i hi => (mul_eq_zero.1 (h2 i hi)).resolve_right (hu i).ne'
      rw [h3] at h
      exact zero_ne_one h
  -- Cauchy-Schwarz
  have hcs : (β * G) ^ 2 ≤ β * θ * W := by
    have h1 : G ^ 2 ≤ θ * ∑ i, p i * r i * (u i - 1) ^ 2 := by
      rw [hG, hθ]
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hσ i) (fun i _ => mul_nonneg (hσ i) (sq_nonneg _))
        fun i _ => le_of_eq (by ring)
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
    rw [hWd]
    linarith
  -- the condition on the longest type
  have hlong : β * θ * (1 - m) ≤ 9 * m - β * G := by
    have h1 : β * G + β * θ = ∑ i, p i * (β * r i) * u i := by
      rw [hG, hθ, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, p i * (β * r i) * u i ≤ ∑ i, p i * (β * θ + 9) * u i := sum_le_sum fun i _ => by
      rcases (hp i).eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr9 i h) h.le) (hu i).le
    have h3 : ∑ i, p i * (β * θ + 9) * u i = (β * θ + 9) * ∑ i, p i * u i := by
      generalize β * θ + 9 = K
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have h4 : (β * θ + 9) * ∑ i, p i * u i ≤ (β * θ + 9) * m := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hm]
      linarith [mul_nonneg (sub_nonneg.2 hp1) hv.le]
    linarith
  -- Jensen
  have hjen : hfun β m * (m - v) ≤ ∑ i, p i * (hfun β (u i) * (u i - v)) := by
    set L := (3 / (3 + β) - 3 / 20) * (2 * m - 1 - v) + 3 / 20 * (1 - v / m ^ 2) with hL
    have h1 : ∑ i, p i * (hfun β m * (m - v) + L * (u i - m)) ≤ ∑ i, p i * (hfun β (u i) * (u i - v)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfun_tangent hκ hv.le (hu i) hm0) (hp i)
    have h2 : ∑ i, p i * (hfun β m * (m - v) + L * (u i - m)) =
        (∑ i, p i) * (hfun β m * (m - v)) + L * (∑ i, p i * u i - (∑ i, p i) * m) := by
      generalize hfun β m * (m - v) = A
      rw [sum_mul, sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h3 := mul_le_mul_of_nonneg_left (hfun_tangent (x := v) hκ hv.le hv hm0) (sub_nonneg.2 hp1)
    rw [← hL, sub_self, mul_zero, mul_zero] at h3
    have h4 : ∑ i, p i * u i - (∑ i, p i) * m = -((1 - ∑ i, p i) * (v - m)) := by linarith
    rw [h4] at h2
    linarith
  have hk := key (Y := β * θ) (u := m) (h := β * G) (W := W) hβ (by positivity) h9 hs hq hW hcs hm0
    (by rw [hse]; nlinarith [mul_pos hβ hv]) hlong
  refine hk.trans ?_
  have e1 : ∑ i, p i * (hfun β (u i) * (v - u i)) = -∑ i, p i * (hfun β (u i) * (u i - v)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : β * ∑ i, p i * r i * ((u i - 1) * (v - u i)) = -W + β * (v - 1) * G := by
    rw [hWd, hG, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e3 : form β m s (β * G) W - (s - 1) + log s = log s - m * (1 - 1 / s) + β * G * (1 - m) + W + β * (hfun β m * (m - v)) := by
    have hv' : v = 1 - G - (s - 1) / β := by rw [hse]; field_simp; ring
    have e4 : β / (3 + β) = 1 - 3 / (3 + β) := by field_simp; ring
    rw [form, hfun, hv', e4]
    generalize 3 / (3 + β) = κ
    field_simp
    ring
  rw [e1, e2, e3]
  have := mul_le_mul_of_nonneg_left hjen hβ.le
  linarith

end SIRS.MixedProtection
