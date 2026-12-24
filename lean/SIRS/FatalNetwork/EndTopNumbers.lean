module

public import SIRS.FatalNetwork.EndTop

@[expose] public section

/-!
# An inequality between four numbers

Section 8a of `verallgemeinerung/todesfaelle-netz/SATZ.md`, case 5, from (20) on. Here `d = 2 - 2 √(1 - a)`, so
`a = d * (1 - d / 4)`, `j = (1 - μ) / μ`, `u = 1 / q ^ 2 - 1`, and `l = ℓ - n`.
-/

open Real

namespace SIRS.FatalNetwork

variable {q μ d l j u : ℝ}

/-- The end of the admissible interval for `d ≤ 1`. Here `z` is a rescaled `j`. -/
theorem corner_poly {z : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hz : 0 ≤ z) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hW : 0 ≤ 1 + q - (1 - d / 4) * z) :
    0 ≤ 2 * q ^ 2 + (1 + q - (1 - d / 4) * z) * (q * (1 - q) + (1 - q) ^ 2 * z / (q * d) - z) := by
  rcases le_or_gt 0 (q * (1 - q) + (1 - q) ^ 2 * z / (q * d) - z) with h | h
  · positivity
  have h1 : (1 - q) ^ 2 * z / q ≤ (1 - q) ^ 2 * z / (q * d) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  have h2 : 1 + q - (1 - d / 4) * z ≤ 1 + q - 3 / 4 * z := by nlinarith
  have h3 : 0 ≤ q * (1 - q) := mul_nonneg hq0.le (by linarith)
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - (1 - q) ^ 2 / q := ⟨_, rfl⟩
  have h4 : -(z * k) ≤ q * (1 - q) + (1 - q) ^ 2 * z / (q * d) - z := by
    have : z * k = z - (1 - q) ^ 2 * z / q := by rw [hk]; ring
    linarith
  have hk0 : 0 < z * k := by linarith
  have hk1 : 0 < k := by
    by_contra h5
    push Not at h5
    have := mul_nonneg hz (neg_nonneg.2 h5)
    linarith
  have h5 : (1 + q - 3 / 4 * z) * (z * k) ≤ (1 + q) ^ 2 / 3 * k := by
    have : (1 + q - 3 / 4 * z) * z ≤ (1 + q) ^ 2 / 3 := by nlinarith [sq_nonneg (1 + q - 3 / 2 * z)]
    have := mul_le_mul_of_nonneg_right this hk1.le
    linarith
  have h6 : (1 + q) ^ 2 / 3 * k ≤ 2 * q ^ 2 := by
    have e : (1 + q) ^ 2 / 3 * k * q = (1 + q) ^ 2 / 3 * (q - (1 - q) ^ 2) := by rw [hk]; field_simp
    have h7 : (1 + q) ^ 2 / 3 * (q - (1 - q) ^ 2) ≤ 2 * q ^ 2 * q := by
      have h8 : 0 ≤ q * (q - 3 / 5) ^ 2 := by positivity
      nlinarith [sq_nonneg (q ^ 2 - 32 / 100), sq_nonneg (q - 35 / 66)]
    rw [← e] at h7
    exact le_of_mul_le_mul_right h7 hq0
  have h7 : (1 + q - (1 - d / 4) * z) * -(q * (1 - q) + (1 - q) ^ 2 * z / (q * d) - z)
      ≤ (1 + q - 3 / 4 * z) * (z * k) := mul_le_mul h2 (by linarith) (by linarith) (by linarith)
  linarith

/-- (20) for `d ≤ 1`. -/
theorem corner_small (hq0 : 0 < q) (hq1 : q < 1) (hμ0 : 0 < μ) (hj0 : 0 ≤ j) (hj : μ * (1 + j) = 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hl : 0 ≤ l) (hu : u = 1 / q ^ 2 - 1)
    (hN : 0 ≤ 1 - l * u + j * (d * (1 - d / 4)) * l) :
    0 ≤ 2 * hfun q + 2 * μ * l * (1 - q) ^ 2 / q
      + (1 - μ) * d * (1 - q - l * u + j * (d * (1 - d / 4)) * l) := by
  have hh := VaccinatedNetwork.sq_le_hfun hq0 hq1.le
  have hμ1 : 1 - μ = μ * j := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = u - j * (d * (1 - d / 4)) := ⟨_, rfl⟩
  have e1 : 1 - q - l * u + j * (d * (1 - d / 4)) * l = 1 - q - l * v := by rw [hv]; ring
  have hN' : l * v ≤ 1 := by rw [hv]; linarith
  rw [e1, hμ1]
  have ht : 0 < 1 - q := by linarith
  rcases le_or_gt v 0 with h | h
  · have h1 : 0 ≤ 1 - q - l * v := by nlinarith
    have h2 : 0 ≤ hfun q := le_trans (by positivity) hh
    positivity
  -- the value at the end of the interval
  have key : 0 ≤ ((1 - q) ^ 2 * (1 + j) - j * d * q) * v + 2 * (1 - q) ^ 2 / q := by
    obtain ⟨z, hz⟩ : ∃ z, z = j * d * q ^ 2 / (1 - q) := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by rw [hz]; positivity
    have hjz : j = z * (1 - q) / (d * q ^ 2) := by rw [hz]; field_simp
    have hvz : v = (1 - q) * (1 + q - (1 - d / 4) * z) / q ^ 2 := by
      rw [hv, hu, hjz]; field_simp; ring
    have hW : 0 ≤ 1 + q - (1 - d / 4) * z := by
      have : 0 < (1 - q) * (1 + q - (1 - d / 4) * z) := by
        have h3 : (1 - q) * (1 + q - (1 - d / 4) * z) = v * q ^ 2 := by rw [hvz]; field_simp
        rw [h3]; positivity
      exact ((mul_pos_iff_of_pos_left ht).1 this).le
    have h3 := corner_poly hq0 hq1.le hz0 hd0 hd1 hW
    have e : ((1 - q) ^ 2 * (1 + j) - j * d * q) * v + 2 * (1 - q) ^ 2 / q
        = (1 - q) ^ 2 / q ^ 3 * (2 * q ^ 2 + (1 + q - (1 - d / 4) * z)
          * (q * (1 - q) + (1 - q) ^ 2 * z / (q * d) - z)) := by
      rw [hvz, hjz]; field_simp; ring
    rw [e]; positivity
  -- linear in `l`
  have h1 : 0 ≤ (1 - l * v) * (2 * hfun q + μ * j * d * (1 - q)) := by
    have : 0 ≤ hfun q := le_trans (by positivity) hh
    exact mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ l * μ * (((1 - q) ^ 2 * (1 + j) - j * d * q) * v + 2 * (1 - q) ^ 2 / q) := by positivity
  have h3 : l * v * ((1 - q) ^ 2) ≤ l * v * (2 * hfun q) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : l * μ * (((1 - q) ^ 2 * (1 + j) - j * d * q) * v + 2 * (1 - q) ^ 2 / q)
      = l * v * (1 - q) ^ 2 * (μ * (1 + j)) - l * v * (μ * j * d * q) + 2 * μ * l * (1 - q) ^ 2 / q := by ring
  rw [e2, hj] at h2
  linarith

/-- One line of the table. -/
theorem table_line {a b c : ℝ} (ha : 0 < a) (hab : a ≤ q) (hqb : q ≤ b) (hb : b ≤ 77 / 100) (hj0 : 0 ≤ j)
    (hu : u = 1 / q ^ 2 - 1) (hc : c ≤ -log b)
    (h : (4 * ((1 - a) * ((1 + a) / (3 * a ^ 2) - 1)) + 225 / 100) ^ 2 / 100 ≤ 2 * (b - 1 + c)) :
    j / (1 + j) * (u / 3 - (1 - q) - j / 4) ≤ 2 * hfun q := by
  have hq0 : 0 < q := by linarith
  have hb0 : 0 < b := by linarith
  have h2 : 2 * (b - 1 + c) ≤ 2 * hfun q := by
    unfold hfun
    have h6 := log_le_sub_one_of_pos (div_pos hq0 hb0)
    rw [log_div hq0.ne' hb0.ne'] at h6
    have h7 : q / b - 1 ≤ q - b := by
      rw [div_sub_one hb0.ne', div_le_iff₀ hb0]; nlinarith
    linarith
  refine le_trans ?_ (h.trans h2)
  have h3 : u / 3 - (1 - q) ≤ (1 - a) * ((1 + a) / (3 * a ^ 2) - 1) := by
    have e : ∀ x : ℝ, 0 < x → (1 - x) * ((1 + x) / (3 * x ^ 2) - 1) = (1 / x ^ 2 - 1) / 3 - (1 - x) := by
      intro x hx; field_simp; ring
    rw [e a ha, hu]
    have h4 : 1 / a ^ 2 - 1 / q ^ 2 = (q - a) * ((q + a) / (a ^ 2 * q ^ 2)) := by field_simp; ring
    have h5 : 3 ≤ (q + a) / (a ^ 2 * q ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h6 : a * q ≤ 77 / 100 * (77 / 100) := mul_le_mul (by linarith) (by linarith) hq0.le (by norm_num)
      have h7 : a * q * (a * q) ≤ 77 / 100 * (77 / 100) * (a * q) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
      nlinarith [mul_pos ha hq0]
    have h6 : (q - a) * 3 ≤ (q - a) * ((q + a) / (a ^ 2 * q ^ 2)) :=
      mul_le_mul_of_nonneg_left h5 (by linarith)
    linarith
  generalize (1 - a) * ((1 + a) / (3 * a ^ 2) - 1) = A at *
  have h4 : j / (1 + j) * (u / 3 - (1 - q) - j / 4) ≤ j / (1 + j) * (A - j / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h4.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  rcases le_or_gt (A - j / 4) 0 with h5 | h5
  · have : j * (A - j / 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hj0 h5
    have : 0 ≤ (4 * A + 225 / 100) ^ 2 / 100 * (1 + j) := by positivity
    linarith
  · have h6 : j ≤ (36 / 100 + 16 / 100 * j) * (1 + j) := by nlinarith [sq_nonneg (j - 3 / 2)]
    have h7 := mul_le_mul_of_nonneg_right h6 h5.le
    have h8 : (36 / 100 + 16 / 100 * j) * (A - j / 4) ≤ (4 * A + 225 / 100) ^ 2 / 100 := by
      nlinarith [sq_nonneg (225 / 100 + j - (4 * A - j))]
    have h9 := mul_le_mul_of_nonneg_right h8 (by linarith : 0 ≤ 1 + j)
    linarith

theorem table (hq : 3678 / 10000 ≤ q) (hq1 : q ≤ 1) (hj0 : 0 ≤ j) (hu : u = 1 / q ^ 2 - 1) :
    j / (1 + j) * (u / 3 - (1 - q) - j / 4) ≤ 2 * hfun q := by
  have hq0 : 0 < q := by linarith
  have l2 : 6931 / 10000 ≤ -log (1 / 2) := by
    rw [one_div, log_inv, neg_neg]; linarith [log_two_gt_d9]
  have half : ∀ x c : ℝ, 0 < x → c ≤ -log x → 6931 / 10000 + c ≤ -log (1 / 2 * x) := fun x c hx hc => by
    rw [log_mul (by norm_num) hx.ne']; linarith
  have lg : ∀ g : ℝ, 0 ≤ g → g < 1 → 2 * g / (2 - g) ≤ -log (1 - g) := fun g => neg_log_one_sub_ge
  rcases le_total q (375 / 1000) with h1 | h1
  · refine table_line (a := 3678 / 10000) (b := 375 / 1000) (c := 6931 / 10000 + 2857 / 10000) (by norm_num) hq h1
      (by norm_num) hj0 hu ?_ (by norm_num)
    have := half (3 / 4) (2857 / 10000) (by norm_num) (le_trans (by norm_num) ((lg (1 / 4) (by norm_num)
      (by norm_num)).trans (by norm_num)))
    norm_num at this ⊢; exact this
  rcases le_total q (39 / 100) with h2 | h2
  · refine table_line (a := 375 / 1000) (b := 39 / 100) (c := 6931 / 10000 + 2471 / 10000) (by norm_num) h1 h2
      (by norm_num) hj0 hu ?_ (by norm_num)
    have := half (39 / 50) (2471 / 10000) (by norm_num) (le_trans (by norm_num) ((lg (11 / 50) (by norm_num)
      (by norm_num)).trans (by norm_num)))
    norm_num at this ⊢; exact this
  rcases le_total q (42 / 100) with h3 | h3
  · refine table_line (a := 39 / 100) (b := 42 / 100) (c := 6931 / 10000 + 1739 / 10000) (by norm_num) h2 h3
      (by norm_num) hj0 hu ?_ (by norm_num)
    have := half (21 / 25) (1739 / 10000) (by norm_num) (le_trans (by norm_num) ((lg (4 / 25) (by norm_num)
      (by norm_num)).trans (by norm_num)))
    norm_num at this ⊢; exact this
  rcases le_total q (1 / 2) with h4 | h4
  · exact table_line (a := 42 / 100) (b := 1 / 2) (c := 6931 / 10000) (by norm_num) h3 h4
      (by norm_num) hj0 hu l2 (by norm_num)
  rcases le_total q (6 / 10) with h5 | h5
  · exact table_line (a := 1 / 2) (b := 6 / 10) (c := 1 / 2) (by norm_num) h4 h5 (by norm_num) hj0 hu
      (le_trans (by norm_num) ((lg (4 / 10) (by norm_num) (by norm_num)).trans (by norm_num)))
      (by norm_num)
  rcases le_total q (7 / 10) with h6 | h6
  · exact table_line (a := 6 / 10) (b := 7 / 10) (c := 352 / 1000) (by norm_num) h5 h6 (by norm_num) hj0 hu
      (le_trans (by norm_num) ((lg (3 / 10) (by norm_num) (by norm_num)).trans (by norm_num)))
      (by norm_num)
  rcases le_total q (77 / 100) with h7 | h7
  · exact table_line (a := 7 / 10) (b := 77 / 100) (c := 2598 / 10000) (by norm_num) h6 h7 (by norm_num) hj0 hu
      (le_trans (by norm_num) ((lg (23 / 100) (by norm_num) (by norm_num)).trans (by norm_num)))
      (by norm_num)
  · have h8 : u / 3 - (1 - q) - j / 4 ≤ 0 := by
      have h9 : u = (1 - q) * (1 + q) / q ^ 2 := by rw [hu]; field_simp; ring
      have h10 : u ≤ (1 - q) * 3 := by
        rw [h9, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have h9 := mul_nonneg (by positivity : 0 ≤ j / (1 + j)) (neg_nonneg.2 h8)
    have h10 := hfun_nonneg hq0
    linarith

/-- (20) for `1 ≤ d`. -/
theorem corner_large (hq0 : 0 < q) (hq1 : q ≤ 1) (hμ0 : 0 < μ) (hj0 : 0 ≤ j) (hj : μ * (1 + j) = 1)
    (hd1 : 1 ≤ d) (hd2 : d < 2) (hl : 0 ≤ l) (hla : d * (1 - d / 4) * (1 + l) ≤ 1) (hu : u = 1 / q ^ 2 - 1)
    (hN : 0 ≤ 1 - l * u + j * (d * (1 - d / 4)) * l) :
    0 ≤ 2 * hfun q + 2 * μ * l * (1 - q) ^ 2 / q
      + (1 - μ) * d * (1 - q - l * u + j * (d * (1 - d / 4)) * l) := by
  have hμj : 1 - μ = μ * j := by linarith
  have hμ1 : 0 ≤ 1 - μ := by rw [hμj]; positivity
  have h0 : 0 ≤ 2 * μ * l * (1 - q) ^ 2 / q := by positivity
  rcases le_or_gt q (3678 / 10000) with h | h
  · have h1 : 1 ≤ -log q := by
      have h2 := log_le_log hq0 h
      have h3 : log (3678 / 10000) ≤ -1 := by
        rw [log_le_iff_le_exp (by norm_num)]
        exact le_trans (by norm_num) exp_neg_one_gt_d9.le
      linarith
    have h2 : (1 - μ) * d * -q ≤ (1 - μ) * d * (1 - q - l * u + j * (d * (1 - d / 4)) * l) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (1 - μ) * d * q ≤ 2 * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq0.le
      nlinarith
    unfold hfun
    linarith
  have ht := table h.le hq1 hj0 hu
  have hμe : j / (1 + j) = 1 - μ := by rw [div_eq_iff (by linarith)]; linarith
  rw [hμe] at ht
  obtain ⟨v, hv⟩ : ∃ v, v = u - j * (d * (1 - d / 4)) := ⟨_, rfl⟩
  have e1 : 1 - q - l * u + j * (d * (1 - d / 4)) * l = 1 - q - l * v := by rw [hv]; ring
  rw [e1]
  rcases le_or_gt v 0 with h1 | h1
  · have h2 : 0 ≤ 1 - q - l * v := by nlinarith
    have h3 := hfun_nonneg hq0
    positivity
  have h2 : d * l ≤ 1 / 3 := by
    have h3 : d * l * (1 - d / 4) ≤ 1 / 3 * (1 - d / 4) := by nlinarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  have h3 : v ≤ u - j * (3 / 4) := by
    have : 3 / 4 ≤ d * (1 - d / 4) := by nlinarith
    rw [hv]; nlinarith
  have h4 : d * l * v ≤ 1 / 3 * (u - j * (3 / 4)) := by
    have := mul_le_mul_of_nonneg_right h2 h1.le
    linarith
  have h5 : (1 - q) * 1 ≤ (1 - q) * d := mul_le_mul_of_nonneg_left hd1 (by linarith)
  have h6 : (1 - μ) * -(u / 3 - (1 - q) - j / 4) ≤ (1 - μ) * (d * (1 - q - l * v)) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ1
  linarith

/-- (20). -/
theorem corner (hq0 : 0 < q) (hq1 : q < 1) (hμ0 : 0 < μ) (hj0 : 0 ≤ j) (hj : μ * (1 + j) = 1)
    (hd0 : 0 < d) (hd2 : d < 2) (hl : 0 ≤ l) (hla : d * (1 - d / 4) * (1 + l) ≤ 1) (hu : u = 1 / q ^ 2 - 1)
    (hN : 0 ≤ 1 - l * u + j * (d * (1 - d / 4)) * l) :
    0 ≤ 2 * hfun q + 2 * μ * l * (1 - q) ^ 2 / q
      + (1 - μ) * d * (1 - q - l * u + j * (d * (1 - d / 4)) * l) := by
  rcases le_total d 1 with h | h
  · exact corner_small hq0 hq1 hμ0 hj0 hj hd0 h hl hu hN
  · exact corner_large hq0 hq1.le hμ0 hj0 hj h hd2 hl hla hu hN

end SIRS.FatalNetwork
