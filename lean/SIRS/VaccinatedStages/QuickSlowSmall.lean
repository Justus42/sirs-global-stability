module

public import SIRS.VaccinatedStages.QuickSlowBounds

@[expose] public section

/-!
# Two infectious stages with vaccination: the second stage alone, small `R0`

`small_second`: the inequality for `secondSupply` if the susceptible people do not enter the Lyapunov
function otherwise. Here `X = T - y ≥ 1`, `P = R0 - 1`, and `P` must be at most `1`, or a little more
if `T` is not large. With `w = e / v` and `t = 1 - s` it is `small_core`, for `1 / 2 ≤ w` by
`small_near` and for `w ≤ 1 / 2` by `small_far`. Most coefficients of the polynomials in these proofs
are not negative.
-/

namespace SIRS.VaccinatedStages

/-- Four times the determinant of the form in `secondSupply`. -/
def smallJ (X y : ℝ) : ℝ := 4 * X * (1 + y) - 1

/-- The coefficient of `(v - 1) ^ 2` for `e = w v`. -/
def smallK (X y w : ℝ) : ℝ := X + y + (X + y - 2) * y + w * (2 * y - 1 + w)

variable {X y w : ℝ}

theorem smallJ_pos (hX : 1 ≤ X) (hy : 0 ≤ y) : 0 < smallJ X y := by
  have := mul_nonneg (by linarith : 0 ≤ X) hy
  unfold smallJ; linarith

theorem smallK_pos (hX : 1 ≤ X) (hy : 0 ≤ y) (w : ℝ) : 0 < smallK X y w := by
  have h : 4 * smallK X y w = (2 * w + 2 * y - 1) ^ 2 + smallJ X y := by
    unfold smallK smallJ; ring
  have := smallJ_pos hX hy
  have := sq_nonneg (2 * w + 2 * y - 1)
  linarith

theorem small_near (hX : 1 ≤ X) (hy : 0 ≤ y) (hw : 1 / 2 ≤ w) (hw1 : w ≤ 7 / 3) :
    X * smallK X y w < (1 + 3 / 4 * (X + y)) * smallJ X y * w := by
  obtain ⟨p, hp⟩ : ∃ p, p = X - 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 6 / 11 * w - 3 / 11 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact sub_nonneg.2 hX
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hX' : X = 1 + p := by rw [hp]; ring
  have hw' : w = 11 / 6 * a + 1 / 2 := by rw [ha]; ring
  have key : (1 + 3 / 4 * (X + y)) * smallJ X y * w - X * smallK X y w =
        1 / 8 + (a ^ 2 * (6 * p ^ 2 * y + 6 * p ^ 2 + 6 * p * y ^ 2 + 74 * p * y / 3 + 593 * p / 36 + 6 *
        y ^ 2 + 203 * y / 12 + 577 / 72) + a * c * (13 * p ^ 2 * y / 2 + 13 * p ^ 2 / 2 + 13 * p
        * y ^ 2 / 2 + 175 * p * y / 6 + 545 * p / 24 + 13 * y ^ 2 / 2 + 493 * y / 24 + 105 / 8)
        + c ^ 2 * (p ^ 2 * y / 2 + p ^ 2 / 2 + p * y ^ 2 / 2 + 9 * p * y / 2 + 23 * p / 8 + y ^
        2 / 2 + 29 * y / 8 + 7 / 4)) := by
    unfold smallK smallJ
    rw [hc, hw', hX']; ring
  refine sub_pos.1 ?_
  rw [key]; positivity

theorem small_T (hX : 1 ≤ X) (hy : 0 ≤ y) (hw : 0 ≤ w) (hw1 : w ≤ 1 / 2) (hT : X + y ≤ 2) :
    X * smallK X y w < smallJ X y := by
  obtain ⟨p, hp⟩ : ∃ p, p = X - 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * w := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact sub_nonneg.2 hX
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hX' : X = 1 + p := by rw [hp]; ring
  have hw' : w = a / 2 := by rw [ha]; ring
  have hT0 := sub_nonneg.2 hT
  have key : smallJ X y - X * smallK X y w = (p * y + p + y) * (2 - (X + y)) +
        (1 / 8 + (a ^ 2 * (3 * p * y + 5 * p / 4 + 2 * y + 17 / 8) + a * c * (7 * p * y + 5 * p / 2 + 5 *
        y + 17 / 4) + c ^ 2 * (4 * p * y + p + 3 * y + 15 / 8))) := by
    unfold smallK smallJ
    rw [hc, hw', hX']; ring
  refine sub_pos.1 ?_
  rw [key]; positivity

theorem large_one (hX : 1 ≤ X) (hy : 0 ≤ y) (hw : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    4 * (X + y) * (1) * X * (1 - w) * smallK X y w < ((1) * (1 - w) + (X + y)) ^ 2 * smallJ X y := by
  obtain ⟨p, hp⟩ : ∃ p, p = X - 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * w := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact sub_nonneg.2 hX
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hX' : X = 1 + p := by rw [hp]; ring
  have hw' : w = a / 2 := by rw [ha]; ring
  have key : ((1) * (1 - w) + (X + y)) ^ 2 * smallJ X y
      - 4 * (X + y) * (1) * X * (1 - w) * smallK X y w =
        (1 / 8 + (a ^ 3 * (2 * p ^ 3 * y + 2 * p ^ 3 + 4 * p ^ 2 * y ^ 2 + 16 * p ^ 2 * y + 19 * p ^ 2 / 2
        + 2 * p * y ^ 3 + 16 * p * y ^ 2 + 59 * p * y / 2 + 13 * p + 2 * y ^ 3 + 11 * y ^ 2 + 29
        * y / 2 + 41 / 8) + a ^ 2 * c * (4 * p ^ 3 * y + 4 * p ^ 3 + 8 * p ^ 2 * y ^ 2 + 46 * p
        ^ 2 * y + 27 * p ^ 2 + 4 * p * y ^ 3 + 46 * p * y ^ 2 + 97 * p * y + 43 * p + 4 * y ^ 3
        + 35 * y ^ 2 + 51 * y + 147 / 8) + a * c ^ 2 * (2 * p ^ 3 * y + 2 * p ^ 3 + 4 * p ^ 2 *
        y ^ 2 + 46 * p ^ 2 * y + 25 * p ^ 2 + 2 * p * y ^ 3 + 46 * p * y ^ 2 + 110 * p * y + 47
        * p + 2 * y ^ 3 + 39 * y ^ 2 + 61 * y + 173 / 8) + c ^ 3 * (16 * p ^ 2 * y + 7 * p ^ 2 +
        16 * p * y ^ 2 + 42 * p * y + 16 * p + 15 * y ^ 2 + 24 * y + 63 / 8))) := by
    unfold smallK smallJ
    rw [hc, hw', hX']; ring
  refine sub_pos.1 ?_
  rw [key]; positivity

theorem large_two (hX : 1 ≤ X) (hy : 0 ≤ y) (hw : 0 ≤ w) (hw1 : w ≤ 1 / 2) (hT : X + y ≤ 12) :
    4 * (X + y) * (7 / 6) * X * (1 - w) * smallK X y w < ((7 / 6) * (1 - w) + (X + y)) ^ 2 * smallJ X y := by
  obtain ⟨p, hp⟩ : ∃ p, p = X - 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * w := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact sub_nonneg.2 hX
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hX' : X = 1 + p := by rw [hp]; ring
  have hw' : w = a / 2 := by rw [ha]; ring
  have hT0 := sub_nonneg.2 hT
  have key : ((7 / 6) * (1 - w) + (X + y)) ^ 2 * smallJ X y
      - 4 * (X + y) * (7 / 6) * X * (1 - w) * smallK X y w =
        c ^ 3 * (2 / 3 * (y ^ 2 + p * y ^ 2 + p ^ 2 + p ^ 2 * y) + 3 / 2 * p) * (12 - (X + y))
        + (1 / 8 + (a ^ 3 * (5 * p ^ 3 * y / 3 + 5 * p ^ 3 / 3 + 10 * p ^ 2 * y ^ 2 / 3 + 46 * p ^ 2 * y / 3
        + 37 * p ^ 2 / 4 + 5 * p * y ^ 3 / 3 + 46 * p * y ^ 2 / 3 + 545 * p * y / 18 + 493 * p /
        36 + 5 * y ^ 3 / 3 + 11 * y ^ 2 + 139 * y / 9 + 271 / 48) + a ^ 2 * c * (8 * p ^ 3 * y /
        3 + 8 * p ^ 3 / 3 + 16 * p ^ 2 * y ^ 2 / 3 + 131 * p ^ 2 * y / 3 + 26 * p ^ 2 + 8 * p *
        y ^ 3 / 3 + 131 * p * y ^ 2 / 3 + 3641 * p * y / 36 + 1661 * p / 36 + 8 * y ^ 3 / 3 +
        106 * y ^ 2 / 3 + 1997 * y / 36 + 995 / 48) + a * c ^ 2 * (p ^ 3 * y / 3 + p ^ 3 / 3 + 2
        * p ^ 2 * y ^ 2 / 3 + 131 * p ^ 2 * y / 3 + 71 * p ^ 2 / 3 + p * y ^ 3 / 3 + 131 * p * y
        ^ 2 / 3 + 1052 * p * y / 9 + 925 * p / 18 + y ^ 3 / 3 + 40 * y ^ 2 + 1219 * y / 18 + 599
        / 24) + c ^ 3 * (26 * p ^ 2 * y / 3 + p ^ 2 / 2 + 26 * p * y ^ 2 / 3 + 845 * p * y / 18
        + 23 * p / 18 + 25 * y ^ 2 / 3 + 244 * y / 9 + 223 / 24))) := by
    unfold smallK smallJ
    rw [hc, hw', hX']; ring
  refine sub_pos.1 ?_
  rw [key]; positivity

theorem large_three (hX : 1 ≤ X) (hy : 0 ≤ y) (hw : 0 ≤ w) (hw1 : w ≤ 1 / 2) (hT : X + y ≤ 6) :
    4 * (X + y) * (4 / 3) * X * (1 - w) * smallK X y w < ((4 / 3) * (1 - w) + (X + y)) ^ 2 * smallJ X y := by
  obtain ⟨p, hp⟩ : ∃ p, p = X - 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * w := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact sub_nonneg.2 hX
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hX' : X = 1 + p := by rw [hp]; ring
  have hw' : w = a / 2 := by rw [ha]; ring
  have hT0 := sub_nonneg.2 hT
  have key : ((4 / 3) * (1 - w) + (X + y)) ^ 2 * smallJ X y
      - 4 * (X + y) * (4 / 3) * X * (1 - w) * smallK X y w =
        ((a * c ^ 2 + c ^ 3) * (4 / 3 * (y ^ 2 + p * y ^ 2 + p ^ 2 + p ^ 2 * y)) + c ^ 3 * (2 * p)) * (6 - (X + y))
        + (1 / 8 + (a ^ 3 * (4 * p ^ 3 * y / 3 + 4 * p ^ 3 / 3 + 8 * p ^ 2 * y ^ 2 / 3 + 44 * p ^ 2 * y / 3
        + 9 * p ^ 2 + 4 * p * y ^ 3 / 3 + 44 * p * y ^ 2 / 3 + 280 * p * y / 9 + 130 * p / 9 + 4
        * y ^ 3 / 3 + 11 * y ^ 2 + 148 * y / 9 + 149 / 24) + a ^ 2 * c * (4 * p ^ 3 * y / 3 + 4
        * p ^ 3 / 3 + 8 * p ^ 2 * y ^ 2 / 3 + 124 * p ^ 2 * y / 3 + 25 * p ^ 2 + 4 * p * y ^ 3 /
        3 + 124 * p * y ^ 2 / 3 + 950 * p * y / 9 + 446 * p / 9 + 4 * y ^ 3 / 3 + 107 * y ^ 2 /
        3 + 542 * y / 9 + 559 / 24) + a * c ^ 2 * (36 * p ^ 2 * y + 47 * p ^ 2 / 3 + 36 * p * y
        ^ 2 + 1118 * p * y / 9 + 506 * p / 9 + 103 * y ^ 2 / 3 + 674 * y / 9 + 229 / 8) + c ^ 3
        * (28 * p ^ 2 * y / 3 + p ^ 2 + 28 * p * y ^ 2 / 3 + 460 * p * y / 9 + 88 * p / 9 + 29 *
        y ^ 2 / 3 + 274 * y / 9 + 87 / 8))) := by
    unfold smallK smallJ
    rw [hc, hw', hX']; ring
  refine sub_pos.1 ?_
  rw [key]; positivity

/-- How large `P = R0 - 1` may be. -/
def Small (P T : ℝ) : Prop := P ≤ 1 ∨ (P ≤ 7 / 6 ∧ T ≤ 12) ∨ (P ≤ 4 / 3 ∧ T ≤ 6)

theorem Small.le {P T : ℝ} (h : Small P T) : P ≤ 4 / 3 := by
  rcases h with h | h | h
  · linarith
  · linarith [h.1]
  · exact h.1

/-- From one value of `P` to the smaller ones. -/
theorem small_mono {P P₀ T b C J : ℝ} (hP : 0 < P) (hP₀ : P ≤ P₀) (hP₁ : P₀ ≤ 4 / 3) (hT : 4 / 3 ≤ T)
    (hb0 : 0 ≤ b) (hb : b ≤ 1) (hJ : 0 < J) (h : 4 * T * P₀ * C < (P₀ * b + T) ^ 2 * J) :
    4 * T * P * C < (P * b + T) ^ 2 * J := by
  have hP₀0 : 0 < P₀ := hP.trans_le hP₀
  have h1 : P * (P₀ * b + T) ^ 2 ≤ P₀ * (P * b + T) ^ 2 := by
    have h2 : P₀ * (P * b + T) ^ 2 - P * (P₀ * b + T) ^ 2 = (P₀ - P) * (T ^ 2 - P * P₀ * b ^ 2) := by
      ring
    have h3 : P * P₀ * b ^ 2 ≤ T ^ 2 := by
      have h4 : P * P₀ ≤ T * T := mul_le_mul (by linarith) (by linarith) hP₀0.le (by linarith)
      have h5 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 hb
      have := mul_le_mul h4 h5 (sq_nonneg b) (by positivity)
      linarith
    have := mul_nonneg (sub_nonneg.2 hP₀) (sub_nonneg.2 h3)
    linarith
  have h2 := mul_lt_mul_of_pos_left h hP
  have h3 := mul_le_mul_of_nonneg_right h1 hJ.le
  exact lt_of_mul_lt_mul_left (by linarith : P₀ * (4 * T * P * C) < P₀ * ((P * b + T) ^ 2 * J))
    hP₀0.le

theorem small_far {P : ℝ} (hX : 1 ≤ X) (hy : 0 ≤ y) (hP : 0 < P) (hPT : Small P (X + y)) (hw : 0 ≤ w)
    (hw1 : w ≤ 1 / 2) :
    4 * (X + y) * P * (X * (1 - w) * smallK X y w) < (P * (1 - w) + (X + y)) ^ 2 * smallJ X y := by
  have hJ := smallJ_pos hX hy
  rcases le_total (X + y) 2 with h | h
  · have h1 := small_T hX hy hw hw1 h
    have h2 : 0 < 4 * (X + y) * P * (1 - w) := by
      have : 0 < 1 - w := by linarith
      positivity
    have h3 := mul_lt_mul_of_pos_left h1 h2
    have h4 := mul_nonneg (sq_nonneg (P * (1 - w) - (X + y))) hJ.le
    linarith
  · rcases hPT with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine small_mono hP h1 (by norm_num) (by linarith) (by linarith) (by linarith) hJ ?_
      have := large_one hX hy hw hw1
      linarith
    · refine small_mono hP h1 (by norm_num) (by linarith) (by linarith) (by linarith) hJ ?_
      have := large_two hX hy hw hw1 h2
      linarith
    · refine small_mono hP h1 (by norm_num) (by linarith) (by linarith) (by linarith) hJ ?_
      have := large_three hX hy hw hw1 h2
      linarith

theorem small_core {P τ t : ℝ} (hX : 1 ≤ X) (hy : 0 ≤ y) (hP : 0 < P) (hPT : Small P (X + y))
    (hτ : τ * P = X + y) (hw : 0 < w) (ht : t ≤ 1) (htP : -P ≤ t)
    (hq : 0 < (1 - w) * (t - (1 - w))) :
    4 * τ * X * smallK X y w * ((1 - w) * (t - (1 - w)))
      < ((1 - w) + τ * t) ^ 2 * smallJ X y * w := by
  have hJ := smallJ_pos hX hy
  have hτ0 : 0 < τ := pos_of_mul_pos_left (hτ ▸ (by positivity : 0 < X + y)) hP.le
  rcases le_total (1 / 2) w with h | h
  · have h1 : w ≤ 1 + P := by
      by_contra! h2
      have := mul_pos (by linarith : 0 < -(1 - w)) (by linarith : 0 < t - (1 - w))
      linarith
    have h2 := small_near hX hy h (h1.trans (by linarith [hPT.le]))
    have h3 : 3 / 4 * (X + y) ≤ τ := by
      have := mul_le_mul_of_nonneg_left hPT.le hτ0.le
      linarith
    have h4 : (1 + 3 / 4 * (X + y)) * smallJ X y * w ≤ (1 + τ) * smallJ X y * w := by gcongr
    have h5 := mul_lt_mul_of_pos_left (h2.trans_le h4)
      (by positivity : 0 < 4 * τ * ((1 - w) * (t - (1 - w))))
    have h6 : 0 ≤ (τ * t - (1 + 2 * τ) * (1 - w)) ^ 2 * (smallJ X y * w) := by positivity
    linarith
  · have h1 := small_far hX hy hP hPT hw.le h
    have ht0 : 0 < t - (1 - w) := pos_of_mul_pos_right hq (by linarith)
    rw [← hτ] at h1
    have h2 : 4 * τ * X * smallK X y w * (1 - w) < ((1 - w) + τ) ^ 2 * smallJ X y := by
      refine lt_of_mul_lt_mul_left (a := P ^ 2) ?_ (by positivity)
      linarith
    have h3 := mul_lt_mul_of_pos_right h2 ht0
    have h4 : ((1 - w) + τ) ^ 2 * (t - (1 - w)) ≤ ((1 - w) + τ * t) ^ 2 * w := by
      have h5 : ((1 - w) + τ * t) ^ 2 * w - ((1 - w) + τ) ^ 2 * (t - (1 - w))
          = (1 - t) * (2 * (1 - w) ^ 2 * τ + (1 - w) ^ 2
            + τ ^ 2 * ((1 - 2 * w) + (1 - t) * w)) := by ring
      have h6 := sub_nonneg.2 ht
      have h7 : 0 ≤ 1 - 2 * w := by linarith
      have h8 : 0 ≤ (1 - t) * (2 * (1 - w) ^ 2 * τ + (1 - w) ^ 2
            + τ ^ 2 * ((1 - 2 * w) + (1 - t) * w)) := by positivity
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hJ.le
    linarith

/-- The inequality for the second stage with `p = 0`. -/
theorem small_second {P τ s e v : ℝ} (hX : 1 ≤ X) (hy : 0 ≤ y) (hP : 0 < P) (hPT : Small P (X + y))
    (hτ : τ * P = X + y) (hs : 0 ≤ s) (hsP : s - 1 ≤ P) (he : 0 < e) (hv : 0 < v) :
    (s - 1) + (2 - s * v / e - e / v) - ((τ * (s - 1) + (e - 1)) ^ 2
        + (2 * y - 1) * ((τ * (s - 1) + (e - 1)) * (v - 1))
        + (X + y + (X + y - 2) * y) * (v - 1) ^ 2) / (τ * X) ≤ 0 ∧
      (s ≠ 1 → (s - 1) + (2 - s * v / e - e / v) - ((τ * (s - 1) + (e - 1)) ^ 2
        + (2 * y - 1) * ((τ * (s - 1) + (e - 1)) * (v - 1))
        + (X + y + (X + y - 2) * y) * (v - 1) ^ 2) / (τ * X) < 0) := by
  have hJ := smallJ_pos hX hy
  have hτ0 : 0 < τ := pos_of_mul_pos_left (hτ ▸ (by positivity : 0 < X + y)) hP.le
  obtain ⟨w, hw⟩ : ∃ w, w = e / v := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hK := smallK_pos hX hy w
  have hev : e = w * v := by rw [hw]; field_simp
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - s := ⟨_, rfl⟩
  have hs' : s = 1 - t := by rw [ht]; ring
  obtain ⟨f, hf⟩ : ∃ f, f = (τ * (s - 1) + (e - 1)) ^ 2
        + (2 * y - 1) * ((τ * (s - 1) + (e - 1)) * (v - 1))
        + (X + y + (X + y - 2) * y) * (v - 1) ^ 2 := ⟨_, rfl⟩
  rw [← hf]
  have h1 : (s - 1) + (2 - s * v / e - e / v) = (1 - w) * (t - (1 - w)) / w := by
    rw [hev, hs']; field_simp; ring
  have h2 : 4 * smallK X y w * f = (2 * smallK X y w * (v - 1)
      - ((1 - w) + τ * t) * (2 * w + 2 * y - 1)) ^ 2 + smallJ X y * ((1 - w) + τ * t) ^ 2 := by
    rw [hf, hev, hs']; unfold smallK smallJ; ring
  have h3 : smallJ X y * ((1 - w) + τ * t) ^ 2 ≤ 4 * smallK X y w * f := by
    rw [h2]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hf0 : 0 ≤ f := by
    have : 0 ≤ smallJ X y * ((1 - w) + τ * t) ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right (this.trans h3) (by positivity)
  rw [h1]
  rcases le_or_gt ((1 - w) * (t - (1 - w))) 0 with hq | hq
  · have h4 := div_nonpos_of_nonpos_of_nonneg hq hw0.le
    have h5 : 0 ≤ f / (τ * X) := by positivity
    refine ⟨by linarith, fun hs1 => ?_⟩
    have ht0 : t ≠ 0 := fun h => hs1 (by rw [hs', h, sub_zero])
    by_cases h6 : (1 - w) + τ * t = 0
    · have h7 : (1 - w) * (t - (1 - w)) < 0 := by
        have h8 : (1 - w) * (t - (1 - w)) = -(τ * (1 + τ) * t ^ 2) := by
          rw [show 1 - w = -(τ * t) by linarith]; ring
        have : 0 < τ * (1 + τ) * t ^ 2 := by positivity
        linarith
      have := div_neg_of_neg_of_pos h7 hw0
      linarith
    · have h7 : 0 < f := by
        have : 0 < smallJ X y * ((1 - w) + τ * t) ^ 2 := by positivity
        exact pos_of_mul_pos_right (this.trans_le h3) (by positivity)
      have : 0 < f / (τ * X) := by positivity
      linarith
  · have h4 := small_core hX hy hP hPT hτ hw0 (by linarith) (by linarith) hq
    have h5 := mul_le_mul_of_nonneg_right h3 hw0.le
    have h6 : (1 - w) * (t - (1 - w)) * (τ * X) < f * w :=
      lt_of_mul_lt_mul_left (by linarith : 4 * smallK X y w * ((1 - w) * (t - (1 - w)) * (τ * X))
        < 4 * smallK X y w * (f * w)) (by positivity)
    have h7 := (div_lt_div_iff₀ hw0 (by positivity : 0 < τ * X)).2 h6
    exact ⟨by linarith, fun _ => by linarith⟩

end SIRS.VaccinatedStages
