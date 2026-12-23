module

public import SIRS.VaccinatedStages.QuickSlowStorage

@[expose] public section

/-!
# Two infectious stages with vaccination: how far the supply has to be tilted

For `κ < 1` and `ν < 1` the condition `Rates.TiltBound d` of `storesV_tilt` holds for `d = 1 / 2`, and
for `d = 1 / 3 + 2 / (3 T)` with `T = (α + κ) (1 + δ) / (ν + δ)` (`tiltBound_half`, `tiltBound_of_le`).
If it fails for `d = 0`, then `T - 1` is at least `(α + κ - ν) / γ` (`le_of_not_tiltBound`).

All rates in convenient units are functions of `e = α + κ - 1`, `B = 1 - κ`, `ν`, `δ`. The proofs
expand polynomials in `B`, `k = 1 - B`, `n = ν`, `t = 1 - ν`, `e`, `d = δ`. Except for one or two
coefficients, treated by hand, they have no negative ones.
-/

namespace SIRS.VaccinatedStages

section

variable {e d : ℝ}

theorem face_one (he : 0 ≤ e) (hd : 0 ≤ d) :
    0 ≤ d ^ 4 * (e ^ 3 + 3 * e ^ 2) - d ^ 3 * (2 * e ^ 4 + 3 * e ^ 3 + e ^ 2)
      + d ^ 2 * (e ^ 5 + e ^ 4 - 2 * e ^ 3 + 5 * e + 3)
      + d * (e ^ 5 + e ^ 4 - 2 * e ^ 3 - 2 * e ^ 2 + e + 1) := by
  rcases le_total d (e + 1) with h | h
  · have h1 : 0 ≤ 8 * e ^ 3 - 13 * e ^ 2 - 20 * e + 48 := by
      nlinarith [mul_nonneg he (sq_nonneg (e - 8 / 5)), sq_nonneg (e - 8 / 5)]
    have h3 := sub_nonneg.2 h
    have h4 : d ^ 4 * (e ^ 3 + 3 * e ^ 2) - d ^ 3 * (2 * e ^ 4 + 3 * e ^ 3 + e ^ 2)
        + d ^ 2 * (e ^ 5 + e ^ 4 - 2 * e ^ 3 + 5 * e + 3)
        + d * (e ^ 5 + e ^ 4 - 2 * e ^ 3 - 2 * e ^ 2 + e + 1)
        = d * ((e - 1) ^ 2 * (e + 1) ^ 2 * (e + 1 - d))
          + d ^ 2 * (((2 * (e + 3) * d - (e + 1) * (2 * e + 1)) ^ 2 * e ^ 2
            + (e + 1) ^ 2 * (8 * e ^ 3 - 13 * e ^ 2 - 20 * e + 48)) / (4 * (e + 3))) := by
      field_simp; ring
    rw [h4]; positivity
  · obtain ⟨s, hs⟩ : ∃ s, s = d - (e + 1) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; exact sub_nonneg.2 h
    have h4 : d ^ 4 * (e ^ 3 + 3 * e ^ 2) - d ^ 3 * (2 * e ^ 4 + 3 * e ^ 3 + e ^ 2)
        + d ^ 2 * (e ^ 5 + e ^ 4 - 2 * e ^ 3 + 5 * e + 3)
        + d * (e ^ 5 + e ^ 4 - 2 * e ^ 3 - 2 * e ^ 2 + e + 1)
        = d * (2 * e ^ 5 + e ^ 4 * s ^ 2 + 6 * e ^ 4 * s + 3 * e ^ 4
          + e ^ 3 * s ^ 3 + 9 * e ^ 3 * s ^ 2 + 11 * e ^ 3 * s + e ^ 3
          + 3 * e ^ 2 * s ^ 3 + 8 * e ^ 2 * s ^ 2 + 7 * e ^ 2 * s + 5 * e ^ 2 + 5 * e * s + 9 * e + 3 * s + 4) := by
      rw [show d = s + (e + 1) by rw [hs]; ring]; ring
    rw [h4]; positivity

theorem face_two (he : 0 ≤ e) (hd : 0 ≤ d) :
    0 ≤ d ^ 4 * (4 * e ^ 3 + 6 * e ^ 2) - d ^ 3 * (2 * e ^ 4) + d ^ 3 * (6 * e ^ 3 + 10 * e ^ 2)
      + d ^ 2 * (2 * e ^ 5 + 6 * e ^ 4 + 14 * e ^ 3 + 16 * e ^ 2 + 6 * e)
      + d * (2 * e ^ 5 + 4 * e ^ 4 + 4 * e ^ 3 + 4 * e ^ 2 + 2 * e) := by
  have h : d ^ 4 * (4 * e ^ 3 + 6 * e ^ 2) - d ^ 3 * (2 * e ^ 4) + d ^ 3 * (6 * e ^ 3 + 10 * e ^ 2)
      + d ^ 2 * (2 * e ^ 5 + 6 * e ^ 4 + 14 * e ^ 3 + 16 * e ^ 2 + 6 * e)
      + d * (2 * e ^ 5 + 4 * e ^ 4 + 4 * e ^ 3 + 4 * e ^ 2 + 2 * e)
      = d ^ 2 * e ^ 3 * ((e - d) ^ 2 + e ^ 2 + 3 * d ^ 2) + d ^ 4 * (6 * e ^ 2)
        + d ^ 3 * (6 * e ^ 3 + 10 * e ^ 2) + d ^ 2 * (6 * e ^ 4 + 14 * e ^ 3 + 16 * e ^ 2 + 6 * e)
        + d * (2 * e ^ 5 + 4 * e ^ 4 + 4 * e ^ 3 + 4 * e ^ 2 + 2 * e) := by ring
  rw [h]; positivity

theorem face_three (he : 0 ≤ e) (hd : 0 ≤ d) :
    0 ≤ d ^ 3 * e ^ 2 - d ^ 2 * (e ^ 3 + 2 * e ^ 2 + e) + d * (e ^ 4 + e ^ 3 + e + 1) := by
  have h : d ^ 3 * e ^ 2 - d ^ 2 * (e ^ 3 + 2 * e ^ 2 + e) + d * (e ^ 4 + e ^ 3 + e + 1)
      = d * (((2 * e * d - (e + 1) ^ 2) ^ 2 + 3 * (e - 1) ^ 2 * (e + 1) ^ 2) / 4) := by ring
  rw [h]; positivity

theorem face_four (he : 0 ≤ e) (hd : 0 ≤ d) :
    0 ≤ 3 * d ^ 3 * e ^ 2 - d ^ 2 * e ^ 3 + 2 * d ^ 2 * e ^ 2 + 2 * d * e ^ 4 + 3 * d * e ^ 3
      + 3 * d * e ^ 2 + 2 * d * e := by
  have h : 3 * d ^ 3 * e ^ 2 - d ^ 2 * e ^ 3 + 2 * d ^ 2 * e ^ 2 + 2 * d * e ^ 4 + 3 * d * e ^ 3
      + 3 * d * e ^ 2 + 2 * d * e
      = d * e ^ 2 * ((e - d / 2) ^ 2 + e ^ 2 + 11 / 4 * d ^ 2) + 2 * d ^ 2 * e ^ 2 + 3 * d * e ^ 3
        + 3 * d * e ^ 2 + 2 * d * e := by ring
  rw [h]; positivity

end

section

variable {e B n d : ℝ}

/-- `e` times the square root of the left side in `Rates.TiltBound`. -/
def tiltE (e B n d : ℝ) : ℝ := (1 + e) * (e + B) * (1 - n) + e * (n + d) * B

/-- `e²` times the last factor on the right side in `Rates.TiltBound`. -/
def tiltS (e B n d : ℝ) : ℝ :=
  (1 + e) * (e + B) * (1 - n) * ((1 + e) * e + B)
    + e * (n + d) * B * ((1 + e) * e + B + e * (1 + d))

theorem tilt_poly_one (he : 0 ≤ e) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hn : 0 ≤ n) (hn1 : n ≤ 1) (hd : 0 ≤ d) :
    3 * ((1 + e) * (1 + d)) * (d * tiltE e B n d ^ 2 - (n + d) * tiltS e B n d)
      ≤ ((1 + e) * (1 + d) + 2 * (n + d)) * ((n + d) * tiltS e B n d) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - B := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - n := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; exact sub_nonneg.2 hB1
  have ht0 : 0 ≤ t := by rw [ht]; exact sub_nonneg.2 hn1
  have h1 := face_one he hd
  have h2 := face_two he hd
  obtain ⟨f₁, hf₁⟩ : ∃ f, f = d ^ 4 * (e ^ 3 + 3 * e ^ 2) - d ^ 3 * (2 * e ^ 4 + 3 * e ^ 3 + e ^ 2)
      + d ^ 2 * (e ^ 5 + e ^ 4 - 2 * e ^ 3 + 5 * e + 3)
      + d * (e ^ 5 + e ^ 4 - 2 * e ^ 3 - 2 * e ^ 2 + e + 1) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f, f = d ^ 4 * (4 * e ^ 3 + 6 * e ^ 2) - d ^ 3 * (2 * e ^ 4)
      + d ^ 3 * (6 * e ^ 3 + 10 * e ^ 2)
      + d ^ 2 * (2 * e ^ 5 + 6 * e ^ 4 + 14 * e ^ 3 + 16 * e ^ 2 + 6 * e)
      + d * (2 * e ^ 5 + 4 * e ^ 4 + 4 * e ^ 3 + 4 * e ^ 2 + 2 * e) := ⟨_, rfl⟩
  rw [← hf₁] at h1
  rw [← hf₂] at h2
  have key : ((1 + e) * (1 + d) + 2 * (n + d)) * ((n + d) * tiltS e B n d)
      - 3 * ((1 + e) * (1 + d)) * (d * tiltE e B n d ^ 2 - (n + d) * tiltS e B n d) =
        k ^ 2 * t ^ 3 * (d ^ 2 * e ^ 5 + d * e ^ 5 + 5 * d ^ 2 * e ^ 4 + 3 * d * e ^ 4 + 7 * d ^
        2 * e ^ 3 + 3 * d * e ^ 3 + 3 * d ^ 2 * e ^ 2 + d * e ^ 2) + k ^ 2 * n * t ^ 2 * (5 * d
        ^ 2 * e ^ 5 + 9 * d * e ^ 5 + 4 * e ^ 5 + 19 * d ^ 2 * e ^ 4 + 31 * d * e ^ 4 + 12 * e ^
        4 + 23 * d ^ 2 * e ^ 3 + 35 * d * e ^ 3 + 12 * e ^ 3 + 9 * d ^ 2 * e ^ 2 + 13 * d * e ^
        2 + 4 * e ^ 2) + k ^ 2 * n ^ 2 * t * (4 * d ^ 2 * e ^ 5 + 8 * d * e ^ 5 + 4 * e ^ 5 + 14
        * d ^ 2 * e ^ 4 + 28 * d * e ^ 4 + 14 * e ^ 4 + 16 * d ^ 2 * e ^ 3 + 32 * d * e ^ 3 + 16
        * e ^ 3 + 6 * d ^ 2 * e ^ 2 + 12 * d * e ^ 2 + 6 * e ^ 2) + B * k * t ^ 3 * (f₂) + B * k
        * n * t ^ 2 * (10 * d ^ 2 * e ^ 5 + 18 * d * e ^ 5 + 8 * e ^ 5 + 42 * d ^ 2 * e ^ 4 + 70
        * d * e ^ 4 + 28 * e ^ 4 + 12 * d ^ 4 * e ^ 3 + 38 * d ^ 3 * e ^ 3 + 102 * d ^ 2 * e ^ 3
        + 116 * d * e ^ 3 + 40 * e ^ 3 + 18 * d ^ 4 * e ^ 2 + 50 * d ^ 3 * e ^ 2 + 94 * d ^ 2 *
        e ^ 2 + 90 * d * e ^ 2 + 28 * e ^ 2 + 18 * d ^ 2 * e + 26 * d * e + 8 * e) + B * k * n ^
        2 * t * (8 * d ^ 2 * e ^ 5 + 16 * d * e ^ 5 + 8 * e ^ 5 + 6 * d ^ 3 * e ^ 4 + 48 * d ^ 2
        * e ^ 4 + 78 * d * e ^ 4 + 36 * e ^ 4 + 12 * d ^ 4 * e ^ 3 + 58 * d ^ 3 * e ^ 3 + 142 *
        d ^ 2 * e ^ 3 + 158 * d * e ^ 3 + 62 * e ^ 3 + 18 * d ^ 4 * e ^ 2 + 70 * d ^ 3 * e ^ 2 +
        132 * d ^ 2 * e ^ 2 + 126 * d * e ^ 2 + 46 * e ^ 2 + 12 * d ^ 2 * e + 24 * d * e + 12 *
        e) + B * k * n ^ 3 * (4 * d ^ 3 * e ^ 4 + 12 * d ^ 2 * e ^ 4 + 12 * d * e ^ 4 + 4 * e ^
        4 + 4 * d ^ 4 * e ^ 3 + 26 * d ^ 3 * e ^ 3 + 54 * d ^ 2 * e ^ 3 + 46 * d * e ^ 3 + 14 *
        e ^ 3 + 6 * d ^ 4 * e ^ 2 + 30 * d ^ 3 * e ^ 2 + 54 * d ^ 2 * e ^ 2 + 42 * d * e ^ 2 +
        12 * e ^ 2) + B ^ 2 * t ^ 3 * (f₁) + B ^ 2 * n * t ^ 2 * (5 * d ^ 2 * e ^ 5 + 9 * d * e
        ^ 5 + 4 * e ^ 5 + 23 * d ^ 2 * e ^ 4 + 39 * d * e ^ 4 + 16 * e ^ 4 + 3 * d ^ 4 * e ^ 3 +
        11 * d ^ 3 * e ^ 3 + 52 * d ^ 2 * e ^ 3 + 72 * d * e ^ 3 + 28 * e ^ 3 + 9 * d ^ 4 * e ^
        2 + 23 * d ^ 3 * e ^ 2 + 62 * d ^ 2 * e ^ 2 + 76 * d * e ^ 2 + 28 * e ^ 2 + 6 * d ^ 3 *
        e + 37 * d ^ 2 * e + 47 * d * e + 16 * e + 9 * d ^ 2 + 13 * d + 4) + B ^ 2 * n ^ 2 * t *
        (4 * d ^ 2 * e ^ 5 + 8 * d * e ^ 5 + 4 * e ^ 5 + 6 * d ^ 3 * e ^ 4 + 34 * d ^ 2 * e ^ 4
        + 50 * d * e ^ 4 + 22 * e ^ 4 + 3 * d ^ 4 * e ^ 3 + 31 * d ^ 3 * e ^ 3 + 99 * d ^ 2 * e
        ^ 3 + 117 * d * e ^ 3 + 46 * e ^ 3 + 9 * d ^ 4 * e ^ 2 + 49 * d ^ 3 * e ^ 2 + 119 * d ^
        2 * e ^ 2 + 127 * d * e ^ 2 + 48 * e ^ 2 + 12 * d ^ 3 * e + 50 * d ^ 2 * e + 64 * d * e
        + 26 * e + 6 * d ^ 2 + 12 * d + 6) + B ^ 2 * n ^ 3 * (4 * d ^ 3 * e ^ 4 + 12 * d ^ 2 * e
        ^ 4 + 12 * d * e ^ 4 + 4 * e ^ 4 + d ^ 4 * e ^ 3 + 17 * d ^ 3 * e ^ 3 + 45 * d ^ 2 * e ^
        3 + 43 * d * e ^ 3 + 14 * e ^ 3 + 3 * d ^ 4 * e ^ 2 + 25 * d ^ 3 * e ^ 2 + 57 * d ^ 2 *
        e ^ 2 + 51 * d * e ^ 2 + 16 * e ^ 2 + 6 * d ^ 3 * e + 18 * d ^ 2 * e + 18 * d * e + 6 *
        e) := by
    rw [hf₁, hf₂, hk, ht]; unfold tiltE tiltS; ring
  refine sub_nonneg.1 ?_
  rw [key]; positivity

theorem tilt_poly_two (he : 0 ≤ e) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hn : 0 ≤ n) (hn1 : n ≤ 1) (hd : 0 ≤ d) :
    2 * (d * tiltE e B n d ^ 2) ≤ 3 * ((n + d) * tiltS e B n d) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - B := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - n := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; exact sub_nonneg.2 hB1
  have ht0 : 0 ≤ t := by rw [ht]; exact sub_nonneg.2 hn1
  have h1 := face_three he hd
  have h2 := face_four he hd
  obtain ⟨f₁, hf₁⟩ : ∃ f, f = d ^ 3 * e ^ 2 - d ^ 2 * (e ^ 3 + 2 * e ^ 2 + e)
      + d * (e ^ 4 + e ^ 3 + e + 1) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f, f = 3 * d ^ 3 * e ^ 2 - d ^ 2 * e ^ 3 + 2 * d ^ 2 * e ^ 2 + 2 * d * e ^ 4
      + 3 * d * e ^ 3 + 3 * d * e ^ 2 + 2 * d * e := ⟨_, rfl⟩
  rw [← hf₁] at h1
  rw [← hf₂] at h2
  have key : 3 * ((n + d) * tiltS e B n d) - 2 * (d * tiltE e B n d ^ 2) =
        k ^ 2 * t ^ 2 * (d * e ^ 4 + 2 * d * e ^ 3 + d * e ^ 2) + k ^ 2 * n * t * (3 * d * e ^ 4
        + 3 * e ^ 4 + 6 * d * e ^ 3 + 6 * e ^ 3 + 3 * d * e ^ 2 + 3 * e ^ 2) + B * k * t ^ 2 *
        (f₂) + B * k * n * t * (6 * d * e ^ 4 + 6 * e ^ 4 + 2 * d ^ 2 * e ^ 3 + 17 * d * e ^ 3 +
        15 * e ^ 3 + 6 * d ^ 3 * e ^ 2 + 14 * d ^ 2 * e ^ 2 + 23 * d * e ^ 2 + 15 * e ^ 2 + 6 *
        d * e + 6 * e) + B * k * n ^ 2 * (3 * d ^ 2 * e ^ 3 + 6 * d * e ^ 3 + 3 * e ^ 3 + 3 * d
        ^ 3 * e ^ 2 + 12 * d ^ 2 * e ^ 2 + 15 * d * e ^ 2 + 6 * e ^ 2) + B ^ 2 * t ^ 2 * (f₁) +
        B ^ 2 * n * t * (3 * d * e ^ 4 + 3 * e ^ 4 + 2 * d ^ 2 * e ^ 3 + 11 * d * e ^ 3 + 9 * e
        ^ 3 + 2 * d ^ 3 * e ^ 2 + 6 * d ^ 2 * e ^ 2 + 16 * d * e ^ 2 + 12 * e ^ 2 + 2 * d ^ 2 *
        e + 11 * d * e + 9 * e + 3 * d + 3) + B ^ 2 * n ^ 2 * (3 * d ^ 2 * e ^ 3 + 6 * d * e ^ 3
        + 3 * e ^ 3 + d ^ 3 * e ^ 2 + 8 * d ^ 2 * e ^ 2 + 13 * d * e ^ 2 + 6 * e ^ 2 + 3 * d ^ 2
        * e + 6 * d * e + 3 * e) := by
    rw [hf₁, hf₂, hk, ht]; unfold tiltE tiltS; ring
  refine sub_nonneg.1 ?_
  rw [key]; positivity

theorem tilt_poly_three (he : 0 ≤ e) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hn : 0 ≤ n) (hn1 : n ≤ 1)
    (hd : 0 ≤ d) :
    d * tiltE e B n d ^ 2 - (n + d) * tiltS e B n d ≤ e * d * B * (1 + d)
      * (e * (1 - n) ^ 2 + e * B + (1 - n) * (e ^ 2 + B) - e * d * (1 - n - B)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - B := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - n := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; exact sub_nonneg.2 hB1
  have ht0 : 0 ≤ t := by rw [ht]; exact sub_nonneg.2 hn1
  have key : e * d * B * (1 + d)
        * (e * (1 - n) ^ 2 + e * B + (1 - n) * (e ^ 2 + B) - e * d * (1 - n - B))
      - (d * tiltE e B n d ^ 2 - (n + d) * tiltS e B n d) =
        k ^ 2 * n * t * (d * e ^ 4 + e ^ 4 + 2 * d * e ^ 3 + 2 * e ^ 3 + d * e ^ 2 + e ^ 2) + B
        * k * n * t * (2 * d * e ^ 4 + 2 * e ^ 4 + d ^ 2 * e ^ 3 + 6 * d * e ^ 3 + 5 * e ^ 3 + d
        ^ 3 * e ^ 2 + 3 * d ^ 2 * e ^ 2 + 7 * d * e ^ 2 + 5 * e ^ 2 + 2 * d * e + 2 * e) + B * k
        * n ^ 2 * (d ^ 2 * e ^ 3 + 2 * d * e ^ 3 + e ^ 3 + d ^ 3 * e ^ 2 + 4 * d ^ 2 * e ^ 2 + 5
        * d * e ^ 2 + 2 * e ^ 2) + B ^ 2 * n * t * (d * e ^ 4 + e ^ 4 + d ^ 2 * e ^ 3 + 4 * d *
        e ^ 3 + 3 * e ^ 3 + d ^ 3 * e ^ 2 + 3 * d ^ 2 * e ^ 2 + 6 * d * e ^ 2 + 4 * e ^ 2 + d ^
        2 * e + 4 * d * e + 3 * e + d + 1) + B ^ 2 * n ^ 2 * (d ^ 2 * e ^ 3 + 2 * d * e ^ 3 + e
        ^ 3 + d ^ 3 * e ^ 2 + 4 * d ^ 2 * e ^ 2 + 5 * d * e ^ 2 + 2 * e ^ 2 + d ^ 2 * e + 2 * d
        * e + e) := by
    rw [hk, ht]; unfold tiltE tiltS; ring
  refine sub_nonneg.1 ?_
  rw [key]; positivity

end

namespace Rates

variable {R : Rates}

/-- `Rates.TiltBound` in terms of `e` and `B`. -/
theorem tiltBound_iff (h : R.Normal) {d : ℝ} : R.TiltBound d ↔
    R.δ * tiltE (R.α + R.κ - 1) (1 - R.κ) R.ν R.δ ^ 2
      ≤ (1 + d) * ((R.ν + R.δ) * tiltS (R.α + R.κ - 1) (1 - R.κ) R.ν R.δ) := by
  have he := sub_pos.2 h.one_lt.1
  obtain ⟨e, hee⟩ : ∃ e, e = R.α + R.κ - 1 := ⟨_, rfl⟩
  rw [← hee] at he ⊢
  have h1 : (R.α + R.γ) * e = (1 + e) * (e + (1 - R.κ)) := by
    rw [hee]; linear_combination h.eq_γ
  have h2 : tiltE e (1 - R.κ) R.ν R.δ
      = e * ((R.α + R.γ) * (1 - R.ν) + (R.ν + R.δ) * (1 - R.κ)) := by
    unfold tiltE; linear_combination -(1 - R.ν) * h1
  have h3 : tiltS e (1 - R.κ) R.ν R.δ
      = e ^ 2 * ((R.α + R.γ) * (1 - R.ν) * (R.α + R.γ - (1 - R.κ))
      + (R.ν + R.δ) * (1 - R.κ) * (R.α + R.γ + R.κ + R.δ)) := by
    have h4 : (1 + e) * e + (1 - R.κ) = e * (R.α + R.γ - (1 - R.κ)) := by
      linear_combination -h1
    unfold tiltS
    rw [h4, ← h1]; ring
  unfold TiltBound
  rw [h2, h3, ← mul_le_mul_iff_right₀ (by positivity : 0 < e ^ 2)]
  constructor <;> intro h5 <;> linarith

theorem tiltBound_half (h : R.Normal) (hν : R.ν < 1) : R.TiltBound (1 / 2) := by
  rw [tiltBound_iff h]
  have := tilt_poly_two (sub_pos.2 h.one_lt.1).le (sub_pos.2 h.κ_lt).le
    (sub_le_self 1 h.valid.κ_nonneg) h.valid.ν_nonneg hν.le h.δ_pos.le
  linarith

theorem tiltBound_of_le (h : R.Normal) (hν : R.ν < 1) {T₀ d : ℝ} (hT₀ : 0 < T₀)
    (hT : T₀ * (R.ν + R.δ) ≤ (R.α + R.κ) * (1 + R.δ)) (hd : 1 / 3 + 2 / (3 * T₀) ≤ d) :
    R.TiltBound d := by
  rw [tiltBound_iff h]
  have h1 := tilt_poly_one (sub_pos.2 h.one_lt.1).le (sub_pos.2 h.κ_lt).le
    (sub_le_self 1 h.valid.κ_nonneg) h.valid.ν_nonneg hν.le h.δ_pos.le
  rw [add_sub_cancel] at h1
  obtain ⟨N, hN⟩ : ∃ N, N = R.δ * tiltE (R.α + R.κ - 1) (1 - R.κ) R.ν R.δ ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (R.ν + R.δ) * tiltS (R.α + R.κ - 1) (1 - R.κ) R.ν R.δ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by have := h.δ_pos; rw [hN]; positivity
  have hS0 : 0 ≤ S := by
    have := tilt_poly_two (sub_pos.2 h.one_lt.1).le (sub_pos.2 h.κ_lt).le
      (sub_le_self 1 h.valid.κ_nonneg) h.valid.ν_nonneg hν.le h.δ_pos.le
    rw [← hN, ← hS] at this
    linarith
  rw [← hN, ← hS] at h1 ⊢
  have hA := h.valid.A_pos
  obtain ⟨W, hW⟩ : ∃ W, W = (R.α + R.κ) * (1 + R.δ) := ⟨_, rfl⟩
  rw [← hW] at h1 hT
  have hW0 : 0 < W := (mul_pos hT₀ hA).trans_le hT
  have h2 : R.ν + R.δ ≤ W / T₀ := by rw [le_div_iff₀ hT₀]; linarith
  have h3 : 3 * W * (N - S) ≤ W * ((1 + 2 / T₀) * S) := by
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_right h2 hS0
    have e1 : W * ((1 + 2 / T₀) * S) = W * S + 2 * (W / T₀ * S) := by ring
    linarith
  have h4 : 3 * (N - S) ≤ (1 + 2 / T₀) * S := le_of_mul_le_mul_left (by linarith) hW0
  have h5 := mul_le_mul_of_nonneg_right hd hS0
  have e2 : (1 / 3 + 2 / (3 * T₀)) * S = (1 + 2 / T₀) * S / 3 := by field_simp
  linarith

theorem le_of_not_tiltBound (h : R.Normal) (hν : R.ν < 1) (hn : ¬R.TiltBound 0) :
    (R.α + R.κ - R.ν) / R.γ ≤ (R.α + R.κ) * (1 + R.δ) / (R.ν + R.δ) - 1 := by
  rw [tiltBound_iff h, not_le] at hn
  have he := sub_pos.2 h.one_lt.1
  have hB := sub_pos.2 h.κ_lt
  have hδ := h.δ_pos
  have hA := h.valid.A_pos
  have hγ := h.valid.γ_pos
  have h1 := tilt_poly_three he.le hB.le
    (sub_le_self 1 h.valid.κ_nonneg) h.valid.ν_nonneg hν.le hδ.le
  obtain ⟨r, hr⟩ : ∃ r, r = R.α + R.κ := ⟨_, rfl⟩
  have h2 : R.γ * (r - 1) = r - 1 + (1 - R.κ) := by rw [hr]; linear_combination h.eq_γ
  rw [← hr] at hn h1 he ⊢
  have h3 : 0 < (r - 1) * (1 - R.ν) ^ 2 + (r - 1) * (1 - R.κ) + (1 - R.ν) * ((r - 1) ^ 2 + (1 - R.κ))
      - (r - 1) * R.δ * (1 - R.ν - (1 - R.κ)) := by
    refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ h1) (by positivity)
    linarith
  rw [div_le_iff₀ hγ, ← sub_nonneg]
  have h4 : ((r * (1 + R.δ) / (R.ν + R.δ) - 1) * R.γ - (r - R.ν)) * ((R.ν + R.δ) * (r - 1))
      = (r - 1) * (1 - R.ν) ^ 2 + (r - 1) * (1 - R.κ) + (1 - R.ν) * ((r - 1) ^ 2 + (1 - R.κ))
      - (r - 1) * R.δ * (1 - R.ν - (1 - R.κ)) := by
    have h5 : ((r * (1 + R.δ) / (R.ν + R.δ) - 1) * R.γ - (r - R.ν)) * ((R.ν + R.δ) * (r - 1))
        = (r * (1 + R.δ) - (R.ν + R.δ)) * (R.γ * (r - 1)) - (r - R.ν) * ((R.ν + R.δ) * (r - 1)) := by
      field_simp
    rw [h5, h2]; ring
  exact (pos_of_mul_pos_left (h4 ▸ h3) (by positivity)).le

end Rates

end SIRS.VaccinatedStages
