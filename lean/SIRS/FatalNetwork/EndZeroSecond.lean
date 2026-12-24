module

public import SIRS.FatalNetwork.EndZeroBranch

@[expose] public section

/-!
# The inequality for one city without natural deaths, the second branch

Section 7e of `verallgemeinerung/todesfaelle-netz/SATZ.md`. Here `1 - ζ` is large compared with `1 / (1 + n)`,
and the slope is `-a / ζ` with `n * a = (1 + n) * (1 - ζ) - 1`.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X : ℝ}

/-- The last step: a polynomial inequality. -/
theorem second_branch_poly {a t : ℝ} (hn : 0 < n) (ha0 : 0 < a) (ha1 : a < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    1 < (1 + a + (1 - a) * t + (a * (2 - a) + (1 - a) ^ 2 * t) / n) * ((1 - t) * (1 - a * t) + n * t ^ 2) := by
  obtain ⟨A₁, h₁⟩ : ∃ A₁, A₁ = a * (2 - a) + (1 - a) ^ 2 * t := ⟨_, rfl⟩
  obtain ⟨A₂, h₂⟩ : ∃ A₂, A₂ = 1 + a + (1 - a) * t := ⟨_, rfl⟩
  obtain ⟨A₃, h₃⟩ : ∃ A₃, A₃ = a + a ^ 2 + (1 - a) * t := ⟨_, rfl⟩
  have ha1' : 0 < 1 - a := by linarith
  have ht1' : 0 < 1 - t := by linarith
  have hat : 1 - t ≤ 1 - a * t := by nlinarith
  have hat0 : 0 < 1 - a * t := by linarith
  have p1 : 0 < A₁ := by
    rw [h₁]
    have : 0 < a * (2 - a) := mul_pos ha0 (by linarith)
    positivity
  have p2 : 0 < A₂ := by rw [h₂]; positivity
  have p3 : 0 < A₃ := by rw [h₃]; positivity
  have h32 : A₃ ≤ A₂ := by rw [h₂, h₃]; nlinarith
  have h41 : A₃ < 4 * A₁ := by
    have e : 4 * A₁ - A₃ = a * (7 - 5 * a) + (1 - a) * (3 - 4 * a) * t := by rw [h₁, h₃]; ring
    have : 0 < a * (7 - 5 * a) + (1 - a) * (3 - 4 * a) * t := by
      rcases le_total a (3 / 4) with h | h
      · have h5 : 0 ≤ (1 - a) * (3 - 4 * a) * t := mul_nonneg (mul_nonneg ha1'.le (by linarith)) ht0.le
        have h6 : 0 < a * (7 - 5 * a) := mul_pos ha0 (by linarith)
        linarith
      · have h5 : (1 - a) * (4 * a - 3) * t ≤ (1 - a) * (4 * a - 3) * 1 :=
          mul_le_mul_of_nonneg_left ht1.le (mul_nonneg ha1'.le (by linarith))
        nlinarith
    linarith
  rw [← h₁, ← h₂]
  obtain ⟨K, hK⟩ : ∃ K, K = (1 - t) * (1 - a * t) * A₁ := ⟨_, rfl⟩
  have pK : 0 < K := by rw [hK]; positivity
  have h5 : (1 - t) * t * A₃ < n * t ^ 2 * A₂ + K / n := by
    have h6 : (0 : ℝ) ≤ n * t ^ 2 * A₂ + K / n := by positivity
    refine lt_of_pow_lt_pow_left₀ 2 h6 ?_
    have h7 : 4 * (t ^ 2 * A₂ * K) ≤ (n * t ^ 2 * A₂ + K / n) ^ 2 := by
      have e : 4 * (t ^ 2 * A₂ * K) = 4 * ((n * t ^ 2 * A₂) * (K / n)) := by field_simp
      rw [e]; nlinarith [sq_nonneg (n * t ^ 2 * A₂ - K / n)]
    refine lt_of_lt_of_le ?_ h7
    have h8 : A₃ * A₃ < A₂ * (4 * A₁) := mul_lt_mul' h32 h41 p3.le p2
    have h9 : (1 - t) * (A₃ * A₃) < (1 - a * t) * (A₂ * (4 * A₁)) := mul_lt_mul' hat h8 (by positivity) hat0
    have h10 : 0 < (1 - t) * t ^ 2 := by positivity
    have h11 := mul_lt_mul_of_pos_left h9 h10
    have e1 : ((1 - t) * t * A₃) ^ 2 = (1 - t) * t ^ 2 * ((1 - t) * (A₃ * A₃)) := by ring
    have e2 : 4 * (t ^ 2 * A₂ * K) = (1 - t) * t ^ 2 * ((1 - a * t) * (A₂ * (4 * A₁))) := by rw [hK]; ring
    rw [e1, e2]; exact h11
  have e : (A₂ + A₁ / n) * ((1 - t) * (1 - a * t) + n * t ^ 2)
      = A₂ * ((1 - t) * (1 - a * t)) + t ^ 2 * A₁ + (n * t ^ 2 * A₂ + K / n) := by
    rw [hK]; field_simp; ring
  have e3 : A₂ * ((1 - t) * (1 - a * t)) + t ^ 2 * A₁ - 1
      = (1 - t) * (a - a * (2 + a) * t - (1 - a) * t ^ 2) := by rw [h₁, h₂]; ring
  have h12 : -((1 - t) * t * A₃) ≤ (1 - t) * (a - a * (2 + a) * t - (1 - a) * t ^ 2) := by
    have e4 : (1 - t) * (a - a * (2 + a) * t - (1 - a) * t ^ 2) + (1 - t) * t * A₃
        = (1 - t) * (a * (1 - t)) := by rw [h₃]; ring
    have : 0 ≤ (1 - t) * (a * (1 - t)) := by positivity
    linarith
  rw [e]
  linarith

/-- The second branch. -/
theorem second_branch {a : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hn : 0 < n) (hnℓ : n ≤ ℓ)
    (ha : n * a = (1 + n) * (1 - ζ) - 1) (ha0 : 0 < a) (hb : (1 + n) * (1 - ζ) ≤ a * (1 + ℓ)) (hs0 : 0 < s)
    (hX : 0 ≤ X) (hX1 : a / ζ * (1 - ℓ * (s - 1)) ≤ X) : 0 < core n s ζ (-(a / ζ)) + log (1 + X) := by
  have hX0 : 0 < 1 + X := by linarith
  have ha1 : a < 1 := by
    have : n * a < n * 1 := by nlinarith
    exact lt_of_mul_lt_mul_left this hn.le
  have hζ : ζ = n * (1 - a) / (1 + n) := by field_simp; linarith
  rcases lt_or_ge 1 s with hs | hs
  · have hD : 1 < n * (s - 1) + (1 + n) * (1 - ζ) := by nlinarith
    have h1 := hfun_pos (by positivity : 0 < 1 / s) (by rw [ne_eq, div_eq_one_iff_eq hs0.ne']; exact hs.ne)
    have h2 := log_nonneg (by linarith : 1 ≤ 1 + X)
    have h3 : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs.le
    have h4 : 0 ≤ (1 - 1 / s) * (n * (s - 1) + (1 + n) * (1 - ζ)) :=
      mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ a / ζ * (n * (s - 1) + (1 + n) * (1 - ζ) - 1) := mul_nonneg (by positivity) (by linarith)
    unfold core
    linarith
  · have h1a : 0 < 1 - a := by linarith
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = s / (1 - a) := ⟨_, rfl⟩
    have hσ0 : 0 < σ := by rw [hσ]; positivity
    have hsσ : s = σ * (1 - a) := by rw [hσ]; field_simp
    have e : core n s ζ (-(a / ζ)) = n * (σ - 1) ^ 2 / σ + a * (σ - 1) + log s := by
      unfold core
      rw [hfun_inv_eq, hζ, hsσ]
      field_simp
      ring
    have hI : 1 - a + a * ((1 + n) / n) * (1 + ℓ * (1 - s)) ≤ (1 - a) * (1 + X) := by
      have h1 := mul_le_mul_of_nonneg_left hX1 h1a.le
      have h2 : (1 - a) * (a / ζ * (1 - ℓ * (s - 1))) = a * ((1 + n) / n) * (1 + ℓ * (1 - s)) := by
        rw [hζ]; field_simp; ring
      linarith
    have hℓ0 : 0 < ℓ := by linarith
    have hds : 0 ≤ ℓ * (1 - s) := mul_nonneg hℓ0.le (by linarith)
    have hbn : (1 + n) / n = 1 + 1 / n := by field_simp; ring
    have h1n : 0 < 1 / n := by positivity
    have hI1 : 1 + a * (ℓ * (1 - s)) ≤ (1 - a) * (1 + X) := by
      have : 0 ≤ a * (1 / n) * (1 + ℓ * (1 - s)) := by positivity
      rw [hbn] at hI
      linarith
    have hlog : log s + log (1 + X) = log (σ * ((1 - a) * (1 + X))) := by
      rw [← mul_assoc, ← hsσ, log_mul hs0.ne' hX0.ne']
    have h1aX : 0 < (1 - a) * (1 + X) := by positivity
    rw [e, add_assoc, hlog]
    rcases le_or_gt 1 σ with h | h
    · have h1 : 0 ≤ n * (σ - 1) ^ 2 / σ := by positivity
      have h2 : 0 ≤ a * (σ - 1) := mul_nonneg ha0.le (by linarith)
      rcases eq_or_lt_of_le hs with h3 | h3
      · have h4 : 1 < σ := by rw [hσ, h3, lt_div_iff₀ h1a]; linarith
        have h5 : 0 < a * (σ - 1) := mul_pos ha0 (by linarith)
        have h6 : 0 ≤ a * (ℓ * (1 - s)) := by positivity
        have h7 := log_nonneg (one_le_mul_of_one_le_of_one_le h4.le (by linarith : 1 ≤ (1 - a) * (1 + X)))
        linarith
      · have h4 : 0 < a * (ℓ * (1 - s)) := mul_pos ha0 (mul_pos hℓ0 (by linarith))
        have h5 := log_pos (one_lt_mul_of_le_of_lt h (by linarith : 1 < (1 - a) * (1 + X)))
        linarith
    · obtain ⟨t, ht⟩ : ∃ t, t = 1 - σ := ⟨_, rfl⟩
      have hσt : σ = 1 - t := by linarith
      have ht0 : 0 < t := by linarith
      have ht1 : t < 1 := by linarith
      have h1s : 1 - s = a + (1 - a) * t := by rw [hsσ, hσt]; ring
      have hℓa : 1 - a + n * a ≤ a * ℓ := by linarith
      have hI2 : 1 + a + (1 - a) * t + (a * (2 - a) + (1 - a) ^ 2 * t) / n ≤ (1 - a) * (1 + X) := by
        refine le_trans ?_ hI
        have h2 : (1 - a + n * a) * (1 - s) ≤ a * ℓ * (1 - s) := mul_le_mul_of_nonneg_right hℓa (by linarith)
        have h3 : (1 + 1 / n) * (a + (1 - a + n * a) * (1 - s)) ≤ (1 + 1 / n) * (a + a * ℓ * (1 - s)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h4 : 1 - a + a * ((1 + n) / n) * (1 + ℓ * (1 - s))
            = 1 - a + (1 + 1 / n) * (a + a * ℓ * (1 - s)) := by rw [hbn]; ring
        have h5 : 1 + a + (1 - a) * t + (a * (2 - a) + (1 - a) ^ 2 * t) / n
              + (n * a * (a + (1 - a) * t))
            = 1 - a + (1 + 1 / n) * (a + (1 - a + n * a) * (1 - s)) := by
          rw [h1s]; field_simp; ring
        have h6 : 0 ≤ n * a * (a + (1 - a) * t) := by positivity
        rw [h4]
        linarith
      have h2 := second_branch_poly hn ha0 ha1 ht0 ht1
      have hP : 0 < (1 - t) * (1 - a * t) + n * t ^ 2 := by
        have : 0 < (1 - t) * (1 - a * t) := mul_pos (by linarith) (by nlinarith)
        positivity
      have h3 := h2.trans_le (mul_le_mul_of_nonneg_right hI2 hP.le)
      have h4 : 1 - ((1 - a * t) + n * t ^ 2 / σ) < log (σ * ((1 - a) * (1 + X))) := by
        refine log_ge_of_mul_lt (by positivity) ?_
        have : (1 - a * t + n * t ^ 2 / σ) * (σ * ((1 - a) * (1 + X)))
            = (1 - a) * (1 + X) * (σ * (1 - a * t) + n * t ^ 2) := by field_simp
        rw [this, hσt]; exact h3
      have h5 : (σ - 1) ^ 2 = t ^ 2 := by rw [ht]; ring
      rw [h5]
      have h6 : a * (σ - 1) = -(a * t) := by rw [ht]; ring
      linarith

end SIRS.FatalNetwork
