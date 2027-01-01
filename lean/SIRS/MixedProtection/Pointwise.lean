module

public import Mathlib

@[expose] public section

/-!
# The inequality at every time

Let `y` be the number of the infectious, `Z` the number of all others who are protected, `B = 1 - Z`, `S = B - y`, and `r` the number of
those who lose their protection per unit of time, where the unit is the mean length of the infectious stage. At the equilibrium
`S = ρ`, `y = r = e` and `Z = θ * e`, and `b = ρ + e` is the value of `B`.
-/

namespace SIRS.MixedProtection

/-- **The inequality at every time.** It has no condition on `ρ` and `θ`. -/
theorem pointwise {ρ e θ b y r Z : ℝ} (hρ : 0 < ρ) (he : 0 < e) (hθ : 0 ≤ θ) (hb : b = ρ + e) (h1 : b + θ * e = 1)
    (hy : 0 < y) (hr : 0 < r) (hZ : 0 ≤ Z) (hZθ : θ = 0 → Z = 0) (hS : 0 < 1 - Z - y) :
    e * (1 - Z - y - ρ) ^ 2 / 8 ≤ e * Real.log ((1 - Z - y) / ρ) + ρ * r * y / ((1 - Z - y) * (1 - Z)) + e ^ 2 * y / (b * r) -
      e * y / (1 - Z) - e ^ 2 / b + (b / (1 - Z) - 1) * (Z / θ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 1 - Z := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = B - y := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hSd, hB]; exact hS
  have hB0 : 0 < B := by linarith
  have hB1 : B ≤ 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : b ≤ 1 := by nlinarith
  rw [← hB, ← hSd]
  obtain ⟨t, ht0, ht⟩ : ∃ t > 0, S = t ^ 2 * B := ⟨√(S / B), Real.sqrt_pos.2 (by positivity), by
    rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ > 0, ρ = τ ^ 2 * b := ⟨√(ρ / b), Real.sqrt_pos.2 (by positivity), by
    rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  have ht1 : t ≤ 1 := by
    by_contra! h
    have : 1 * B < t ^ 2 * B := mul_lt_mul_of_pos_right (by nlinarith) hB0
    linarith
  have hτ1 : τ ≤ 1 := by
    by_contra! h
    have : 1 * b < τ ^ 2 * b := mul_lt_mul_of_pos_right (by nlinarith) hb0
    linarith
  -- the logarithm
  have hlog : 2 * (1 - τ / t) + 1 - b / B ≤ Real.log (S / ρ) := by
    have e1 : S / ρ = (t / τ) ^ 2 * (B / b) := by rw [ht, hτ]; field_simp
    have l1 := Real.one_sub_inv_le_log_of_pos (show 0 < t / τ by positivity)
    have l2 := Real.one_sub_inv_le_log_of_pos (show 0 < B / b by positivity)
    rw [inv_div] at l1 l2
    rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  -- the mean of two terms
  have hmean : e * (2 * (y / B) * (τ / t)) ≤ ρ * r * y / (S * B) + e ^ 2 * y / (b * r) := by
    have e1 : ρ * r * y / (S * B) + e ^ 2 * y / (b * r) - e * (2 * (y / B) * (τ / t)) =
        y / (b * r) * (τ * b * r / (t * B) - e) ^ 2 := by rw [ht, hτ]; field_simp; ring
    have : 0 ≤ y / (b * r) * (τ * b * r / (t * B) - e) ^ 2 := by positivity
    linarith
  -- those protected after the infectious stage
  have hlate : e * (b / B - 1) + e * (b - B) ^ 2 ≤ (b / B - 1) * (Z / θ) := by
    rcases hθ.eq_or_lt with h0 | h0
    · have hz := hZθ h0.symm
      have hB' : B = 1 := by rw [hB, hz, sub_zero]
      have hb' : b = 1 := by rw [← h1, ← h0]; ring
      simp [hB', hb', hz]
    · have e1 : (b / B - 1) * (Z / θ) = e * (b / B - 1) + (b - B) ^ 2 * (1 / (B * θ)) := by
        have : Z = θ * e + b - B := by linarith
        rw [this]; field_simp; ring
      have h2 : e ≤ 1 / (B * θ) := by
        rw [le_div_iff₀ (by positivity)]
        have h3 : B * (θ * e) ≤ 1 * (θ * e) := mul_le_mul_of_nonneg_right hB1 (by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (b - B))
      linarith
  have hyB : y / B = 1 - t ^ 2 := by
    have : y = B - t ^ 2 * B := by linarith
    rw [this]; field_simp
  have heb : e / b = 1 - τ ^ 2 := by
    have : e = b - τ ^ 2 * b := by linarith
    rw [this]; field_simp
  have hsum : e * (2 * (1 - τ / t) + 1 - b / B) + e * (2 * (y / B) * (τ / t)) - e * y / B - e ^ 2 / b +
      (e * (b / B - 1) + e * (b - B) ^ 2) = e * ((t - τ) ^ 2 + (b - B) ^ 2) := by
    have e1 : e * y / B = e * (1 - t ^ 2) := by rw [← hyB]; ring
    have e2 : e ^ 2 / b = e * (1 - τ ^ 2) := by rw [← heb]; ring
    rw [e1, e2, hyB]
    field_simp
    ring
  have hsq : (S - ρ) ^ 2 / 8 ≤ (t - τ) ^ 2 + (b - B) ^ 2 := by
    have e1 : S - ρ = (t - τ) * ((t + τ) * B) + (B - b) * τ ^ 2 := by rw [ht, hτ]; ring
    have h2 : ((t + τ) * B) ^ 2 ≤ 4 := by
      have : (t + τ) * B ≤ 2 := by nlinarith
      have : 0 ≤ (t + τ) * B := by positivity
      nlinarith
    have h3 : (τ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hτ0.le hτ1)
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (t - τ))
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (B - b))
    rw [e1]
    nlinarith [sq_nonneg ((t - τ) * ((t + τ) * B) - (B - b) * τ ^ 2), sq_nonneg (b - B)]
  have h3 := mul_le_mul_of_nonneg_left hlog he.le
  have h4 := mul_le_mul_of_nonneg_left hsq he.le
  rw [← mul_div_assoc] at h4
  linarith

/-- The return, split into the inequality at every time, what those protected after the infectious stage contribute, and two
terms that are derivatives up to sign. -/
theorem split {ρ e θ b y r Z : ℝ} (hb : b = ρ + e) (hb0 : 0 < b) (hr : 0 < r) (hB : 0 < 1 - Z) (hS : 0 < 1 - Z - y) :
    e * Real.log ((1 - Z - y) / ρ) - r * (1 - ρ / (1 - Z - y)) =
      (e * Real.log ((1 - Z - y) / ρ) + ρ * r * y / ((1 - Z - y) * (1 - Z)) + e ^ 2 * y / (b * r) -
        e * y / (1 - Z) - e ^ 2 / b + (b / (1 - Z) - 1) * (Z / θ)) +
      (b / (1 - Z) - 1) * (y - Z / θ) - (ρ / (1 - Z) - 1) * (y - r) + e ^ 2 / b * (1 - y / r) := by
  obtain ⟨S, hSd⟩ : ∃ S, S = 1 - Z - y := ⟨_, rfl⟩
  have hB' : 1 - Z = S + y := by linarith
  rw [← hSd] at hS ⊢
  rw [hB'] at hB ⊢
  have hρ : ρ = b - e := by linarith
  generalize Real.log (S / ρ) = L
  generalize Z / θ = W
  rw [hρ]
  field_simp
  ring

end SIRS.MixedProtection
