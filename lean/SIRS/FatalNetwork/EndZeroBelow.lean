module

public import SIRS.FatalNetwork.EndZero

@[expose] public section

/-!
# The inequality for one city without natural deaths, fewer immune people than at the equilibrium

Section 7 of `verallgemeinerung/todesfaelle-netz/SATZ.md`, parts 7c, 7d and 7e. The notation is the one of
`SIRS/FatalNetwork/EndZero.lean`.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X : ℝ}

/-! ### Fewer immune people than at the equilibrium -/

theorem core_neg {β : ℝ} (hs : 0 < s) :
    core n s ζ (-β) = log s - 1
      + (1 + (s - 1) * (n * (s - 1) + (1 + n) * (1 - ζ))
        - s * β * (1 - (n * (s - 1) + (1 + n) * (1 - ζ)))) / s := by
  unfold core
  rw [hfun_inv_eq]
  field_simp
  ring

/-- The inequality follows from a product inequality. -/
theorem core_neg_pos {β M : ℝ} (hs : 0 < s) (hX : 0 ≤ X)
    (hM : M = 1 + (s - 1) * (n * (s - 1) + (1 + n) * (1 - ζ))
      - s * β * (1 - (n * (s - 1) + (1 + n) * (1 - ζ))))
    (h : 1 ≤ M * (1 + X)) (h1 : 1 < M * (1 + X) ∨ s * (1 + X) ≠ 1) :
    0 < core n s ζ (-β) + log (1 + X) := by
  have hX0 : 0 < 1 + X := by linarith
  have hZ : 0 < s * (1 + X) := by positivity
  rw [core_neg hs, ← hM]
  have e : log s + log (1 + X) = log (s * (1 + X)) := (log_mul hs.ne' hX0.ne').symm
  have h2 : M / s * (s * (1 + X)) = M * (1 + X) := by field_simp
  have h3 : 1 - M / s < log (s * (1 + X)) := by
    rcases h1 with h1 | h1
    · exact log_ge_of_mul_lt hZ (by rw [h2]; exact h1)
    · have h4 := log_lt_sub_one_of_pos (inv_pos.2 hZ) (fun h6 => h1 (inv_eq_one.1 h6))
      rw [log_inv] at h4
      have h5 : (s * (1 + X))⁻¹ ≤ M / s := by rw [inv_le_iff_one_le_mul₀ hZ, h2]; exact h
      linarith
  linarith

/-- Fast vaccination. -/
theorem fast_below (hζ0 : 0 < ζ) (hζ : ζ < 1) (hℓ : 0 < ℓ) (hn : ℓ ≤ n) (hs0 : 0 < s) (hX : 0 ≤ X)
    (hX1 : (1 / ζ - 1) * (1 - ℓ * (s - 1)) ≤ X) : 0 < core n s ζ (1 - 1 / ζ) + log (1 + X) := by
  have h1ζ : 1 < 1 / ζ := by rw [lt_div_iff₀ hζ0]; linarith
  rcases le_or_gt s 1 with hs | hs
  · rw [core_fast hs0 hζ0]
    have h2 : 1 / ζ ≤ 1 + X := by
      have : 0 ≤ ℓ * (1 - s) := mul_nonneg hℓ.le (by linarith)
      nlinarith
    have h3 := log_le_log (by positivity) h2
    rw [one_div, log_inv] at h3
    have h4 := log_le_sub_one_of_pos (div_pos hζ0 hs0)
    rw [log_div hζ0.ne' hs0.ne'] at h4
    rcases eq_or_ne s ζ with h5 | h5
    · have h6 : 1 / ζ < 1 + X := by
        have : 0 < ℓ * (1 - s) := mul_pos hℓ (by linarith)
        nlinarith
      have h7 := log_lt_log (by positivity) h6
      rw [one_div, log_inv] at h7
      have : 0 ≤ n * (ζ - s) ^ 2 / (s * ζ) := by
        have : 0 ≤ n := by linarith
        positivity
      linarith
    · have : 0 < n * (ζ - s) ^ 2 / (s * ζ) := by
        have : 0 < n := by linarith
        have : 0 < (ζ - s) ^ 2 := by
          have := sub_ne_zero.2 h5.symm
          positivity
        positivity
      linarith
  · have e : (1 : ℝ) - 1 / ζ = -(1 / ζ - 1) := by ring
    rw [e]
    refine core_neg_pos (M := ζ + n * (s - ζ) ^ 2 / ζ) hs0 hX (by field_simp; ring) ?_
      (Or.inr (by nlinarith : 1 < s * (1 + X)).ne')
    have h2 : ζ + (1 - ζ) * (1 - ℓ * (s - 1)) ≤ ζ * (1 + X) := by
      have h3 := mul_le_mul_of_nonneg_left hX1 hζ0.le
      have h4 : ζ * ((1 / ζ - 1) * (1 - ℓ * (s - 1))) = (1 - ζ) * (1 - ℓ * (s - 1)) := by field_simp
      linarith
    have h3 : (ζ + n * (s - ζ) ^ 2 / ζ) * (1 + X) * ζ
        = (ζ + n * (s - ζ) ^ 2 / ζ) * (ζ * (1 + X)) := by ring
    have h4 : ζ ≤ ζ * (1 + X) := by nlinarith
    have h5 : n * (s - ζ) ^ 2 ≤ n * (s - ζ) ^ 2 / ζ * (ζ * (1 + X)) := by
      have : n * (s - ζ) ^ 2 / ζ * (ζ * (1 + X)) = n * (s - ζ) ^ 2 * (1 + X) := by field_simp
      rw [this]
      have : 0 ≤ n * (s - ζ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith
    have h6 : ℓ * (4 * ((s - 1) * (1 - ζ))) ≤ n * (s - ζ) ^ 2 :=
      mul_le_mul hn (by nlinarith [sq_nonneg (s - 1 - (1 - ζ))])
        (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))) (by linarith)
    have h7 : 0 ≤ ℓ * ((s - 1) * (1 - ζ)) := mul_nonneg hℓ.le (mul_nonneg (by linarith) (by linarith))
    have h8 := mul_le_mul_of_nonneg_left h2 hζ0.le
    have h9 : ζ * 1 ≤ ζ * ((ζ + n * (s - ζ) ^ 2 / ζ) * (1 + X)) := by
      have : ζ * (ℓ * ((s - 1) * (1 - ζ))) ≤ ℓ * ((s - 1) * (1 - ζ)) := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left h9 hζ0

end SIRS.FatalNetwork
