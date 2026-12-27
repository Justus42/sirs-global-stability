module

public import Mathlib

@[expose] public section

/-!
# An inequality for the susceptible fraction and the second stage

`S` is the susceptible fraction, `z` the fraction in the second stage, `ρ = 1 / R0`, `a = 1 - ρ`. `gap_nonneg` is Lemma A of
`verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md`, and `loss` is the function `D` of Lemma B there.
-/

open Set

namespace SIRS.InfectionAge

/-- `f` times the right side minus the left side of Lemma A, bounded below by two squares. -/
theorem gap_bound {ρ S f : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hS : 0 < S) (hf : 0 < f) :
    (1 - S) * (√(ρ / S) * f - (1 - ρ)) ^ 2 + (1 - ρ) * f * S * (√(ρ / S) - 1) ^ 2 ≤
      f * ((1 - ρ) * Real.log (S / ρ) + (1 - ρ) * (f - (1 - ρ)) * (f - (1 - S)) / f - f * (1 - ρ / S)) := by
  have hq : 0 < ρ / S := div_pos h0 hS
  have hv : 0 < √(ρ / S) := Real.sqrt_pos.2 hq
  have e1 : √(ρ / S) ^ 2 = ρ / S := Real.sq_sqrt hq.le
  have e2 : S * (ρ / S) = ρ := by field_simp
  have hlog : Real.log (S / ρ) = -(2 * Real.log √(ρ / S)) := by
    rw [← Real.log_rpow hv, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, e1, ← Real.log_inv,
      inv_div]
  have h3 := Real.log_le_sub_one_of_pos hv
  have e3 : f * ((1 - ρ) * Real.log (S / ρ) + (1 - ρ) * (f - (1 - ρ)) * (f - (1 - S)) / f - f * (1 - ρ / S))
      = (1 - ρ) * f * Real.log (S / ρ) + (1 - ρ) * (f - (1 - ρ)) * (f - (1 - S)) - f ^ 2 * (1 - ρ / S) := by
    field_simp
  rw [e3, hlog]
  have e4 : S * √(ρ / S) ^ 2 = ρ := by rw [e1, e2]
  generalize √(ρ / S) = v at *
  rw [← e1]
  have h4 : 0 ≤ (1 - ρ) * f * (2 * (v - 1 - Real.log v)) :=
    mul_nonneg (mul_nonneg (by linarith) hf.le) (by linarith)
  clear e1 e2 e3 hlog hq
  subst e4
  linear_combination h4

theorem gap_nonneg {ρ S f : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hS : 0 < S) (hS1 : S ≤ 1) (hf : 0 < f) :
    0 ≤ (1 - ρ) * Real.log (S / ρ) + (1 - ρ) * (f - (1 - ρ)) * (f - (1 - S)) / f - f * (1 - ρ / S) := by
  have h2 := gap_bound h0 h1 hS hf
  have h3 : 0 ≤ (1 - S) * (√(ρ / S) * f - (1 - ρ)) ^ 2 + (1 - ρ) * f * S * (√(ρ / S) - 1) ^ 2 :=
    add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hf.le) hS.le) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right (h3.trans h2) hf

theorem gap_eq_zero {ρ S f : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hS : 0 < S) (hS1 : S ≤ 1) (hf : 0 < f)
    (h : (1 - ρ) * Real.log (S / ρ) + (1 - ρ) * (f - (1 - ρ)) * (f - (1 - S)) / f - f * (1 - ρ / S) = 0) :
    S = ρ ∧ f = 1 - ρ := by
  have h2 := gap_bound h0 h1 hS hf
  rw [h, mul_zero] at h2
  have h3 : 0 ≤ (1 - S) * (√(ρ / S) * f - (1 - ρ)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : 0 < (1 - ρ) * f * S := mul_pos (mul_pos (by linarith) hf) hS
  have h5 : (√(ρ / S) - 1) ^ 2 = 0 :=
    le_antisymm (by by_contra! h6; linarith [mul_pos h4 h6]) (sq_nonneg _)
  have h6 : √(ρ / S) = 1 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5]
  have h7 : S = ρ := by
    rw [Real.sqrt_eq_one, div_eq_one_iff_eq hS.ne'] at h6
    exact h6.symm
  refine ⟨h7, ?_⟩
  rw [h6, one_mul, sub_self, zero_pow two_ne_zero, mul_zero, add_zero, h7] at h2
  have h8 : (f - (1 - ρ)) ^ 2 = 0 :=
    le_antisymm (by by_contra! h9; linarith [mul_pos (sub_pos.2 h1) h9]) (sq_nonneg _)
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h8]

/-- What the function `S - ρ * log S + K * (z - z* * log z)` loses in the state `S`, `z`. -/
noncomputable def loss (c d m ρ S z : ℝ) : ℝ :=
  (1 - ρ) * (m + c * d / (c + d + m)) * Real.log (S / ρ) - (m * (1 - S) + d * z) * (1 - ρ / S) -
    d * (1 - ρ) / (c + d + m) * (1 - c * (1 - ρ) / (c + d + m) / z) * (c * (1 - S) - (c + d + m) * z)

/-- The loss consists of a part from births and deaths and a part from the loss of immunity. -/
theorem loss_eq {c d m ρ S z : ℝ} (hc : 0 < c) (hd : 0 < d) (hm : 0 ≤ m) (hS : 0 < S) (hz : 0 < z) :
    loss c d m ρ S z = m * ((1 - ρ) * Real.log (S / ρ) - (1 - S) * (1 - ρ / S)) +
      c * d / (c + d + m) * ((1 - ρ) * Real.log (S / ρ) + (1 - ρ) * ((c + d + m) * z / c - (1 - ρ)) *
        ((c + d + m) * z / c - (1 - S)) / ((c + d + m) * z / c) - (c + d + m) * z / c * (1 - ρ / S)) := by
  have h : 0 < c + d + m := by linarith
  unfold loss
  field_simp
  ring

theorem birth_part_nonneg {ρ S : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hS : 0 < S) :
    0 ≤ (1 - ρ) * Real.log (S / ρ) - (1 - S) * (1 - ρ / S) := by
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hS h0)
  rw [inv_div] at h2
  have h3 : (1 - S) * (1 - ρ / S) = (1 - ρ) * (1 - ρ / S) - (S - ρ) ^ 2 / S := by field_simp; ring
  have h4 : 0 ≤ (S - ρ) ^ 2 / S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_pos.2 h1).le]

variable {c d m ρ S z : ℝ}

theorem loss_nonneg (hc : 0 < c) (hd : 0 < d) (hm : 0 ≤ m) (h0 : 0 < ρ) (h1 : ρ < 1) (hS : 0 < S) (hS1 : S ≤ 1)
    (hz : 0 < z) : 0 ≤ loss c d m ρ S z := by
  rw [loss_eq hc hd hm hS hz]
  have h : 0 < c + d + m := by linarith
  exact add_nonneg (mul_nonneg hm (birth_part_nonneg h0 h1 hS))
    (mul_nonneg (by positivity) (gap_nonneg h0 h1 hS hS1 (by positivity)))

theorem eq_of_loss_eq_zero (hc : 0 < c) (hd : 0 < d) (hm : 0 ≤ m) (h0 : 0 < ρ) (h1 : ρ < 1) (hS : 0 < S)
    (hS1 : S ≤ 1) (hz : 0 < z) (hl : loss c d m ρ S z = 0) : S = ρ ∧ z = c * (1 - ρ) / (c + d + m) := by
  have h : 0 < c + d + m := by linarith
  have hf : 0 < (c + d + m) * z / c := by positivity
  rw [loss_eq hc hd hm hS hz] at hl
  have h2 := mul_nonneg hm (birth_part_nonneg h0 h1 hS)
  have h3 := gap_nonneg h0 h1 hS hS1 hf
  have h4 : 0 < c * d / (c + d + m) := by positivity
  obtain ⟨e1, e2⟩ := gap_eq_zero h0 h1 hS hS1 hf
    (le_antisymm (by by_contra! h5; linarith [mul_pos h4 h5]) h3)
  refine ⟨e1, ?_⟩
  rw [div_eq_iff hc.ne'] at e2
  rw [eq_div_iff h.ne']
  linarith

theorem loss_continuousOn (c d m : ℝ) (h0 : 0 < ρ) :
    ContinuousOn (fun p : ℝ × ℝ => loss c d m ρ p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  unfold loss
  have h1 : ∀ p ∈ (Ioi 0 ×ˢ Ioi 0 : Set (ℝ × ℝ)), p.1 ≠ 0 := fun p hp => (ne_of_gt hp.1)
  have h2 : ∀ p ∈ (Ioi 0 ×ˢ Ioi 0 : Set (ℝ × ℝ)), p.2 ≠ 0 := fun p hp => (ne_of_gt hp.2)
  have h3 : ∀ p ∈ (Ioi 0 ×ˢ Ioi 0 : Set (ℝ × ℝ)), p.1 / ρ ≠ 0 := fun p hp => div_ne_zero (h1 p hp) h0.ne'
  fun_prop (disch := assumption)

end SIRS.InfectionAge
