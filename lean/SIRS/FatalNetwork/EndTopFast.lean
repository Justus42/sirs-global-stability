module

public import SIRS.FatalNetwork.EndTop

@[expose] public section

/-!
# The end `μ * (1 + zs) = 1 + n`: more immune people than at the equilibrium

Section 8a of `verallgemeinerung/todesfaelle-netz/SATZ.md`, cases 1, 2 and 3. The notation is the one of
`SIRS/FatalNetwork/EndTop.lean`.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X N A q R zs μ : ℝ}

/-- Case 1: at least as many susceptible people as at the equilibrium. -/
theorem top_above_right (hq : 0 < q) (hR : 0 < R) (hR1 : 1 ≤ R ^ 2 * (1 - g)) (hg0 : 0 < g) (hg1 : g < 1)
    (hn : 0 ≤ n) (hℓ : 0 < ℓ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hN0 : 0 ≤ N) (hN : N ≤ 1) :
    (1 - μ) * ((g * N) ^ 2 / 2) ≤ n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N) := by
  have h1 := mul_nonneg hn (bracket_nonneg hq hR hg1 hR1)
  have h2 := log_le_two_hfun hq hR
  have h3 := neg_log_one_sub_gt hg0 hg1
  have h4 := log_nonneg hR1
  rw [log_mul (by positivity) (by linarith), log_pow] at h4
  push_cast at h4
  have h5 : g * N ≤ g := by nlinarith
  have h6 : (g * N) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  have h7 : 0 ≤ 2 * μ * ℓ * (1 - q) ^ 2 / q := by positivity
  have h8 : 0 ≤ (1 - μ) * (2 * hfun q + 2 * q * (R - 1) - g * N - (g * N) ^ 2 / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h9 : 0 ≤ μ * hfun q := mul_nonneg hμ0.le (hfun_nonneg hq)
  linarith

/-- `(1 - t) ^ (-1/2) ≥ 1 + t / 2 + 3 t² / 8`. -/
theorem inv_sqrt_ge {q t : ℝ} (hq : 0 < q) (h : q ^ 2 * (1 - t) = 1) (h0 : 0 ≤ t) (h1 : t < 1) :
    1 + t / 2 + 3 * t ^ 2 / 8 ≤ q := by
  have h2 : (1 + t / 2 + 3 * t ^ 2 / 8) ^ 2 * (1 - t) ≤ q ^ 2 * (1 - t) := by
    rw [h]
    have e : (1 + t / 2 + 3 * t ^ 2 / 8) ^ 2 * (1 - t) = 1 - t ^ 3 * (40 + 15 * t + 9 * t ^ 2) / 64 := by ring
    rw [e]
    have : 0 ≤ t ^ 3 * (40 + 15 * t + 9 * t ^ 2) / 64 := by positivity
    linarith
  exact (sq_le_sq₀ (by positivity) hq.le).1 (le_of_mul_le_mul_right h2 (by linarith))

/-- The bracket for `q = (1 - w) ^ (-1/2)`, `R = (1 - g) ^ (-1/2)`. -/
theorem bracket_ge {w : ℝ} (hq : 0 < q) (hR : 0 < R) (hqw : q ^ 2 * (1 - w) = 1) (hRg : R ^ 2 * (1 - g) = 1)
    (hw0 : 0 ≤ w) (hw1 : w < 1) (hg0 : 0 ≤ g) (hg1 : g < 1) :
    3 / 4 * g ^ 2 + 3 / 4 * w ^ 2 + 3 / 2 * (w * g) ≤ bracket g q R := by
  have h1 := inv_sqrt_ge hq hqw hw0 hw1
  have h2 := inv_sqrt_ge hR hRg hg0 hg1
  have h3 : (1 + w / 2 + 3 * w ^ 2 / 8) * (1 + g / 2 + 3 * g ^ 2 / 8) ≤ q * R :=
    mul_le_mul h1 h2 (by positivity) hq.le
  have h4 : (1 - g) / q ^ 2 = (1 - g) * (1 - w) := by
    rw [div_eq_iff (by positivity)]; linear_combination -(1 - g) * hqw
  have h5 : 0 ≤ 3 * w ^ 2 / 8 * (g / 2 + 3 * g ^ 2 / 8) + w / 2 * (3 * g ^ 2 / 8) := by positivity
  rw [bracket, h4]
  nlinarith

/-- Case 2, `ℓ ≤ 1`. -/
theorem top_fast_left_sq {w : ℝ} (hq : 0 < q) (hR : 0 < R) (hqw : q ^ 2 * (1 - w) = 1)
    (hRg : R ^ 2 * (1 - g) = 1) (hw0 : 0 ≤ w) (hw1 : w < 1) (hg0 : 0 < g) (hg1 : g < 1) (hn : ℓ ≤ n)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hN0 : 0 ≤ N) (hN : N ≤ 1 + ℓ * w) :
    (1 - μ) * ((g * N) ^ 2 / 2) ≤ n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N) := by
  have h0 := bracket_ge hq hR hqw hRg hw0 hw1 hg0.le hg1
  have h1 : ℓ * (3 * (w * g)) ≤ n * bracket g q R := by
    refine mul_le_mul hn ?_ (by positivity) (by linarith)
    nlinarith [sq_nonneg (w - g)]
  have h2 := log_le_two_hfun hq hR
  have h3 := neg_log_one_sub_gt hg0 hg1
  have h4 : 0 = log (R ^ 2 * (1 - g)) := by rw [hRg, log_one]
  rw [log_mul (by positivity) (by linarith), log_pow] at h4
  push_cast at h4
  have h5 : g * N ≤ g * (1 + ℓ * w) := mul_le_mul_of_nonneg_left hN hg0.le
  have h6 : (g * N) ^ 2 ≤ (g * (1 + ℓ * w)) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  have h7 : 0 ≤ 2 * μ * ℓ * (1 - q) ^ 2 / q := by positivity
  obtain ⟨d, hd⟩ : ∃ d, d = g * (ℓ * w) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by
    have : ℓ * w ≤ 1 := by nlinarith
    rw [hd]; nlinarith
  have h10 : (g * (1 + ℓ * w)) ^ 2 ≤ g ^ 2 + 3 * d := by
    have : (g * (1 + ℓ * w)) ^ 2 = g ^ 2 + 2 * (g * d) + d * d := by rw [hd]; ring
    rw [this]; nlinarith
  have h11 : ℓ * (3 * (w * g)) = 3 * d := by rw [hd]; ring
  have h12 : g * (1 + ℓ * w) = g + d := by rw [hd]; ring
  rw [h12] at h5
  have h8 : 0 ≤ (1 - μ) * (n * bracket g q R + 2 * hfun q + 2 * q * (R - 1) - g * N - (g * N) ^ 2 / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h9 : 0 ≤ μ * (n * bracket g q R + 2 * hfun q) := by
    have := hfun_nonneg hq
    exact mul_nonneg hμ0.le (by linarith)
  linarith

/-- The rest of the tangent bound at `μ = 1`. -/
theorem tangent_rest {d : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hd : 0 ≤ d) (hX : 0 ≤ X) (hX1 : X ≤ g + g * d) :
    hfun (1 + X) - X ^ 2 / (2 * (1 + X)) ≤ 1 / 10 * g ^ 2 + 3 / 5 * (g * d) := by
  have h1 := le_log_one_add_of_nonneg hX
  rw [hfun_one_add]
  have h2 : X - 2 * X / (X + 2) - X ^ 2 / (2 * (1 + X)) = X * X ^ 2 / (2 * (1 + X) * (X + 2)) := by
    field_simp; ring
  have h3 : X ^ 2 / (2 * (1 + X) * (X + 2)) ≤ X / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hX (sq_nonneg (X - 1)), sq_nonneg (X - 7 / 5)]
  have h4 : X ^ 2 / (2 * (1 + X) * (X + 2)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h5 : 0 ≤ X ^ 2 / (2 * (1 + X) * (X + 2)) := by positivity
  have h6 : X * X ^ 2 / (2 * (1 + X) * (X + 2)) = X * (X ^ 2 / (2 * (1 + X) * (X + 2))) := by ring
  rw [h6] at h2
  generalize X ^ 2 / (2 * (1 + X) * (X + 2)) = Q at *
  have h7 : X * Q ≤ (g + g * d) * Q := mul_le_mul_of_nonneg_right hX1 h5
  have h8 : g * Q ≤ g * ((g + g * d) / 10) := mul_le_mul_of_nonneg_left (by linarith) hg0.le
  have h9 : g * d * Q ≤ g * d * (1 / 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h10 : g * (g * d) ≤ g * d := by nlinarith [mul_nonneg hg0.le hd]
  linarith

/-- Case 2, `1 < ℓ`. -/
theorem top_fast_left_log {w : ℝ} (hq : 0 < q) (hR : 0 < R) (hqw : q ^ 2 * (1 - w) = 1)
    (hRg : R ^ 2 * (1 - g) = 1) (hw0 : 0 ≤ w) (hw1 : w < 1) (hg0 : 0 < g) (hg1 : g < 1) (hn : ℓ ≤ n)
    (hℓ1 : 1 < ℓ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hN0 : 0 ≤ N) (hN : N ≤ 1 + ℓ * w) :
    hfun (1 + g * N) - μ * ((g * N) ^ 2 / (2 * (1 + g * N)))
      ≤ n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N) := by
  have hℓ : 0 < ℓ := by linarith
  have h0 := bracket_ge hq hR hqw hRg hw0 hw1 hg0.le hg1
  have h1 : ℓ * (3 / 4 * g ^ 2 + 3 / 4 * w ^ 2 + 3 / 2 * (w * g)) ≤ n * bracket g q R :=
    mul_le_mul hn h0 (by positivity) (by linarith)
  have h1' : 3 * (ℓ * (w * g)) ≤ ℓ * (3 / 4 * g ^ 2 + 3 / 4 * w ^ 2 + 3 / 2 * (w * g)) := by
    have : 0 ≤ ℓ * (w - g) ^ 2 := by positivity
    nlinarith
  have h1'' : g ^ 2 / 10 + 3 / 5 * (ℓ * (w * g)) ≤ ℓ * (3 / 4 * g ^ 2 + 3 / 4 * w ^ 2 + 3 / 2 * (w * g)) := by
    have e1 : g ^ 2 ≤ ℓ * g ^ 2 := by nlinarith [sq_nonneg g]
    have e2 : 0 ≤ ℓ * w ^ 2 := by positivity
    have e3 : 0 ≤ ℓ * (w * g) := by positivity
    have e4 : 0 ≤ g ^ 2 := sq_nonneg g
    linarith
  have h2 := log_le_two_hfun hq hR
  have h3 := neg_log_one_sub_add_log hg0 hg1
  have h4 : 0 = log (R ^ 2 * (1 - g)) := by rw [hRg, log_one]
  rw [log_mul (by positivity) (by linarith), log_pow] at h4
  push_cast at h4
  have h5 : g * N ≤ g + g * (ℓ * w) := by nlinarith
  have hX0 : 0 ≤ g * N := by positivity
  have hd0 : 0 ≤ g * (ℓ * w) := by positivity
  have h6 := (hfun_one_add_mono hX0 h5).trans (hfun_one_add_add_le hg0.le hd0)
  have h7 : 0 ≤ 2 * μ * ℓ * (1 - q) ^ 2 / q := by positivity
  have h8 := tangent_rest hg0 hg1 (by positivity : 0 ≤ ℓ * w) hX0 h5
  have h9 := hfun_one_add (X := g)
  have e : g * (ℓ * w) = ℓ * (w * g) := by ring
  rw [e] at h5 h6 h8
  have a1 : 0 ≤ (1 - μ) * (n * bracket g q R + 2 * hfun q + 2 * q * (R - 1) - g * N - hfun (1 + g * N)) :=
    mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ μ * (n * bracket g q R + 2 * hfun q
      - (hfun (1 + g * N) - (g * N) ^ 2 / (2 * (1 + g * N)))) := by
    have := hfun_nonneg hq
    exact mul_nonneg hμ0.le (by linarith)
  linarith

end SIRS.FatalNetwork
