module

public import Mathlib

@[expose] public section

/-!
# Two infectious stages with vaccination: the inequality when nobody is immune

Only real numbers, no model. `g` is the square root of the ratio of the susceptible people to their
number at the equilibrium, `ρ` the quotient of the ratios for the second and the first stage. The
numbers `b₁, b₂ ≥ 0` come from the rates, `K` is `1 - b₂ (g ^ 2 - 1) + b₁`, and `m` is `0` or a small
positive number. `beta` collects the terms that do not depend on the infected people.
-/

namespace SIRS.VaccinatedStages

/-- The terms that do not depend on the infected people. -/
def beta (b₁ b₂ m g : ℝ) : ℝ := (g + 1) ^ 2 * (b₁ + b₂ - m) - b₁ * g ^ 2

theorem beta_nonneg {b₁ b₂ m g : ℝ} (h1 : 0 ≤ b₁) (hm : m ≤ b₂) (hg : 0 ≤ g) :
    0 ≤ beta b₁ b₂ m g := by
  unfold beta
  have h2 := mul_nonneg (sq_nonneg (g + 1)) (sub_nonneg.2 hm)
  have h3 : 0 ≤ b₁ * ((g + 1) ^ 2 - g ^ 2) := mul_nonneg h1 (by nlinarith)
  nlinarith

/-- `1 - beta ≤ K`. -/
theorem one_sub_beta_le {b₁ b₂ m g : ℝ} (hg : 0 ≤ g)
    (hC : m * (g + 1) ≤ 2 * (b₁ + b₂)) :
    1 - beta b₁ b₂ m g ≤ 1 - b₂ * (g ^ 2 - 1) + b₁ := by
  have h3 : 0 ≤ (g + 1) * (2 * (b₁ + b₂) - m * (g + 1)) :=
    mul_nonneg (by linarith) (sub_nonneg.2 hC)
  unfold beta
  nlinarith

/-- The inequality with the storage functions of the first kind. -/
theorem end_pos {b₁ b₂ m g ρ K V : ℝ} (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (hm : m ≤ b₂) (hg : 0 ≤ g)
    (hC : m * (g + 1) ≤ 2 * (b₁ + b₂)) (hb : (g ^ 2 - 1) * (b₁ + b₂) ≤ 1)
    (hK : K = 1 - b₂ * (g ^ 2 - 1) + b₁) (hK0 : 0 < K) (hρ : 0 < ρ) (hg1 : g ≠ 1)
    (hV1 : 1 ≤ ρ → K * (g + 1) ^ 2 ≤ V) (hV2 : ρ < 1 → ρ * (K * (g + 1) ^ 2) ≤ V) :
    0 < (g - 1) ^ 2 * (V + beta b₁ b₂ m g - 1) + (g * ρ - 1) ^ 2 / ρ := by
  have hw : 0 < (g - 1) ^ 2 := by positivity
  have hβ := one_sub_beta_le (b₂ := b₂) hg hC
  rw [← hK] at hβ
  have hβ0 := beta_nonneg h1 hm hg
  have hL : 0 ≤ (g * ρ - 1) ^ 2 / ρ := by positivity
  rcases le_or_gt 1 ρ with h | h
  · have h4 := hV1 h
    rcases hg.eq_or_lt with h0 | h0
    · have h3 : 0 ≤ V + beta b₁ b₂ m g - 1 := by
        rw [← h0] at h4 hβ ⊢
        linarith
      have h5 : 0 < (g * ρ - 1) ^ 2 / ρ := by
        rw [← h0, zero_mul]; positivity
      linarith [mul_nonneg hw.le h3]
    · have h3 : 0 < V + beta b₁ b₂ m g - 1 := by
        nlinarith [mul_pos hK0 h0, mul_pos hK0 (mul_pos h0 h0)]
      linarith [mul_pos hw h3]
  · have h3 := hV2 h
    rcases lt_or_gt_of_ne hg1 with hg2 | hg2
    · have h4 : (g - 1) ^ 2 ≤ (g * ρ - 1) ^ 2 / ρ := by
        rw [le_div_iff₀ hρ]
        have : 0 ≤ (1 - ρ) * (1 - g ^ 2 * ρ) := mul_nonneg (by linarith) (by nlinarith)
        nlinarith
      have h5 : 0 < V := lt_of_lt_of_le (by positivity) h3
      nlinarith [mul_pos hw h5, mul_nonneg hw.le hβ0]
    · -- a quadratic polynomial in `ρ` without zeros
      have hu : 0 < g ^ 2 - 1 := by nlinarith
      have hKw : K * (g - 1) ^ 2 < 4 * (g + 1) ^ 2 - 4 * g := by
        have h4 : (g - 1) * (b₁ + b₂) ≤ 1 := by
          have := mul_nonneg (mul_nonneg hg (sub_pos.2 hg2).le) (add_nonneg h1 h2)
          nlinarith
        have h5 : K ≤ 1 + (b₁ + b₂) := by nlinarith [mul_nonneg h2 hu.le]
        have h6 := mul_le_mul_of_nonneg_right h5 hw.le
        have h7 := mul_le_mul_of_nonneg_left h4 (sub_pos.2 hg2).le
        nlinarith
      have h8 : 0 < (K * (g ^ 2 - 1) ^ 2 + g ^ 2) * ρ ^ 2 - (K * (g - 1) ^ 2 + 2 * g) * ρ + 1 := by
        set A := K * (g ^ 2 - 1) ^ 2 + g ^ 2 with hA
        set B := K * (g - 1) ^ 2 + 2 * g with hB
        have hA0 : 0 < A := by positivity
        have h9 : B ^ 2 - 4 * A
            = -(K * (g - 1) ^ 2 * (4 * (g + 1) ^ 2 - 4 * g - K * (g - 1) ^ 2)) := by
          rw [hA, hB]; ring
        have h10 : 0 < K * (g - 1) ^ 2 * (4 * (g + 1) ^ 2 - 4 * g - K * (g - 1) ^ 2) :=
          mul_pos (mul_pos hK0 hw) (by linarith)
        have h11 : 4 * A * (A * ρ ^ 2 - B * ρ + 1) = (2 * A * ρ - B) ^ 2 - (B ^ 2 - 4 * A) := by ring
        by_contra! h12
        have := mul_nonneg (by linarith : 0 ≤ 4 * A) (neg_nonneg.2 h12)
        nlinarith [sq_nonneg (2 * A * ρ - B)]
      have h9 : 0 < ((K * (g ^ 2 - 1) ^ 2 + g ^ 2) * ρ ^ 2
          - (K * (g - 1) ^ 2 + 2 * g) * ρ + 1) / ρ := div_pos h8 hρ
      have h10 : ((K * (g ^ 2 - 1) ^ 2 + g ^ 2) * ρ ^ 2 - (K * (g - 1) ^ 2 + 2 * g) * ρ + 1) / ρ
          = (g - 1) ^ 2 * (ρ * (K * (g + 1) ^ 2) - K) + (g * ρ - 1) ^ 2 / ρ := by
        field_simp
        ring
      rw [h10] at h9
      have h11 := mul_le_mul_of_nonneg_left
        (by linarith : ρ * (K * (g + 1) ^ 2) - K ≤ V + beta b₁ b₂ m g - 1) hw.le
      linarith

/-- The inequality with the storage function of the second kind. `d` is the number of people in the
second stage, relative to the equilibrium, minus the number of all infected people, relative to that
number at the equilibrium; both are divided by the latter. -/
theorem end_pos' {b₁ b₂ g ρ K V c d : ℝ} (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (hg : 0 ≤ g)
    (h4 : b₁ ≤ 1 / 4) (hb : (g ^ 2 - 1) * (b₁ + b₂) ≤ 1)
    (hK : K = 1 - b₂ * (g ^ 2 - 1) + b₁) (hK0 : 0 < K) (hρ : 0 < ρ) (hg1 : g ≠ 1)
    (hc0 : 0 ≤ c) (hcK : c ≤ K)
    (hd1 : 1 ≤ ρ → 0 ≤ d ∧ d ≤ ρ - 1) (hd2 : ρ < 1 → d ≤ 0 ∧ ρ - 1 ≤ d)
    (hV : K * (g + 1) ^ 2 * (1 + d) ≤ V) :
    0 < (g - 1) ^ 2 * (V + beta b₁ b₂ 0 g - 1) + (g * ρ - 1) ^ 2 / ρ
      - c * (g ^ 2 - 1) * d := by
  have hw : 0 < (g - 1) ^ 2 := by positivity
  have hKg : 0 < K * (g + 1) ^ 2 := by positivity
  have key := end_pos (m := 0) (V := V) h1 h2 h2 hg (by linarith) hb hK hK0 hρ hg1
    (fun h => by have := (hd1 h).1; nlinarith) (fun h => by have := (hd2 h).2; nlinarith)
  have hβ0 := beta_nonneg h1 h2 hg
  have hV' := mul_le_mul_of_nonneg_left hV hw.le
  rcases le_or_gt 1 ρ with h | h
  · obtain ⟨d0, d1⟩ := hd1 h
    rcases lt_or_gt_of_ne hg1 with hg2 | hg2
    · have : 0 ≤ c * (1 - g ^ 2) * d := mul_nonneg (mul_nonneg hc0 (by nlinarith)) d0
      linarith
    · have hu : 0 < g ^ 2 - 1 := by nlinarith
      have hK4 : K ≤ 5 / 4 := by nlinarith [mul_nonneg h2 hu.le]
      -- the last term but one grows with `ρ`
      have hL : (g - 1) ^ 2 + d * (g ^ 2 - 1 + g ^ 2 * d) / (1 + d) ≤ (g * ρ - 1) ^ 2 / ρ := by
        have e1 : (g - 1) ^ 2 + d * (g ^ 2 - 1 + g ^ 2 * d) / (1 + d)
            = g ^ 2 * (1 + d) - 2 * g + 1 / (1 + d) := by field_simp; ring
        have e2 : (g * ρ - 1) ^ 2 / ρ = g ^ 2 * ρ - 2 * g + 1 / ρ := by field_simp; ring
        have e3 : 1 / (1 + d) - 1 / ρ ≤ ρ - (1 + d) := by
          rw [div_sub_div _ _ (by positivity) hρ.ne', div_le_iff₀ (by positivity)]
          have : 1 ≤ (1 + d) * ρ := by nlinarith
          nlinarith
        rw [e1, e2]
        nlinarith
      have hq : 0 < d * (g ^ 2 - 1 + g ^ 2 * d) / (1 + d) + K * (g ^ 2 - 1) ^ 2 * (1 + d)
          - K * (g ^ 2 - 1) * d := by
        have e1 : d * (g ^ 2 - 1 + g ^ 2 * d) / (1 + d) + K * (g ^ 2 - 1) ^ 2 * (1 + d)
            - K * (g ^ 2 - 1) * d
            = (d * (g ^ 2 - 1) + (g ^ 2 - K / 4) * d ^ 2
              + K * (d / 2 - (g ^ 2 - 1) * (1 + d)) ^ 2) / (1 + d) := by field_simp; ring
        rw [e1]
        refine div_pos ?_ (by linarith)
        have t1 : 0 ≤ (g ^ 2 - K / 4) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
        have t2 : 0 ≤ K * (d / 2 - (g ^ 2 - 1) * (1 + d)) ^ 2 := by positivity
        rcases d0.eq_or_lt with h5 | h5
        · rw [← h5]
          have := mul_pos hK0 (pow_pos hu 2)
          nlinarith
        · linarith [mul_pos h5 hu]
      have h6 : c * (g ^ 2 - 1) * d ≤ K * (g ^ 2 - 1) * d := by gcongr
      nlinarith [mul_nonneg hw.le hβ0]
  · obtain ⟨d0, d1⟩ := hd2 h
    rcases lt_or_gt_of_ne hg1 with hg2 | hg2
    · obtain ⟨k, hk⟩ : ∃ k, k = 1 - g ^ 2 := ⟨_, rfl⟩
      have hk0 : 0 < k := by rw [hk]; nlinarith
      obtain ⟨r, hr⟩ : ∃ r, r = 1 - ρ := ⟨_, rfl⟩
      have hr0 : 0 < r := by linarith
      have hr1 : r < 1 := by linarith
      have hL : (g * ρ - 1) ^ 2 / ρ = (g - 1) ^ 2 + r * k + r ^ 2 / (1 - r) := by
        have hρr : ρ = 1 - r := by linarith
        have h1r : 1 - r ≠ 0 := by linarith
        rw [hρr, hk]; field_simp; ring
      have hβ : b₂ * k ^ 2 ≤ (g - 1) ^ 2 * beta b₁ b₂ 0 g := by
        have : (g - 1) ^ 2 * beta b₁ b₂ 0 g
            = b₂ * k ^ 2 + (g - 1) ^ 2 * (b₁ * (2 * g + 1)) := by rw [beta, hk]; ring
        rw [this]
        have : 0 ≤ (g - 1) ^ 2 * (b₁ * (2 * g + 1)) := by positivity
        linarith
      have hK' : K = 1 + b₂ * k + b₁ := by rw [hK, hk]; ring
      have h5 : c * (g ^ 2 - 1) * d ≤ K * k * r := by
        have : c * (g ^ 2 - 1) * d = c * k * (-d) := by rw [hk]; ring
        rw [this]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hcK hk0.le) (by linarith) (by linarith)
          (by positivity)
      have h6 : (1 - r) * k ^ 2 ≤ (g - 1) ^ 2 * V := by
        have h7 : (g - 1) ^ 2 * (K * (g + 1) ^ 2 * (1 + d)) = K * (1 + d) * k ^ 2 := by
          rw [hk]; ring
        rw [h7] at hV'
        refine le_trans ?_ hV'
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg k)
        have : 1 ≤ K := by rw [hK']; nlinarith [mul_nonneg h2 hk0.le]
        nlinarith
      have h7 : 2 * (r * k) ≤ r ^ 2 / (1 - r) + (1 - r) * k ^ 2 := by
        have h8 : r ^ 2 / (1 - r) + (1 - r) * k ^ 2 - 2 * (r * k)
            = (r - (1 - r) * k) ^ 2 / (1 - r) := by
          have : 1 - r ≠ 0 := by linarith
          field_simp; ring
        have h9 : 0 ≤ (r - (1 - r) * k) ^ 2 / (1 - r) := div_nonneg (sq_nonneg _) (by linarith)
        linarith
      have h8 : b₂ * k * k * r ≤ b₂ * k ^ 2 := by
        have := mul_nonneg h2 (sq_nonneg k)
        nlinarith
      have h9 : 0 < r * k := mul_pos hr0 hk0
      have h10 : K * k * r = r * k + b₂ * k * k * r + b₁ * (r * k) := by rw [hK']; ring
      nlinarith
    · have : 0 ≤ c * (g ^ 2 - 1) * (-d) :=
        mul_nonneg (mul_nonneg hc0 (by nlinarith)) (by linarith)
      linarith

end SIRS.VaccinatedStages
