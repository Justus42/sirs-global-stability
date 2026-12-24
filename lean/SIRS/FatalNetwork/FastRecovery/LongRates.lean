module

public import SIRS.FatalNetwork.FastRecovery.Tools

@[expose] public section

/-!
# Longer immunity: the three rates and their weights

`City.Rates C l₁ l₂ l₃`: the three rates at which the city forgets, with
`l₁ < γ + dY < l₂ < α + κ + dA < l₃` and `l₁ < δ + dZ ≤ l₂`. `weight` is the weight of an average over the past with one of these
rates.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

/-- The three rates. -/
structure Rates (C : City) (l₁ l₂ l₃ : ℝ) : Prop where
  pos : 0 < l₁
  lt_P : l₁ < C.γ + C.dY
  P_lt : C.γ + C.dY < l₂
  lt_R : l₂ < C.α + C.κ + C.dA
  R_lt : C.α + C.κ + C.dA < l₃
  lt_H : l₁ < C.δ + C.dZ
  H_le : C.δ + C.dZ ≤ l₂
  sum : l₁ + l₂ + l₃ = C.δ + C.dZ + (C.α + C.κ + C.dA) + (C.γ + C.dY)
  poly : ∀ l, (C.δ + C.dZ - l) * (C.α + C.κ + C.dA - l) * (C.γ + C.dY - l)
    - C.δ * (C.κ * (C.γ + C.dY - l) + C.α * C.γ) = (l₁ - l) * (l₂ - l) * (l₃ - l)

/-- A cubic polynomial with two zeros. -/
theorem cubic_roots {H R P B G l₁ l₂ l₃ : ℝ} (hne : l₁ ≠ l₂) (h3 : l₁ + l₂ + l₃ = H + R + P)
    (h1 : (H - l₁) * (R - l₁) * (P - l₁) - (B * (P - l₁) + G) = 0)
    (h2 : (H - l₂) * (R - l₂) * (P - l₂) - (B * (P - l₂) + G) = 0) (l : ℝ) :
    (H - l) * (R - l) * (P - l) - (B * (P - l) + G) = (l₁ - l) * (l₂ - l) * (l₃ - l) := by
  have e3 : l₃ = H + R + P - l₁ - l₂ := by linarith
  -- the difference is linear in `l` and vanishes at `l₁` and `l₂`
  have h4 : (l₂ - l₁) * ((H - l) * (R - l) * (P - l) - (B * (P - l) + G) - (l₁ - l) * (l₂ - l) * (l₃ - l)) = 0 := by
    rw [e3]
    linear_combination (l₂ - l) * h1 + (l - l₁) * h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne.symm))

theorem Ok.exists_rates {C : City} (h : C.Ok) (hD : C.γ ≠ 0) (hδ : 0 < C.δ) (hd : ¬C.NoDeaths)
    (h1 : C.κ * (C.γ + C.dY) + C.α * C.γ < C.κ * (C.α + C.κ + C.dA))
    (h2 : C.κ * (C.δ + C.dZ - (C.γ + C.dY)) ≤ C.α * C.γ) : ∃ l₁ l₂ l₃, C.Rates l₁ l₂ l₃ := by
  have hγ : 0 < C.γ := h.γ_nonneg.lt_of_ne' hD
  have hα := h.α_pos
  have hκ := h.κ_nonneg
  have hA := h.dA_nonneg
  have hY := h.dY_nonneg
  have hZ := h.dZ_nonneg
  obtain ⟨P, hP⟩ : ∃ P, P = C.γ + C.dY := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = C.δ + C.dZ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = C.α + C.κ + C.dA := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = C.α * C.γ := ⟨_, rfl⟩
  have hG0 : 0 < G := hG ▸ mul_pos hα hγ
  rw [← hP, ← hR, ← hG] at h1
  rw [← hP, ← hH, ← hG] at h2
  have hP0 : 0 < P := by linarith
  have hR0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hκ0 : 0 < C.κ := hκ.lt_of_ne fun h3 => by rw [← h3] at h1; linarith
  have hPR : P < R := by
    by_contra! h3
    linarith [mul_le_mul_of_nonneg_left h3 hκ]
  let f : ℝ → ℝ := fun l => (H - l) * (R - l) * (P - l) - (C.δ * C.κ * (P - l) + C.δ * G)
  have hf : Continuous f := by fun_prop
  have f0 : 0 < f 0 := by
    have e : f 0 = R * P * C.dZ + C.δ * (C.α * C.dY + C.dA * P) := by
      change (H - 0) * (R - 0) * (P - 0) - (C.δ * C.κ * (P - 0) + C.δ * G) = _
      rw [hH, hR, hP, hG]; ring
    rw [e]
    by_cases h1 : C.dZ = 0
    · by_cases h2 : C.dY = 0
      · have h3 : 0 < C.dA := hA.lt_of_ne fun h3 => hd ⟨h3.symm, h2, h1⟩
        have := mul_pos hδ (mul_pos h3 hP0)
        rw [h1, h2]; linarith
      · have h3 : 0 < C.dY := hY.lt_of_ne' h2
        rw [h1]; positivity
    · have h3 : 0 < C.dZ := hZ.lt_of_ne' h1
      positivity
  have fP : f P < 0 := by
    have e : f P = -(C.δ * G) := by
      change (H - P) * (R - P) * (P - P) - (C.δ * C.κ * (P - P) + C.δ * G) = _
      ring
    rw [e]; linarith [mul_pos hδ hG0]
  have fR : 0 < f R := by
    have e : f R = C.δ * (C.κ * R - (C.κ * P + G)) := by
      change (H - R) * (R - R) * (P - R) - (C.δ * C.κ * (P - R) + C.δ * G) = _
      ring
    rw [e]; exact mul_pos hδ (by linarith)
  have fH : f H ≤ 0 := by
    have e : f H = -(C.δ * (G - C.κ * (H - P))) := by
      change (H - H) * (R - H) * (P - H) - (C.δ * C.κ * (P - H) + C.δ * G) = _
      ring
    rw [e, neg_nonpos]; exact mul_nonneg hδ.le (by linarith)
  obtain ⟨l₁, ⟨h3, h4⟩, h5⟩ := intermediate_value_Ioo' hP0.le hf.continuousOn ⟨fP, f0⟩
  obtain ⟨l₂, ⟨h6, h7⟩, h8⟩ := intermediate_value_Ioo hPR.le hf.continuousOn ⟨fP, fR⟩
  obtain ⟨l₃, hl₃⟩ : ∃ l₃, l₃ = H + R + P - l₁ - l₂ := ⟨_, rfl⟩
  have hsum : l₁ + l₂ + l₃ = H + R + P := by linarith
  have hpoly := cubic_roots (B := C.δ * C.κ) (G := C.δ * G) (by linarith : l₁ ≠ l₂) hsum h5 h8
  have h9 : R < l₃ := by
    have h10 : 0 < (R - l₁) * (R - l₂) * (l₃ - R) := by
      have : (R - l₁) * (R - l₂) * (l₃ - R) = f R := by
        change _ = (H - R) * (R - R) * (P - R) - (C.δ * C.κ * (P - R) + C.δ * G)
        rw [hpoly]; ring
      rw [this]; exact fR
    have h11 : 0 < (R - l₁) * (R - l₂) := mul_pos (by linarith) (by linarith)
    linarith [(mul_pos_iff_of_pos_left h11).1 h10]
  have fH' : (l₁ - H) * (l₂ - H) * (l₃ - H) ≤ 0 := by rw [← hpoly]; exact fH
  have h12 : l₁ < H := by
    by_contra! h13
    rcases h13.eq_or_lt with h14 | h14
    · have h15 : f H = 0 := h14 ▸ h5
      have h16 : f H = -(C.δ * (G - C.κ * (H - P))) := by
        change (H - H) * (R - H) * (P - H) - (C.δ * C.κ * (P - H) + C.δ * G) = _
        ring
      have h17 : C.κ * (H - P) < 0 := mul_neg_of_pos_of_neg hκ0 (by linarith)
      have h18 := mul_pos hδ (show 0 < G - C.κ * (H - P) by linarith)
      linarith
    · have := mul_pos (mul_pos (sub_pos.2 h14) (show 0 < l₂ - H by linarith)) (show 0 < l₃ - H by linarith)
      linarith
  have h13 : H ≤ l₂ := by
    by_contra! h14
    rcases lt_or_ge H l₃ with h15 | h15
    · have := mul_pos (mul_pos (sub_pos.2 h12) (sub_pos.2 h14)) (sub_pos.2 h15)
      linarith
    · have := mul_lt_mul_of_pos_left (show R - P < H - P by linarith) hκ0
      linarith
  refine ⟨l₁, l₂, l₃, h3, hP ▸ h4, hP ▸ h6, hR ▸ h7, hR ▸ h9, hH ▸ h12, hH ▸ h13, ?_, fun l => ?_⟩
  · rw [← hH, ← hR, ← hP]; exact hsum
  · rw [← hH, ← hR, ← hP, ← hG, ← hpoly]; ring

/-- The weight of the average with the rate `l`, where `m` and `n` are the other two rates. -/
noncomputable def weight (C : City) (l m n : ℝ) : ℝ :=
  (C.α + C.κ + C.dA - l) * (C.γ + C.dY - l) / ((m - l) * (n - l))

namespace Rates

variable {C : City} {l₁ l₂ l₃ : ℝ} (hl : C.Rates l₁ l₂ l₃)

include hl

theorem weight₁_pos : 0 < C.weight l₁ l₂ l₃ := by
  have := hl.lt_P; have := hl.P_lt; have := hl.lt_R; have := hl.R_lt
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem weight₂_pos : 0 < C.weight l₂ l₁ l₃ := by
  have := hl.lt_P; have := hl.P_lt; have := hl.lt_R; have := hl.R_lt
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    (mul_neg_of_neg_of_pos (by linarith) (by linarith))

theorem weight₃_pos : 0 < C.weight l₃ l₁ l₂ := by
  have := hl.lt_P; have := hl.P_lt; have := hl.lt_R; have := hl.R_lt
  exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    (mul_pos_of_neg_of_neg (by linarith) (by linarith))

theorem ne : l₂ - l₁ ≠ 0 ∧ l₃ - l₁ ≠ 0 ∧ l₃ - l₂ ≠ 0 := by
  have := hl.lt_P; have := hl.P_lt; have := hl.lt_R; have := hl.R_lt
  exact ⟨by linarith, by linarith, by linarith⟩

theorem weight_sum : C.weight l₁ l₂ l₃ + C.weight l₂ l₁ l₃ + C.weight l₃ l₁ l₂ = 1 := by
  obtain ⟨h1, h2, h3⟩ := hl.ne
  unfold weight
  rw [show l₁ - l₂ = -(l₂ - l₁) by ring, show l₁ - l₃ = -(l₃ - l₁) by ring, show l₂ - l₃ = -(l₃ - l₂) by ring]
  field_simp
  ring

theorem weight_sum_H : C.weight l₁ l₂ l₃ * (C.δ + C.dZ - l₁) + C.weight l₂ l₁ l₃ * (C.δ + C.dZ - l₂)
    + C.weight l₃ l₁ l₂ * (C.δ + C.dZ - l₃) = 0 := by
  obtain ⟨h1, h2, h3⟩ := hl.ne
  have h4 := hl.sum
  unfold weight
  rw [show l₁ - l₂ = -(l₂ - l₁) by ring, show l₁ - l₃ = -(l₃ - l₁) by ring, show l₂ - l₃ = -(l₃ - l₂) by ring]
  have h5 : C.δ + C.dZ = l₁ + l₂ + l₃ - (C.α + C.κ + C.dA) - (C.γ + C.dY) := by linarith
  rw [h5]
  field_simp
  ring

theorem weight_sum_P : C.weight l₁ l₂ l₃ / (C.γ + C.dY - l₁) + C.weight l₂ l₁ l₃ / (C.γ + C.dY - l₂)
    + C.weight l₃ l₁ l₂ / (C.γ + C.dY - l₃) = 0 := by
  obtain ⟨h1, h2, h3⟩ := hl.ne
  have := hl.lt_P; have := hl.P_lt; have := hl.lt_R; have := hl.R_lt
  have h4 : C.γ + C.dY - l₁ ≠ 0 := by linarith
  have h5 : C.γ + C.dY - l₂ ≠ 0 := by linarith
  have h6 : C.γ + C.dY - l₃ ≠ 0 := by linarith
  unfold weight
  rw [show l₁ - l₂ = -(l₂ - l₁) by ring, show l₁ - l₃ = -(l₃ - l₁) by ring, show l₂ - l₃ = -(l₃ - l₂) by ring]
  field_simp
  ring

/-- `c₂ * l₃ + c₃ * l₂ = A₀`. -/
theorem weight_pair : C.weight l₂ l₁ l₃ * (l₂ - (C.δ + C.dZ)) * (l₂ - l₁) * l₃
    + C.weight l₃ l₁ l₂ * (l₃ - (C.δ + C.dZ)) * (l₃ - l₁) * l₂ = C.δ * (C.κ * (C.γ + C.dY) + C.α * C.γ) := by
  obtain ⟨h1, h2, h3⟩ := hl.ne
  have e2 := hl.poly l₂
  have e3 := hl.poly l₃
  unfold weight
  rw [show l₁ - l₂ = -(l₂ - l₁) by ring, show l₁ - l₃ = -(l₃ - l₁) by ring, show l₂ - l₃ = -(l₃ - l₂) by ring]
  field_simp
  linear_combination l₃ * e2 - l₂ * e3

theorem prod_P : (C.γ + C.dY - l₁) * (l₂ - (C.γ + C.dY)) * (l₃ - (C.γ + C.dY)) = C.δ * (C.α * C.γ) := by
  linear_combination hl.poly (C.γ + C.dY)

theorem A₀_lt : C.δ * (C.κ * (C.γ + C.dY) + C.α * C.γ)
    < (C.δ + C.dZ) * (C.α + C.κ + C.dA) * (C.γ + C.dY) := by
  have h1 := hl.pos
  have := hl.lt_P; have := hl.P_lt; have := hl.lt_R; have := hl.R_lt
  have h2 : 0 < l₁ * l₂ * l₃ := mul_pos (mul_pos h1 (by linarith)) (by linarith)
  linarith [hl.poly 0]

end Rates

end SIRS.FatalNetwork.City
