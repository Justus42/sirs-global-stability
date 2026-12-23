module

public import SIRS.VaccinatedNetwork.Lag

@[expose] public section

/-!
# The two time scales of a city whose first stage recovers faster

The rates in this file include the death rate: `κ`, `g` and `ν` stand for `κ i + μ i`, `γ i + μ i` and
`ν i + μ i`. Let `X`, `Y`, `Z` be the deviations of `x`, `y`, `z` from the equilibrium, divided by `x*`. Then

  `Y' = -α * (X + Z) - (α + g) * Y`,  `Z' = (ν - κ) * X + (g - κ) * Y - (κ + δ) * Z`.

For `g < κ` this linear system, driven by `X`, has two real time scales `p₁ < p₂` (`exists_modes`), and

  `Y = j₁ * (t₁ - 1) + j₂ * (t₂ - 1)`,  `Z = k₁ * (t₁ - 1) + k₂ * (t₂ - 1)`

solves it if `t₁`, `t₂` follow `s = X + 1` as in `SIRS/VaccinatedNetwork/Lag.lean`. `exists_lag` finds the
weights that `Lag` needs, from the condition on the rates.
-/

namespace SIRS.VaccinatedNetwork

/-- The rates of a city with `g < κ`, death rates included. -/
structure Early where
  α : ℝ
  δ : ℝ
  κ : ℝ
  g : ℝ
  ν : ℝ

namespace Early

structure Valid (C : Early) : Prop where
  α_pos : 0 < C.α
  δ_pos : 0 < C.δ
  g_pos : 0 < C.g
  g_lt : C.g < C.κ
  ν_nonneg : 0 ≤ C.ν

variable (C : Early)

/-- `1 / Γ` is the mean duration of an infection. -/
noncomputable def Γ : ℝ := C.g * (C.α + C.κ) / (C.α + C.g)

/-- New infections at the equilibrium, divided by `x₀ - x*`. -/
noncomputable def H : ℝ := C.Γ * (C.ν + C.δ) / (C.Γ + C.δ)

/-- The two time scales, and how `Y` and `Z` depend on the two averages. -/
structure Modes (C : Early) (p₁ p₂ k₁ k₂ j₁ j₂ : ℝ) : Prop where
  p₁_pos : 0 < p₁
  p₁_lt : p₁ < C.κ + C.δ
  p₂_gt : C.κ + C.δ < p₂
  p₂_gt' : C.Γ + C.δ < p₂
  sum : p₁ + p₂ = C.α + C.g + C.κ + C.δ
  prod : p₁ * p₂ = (C.α + C.g) * (C.Γ + C.δ)
  k₁_eq : k₁ = (C.α + C.g - p₁) * (C.ν + C.δ - p₁) / ((p₂ - p₁) * p₁)
  k₂_eq : k₂ = (p₂ - (C.α + C.g)) * (C.ν + C.δ - p₂) / ((p₂ - p₁) * p₂)
  m_gt : p₁ < C.α + C.g
  m_lt : C.α + C.g < p₂
  driveY : j₁ * p₁ + j₂ * p₂ = -C.α
  driveZ : k₁ * p₁ + k₂ * p₂ = C.ν - C.κ
  modeY₁ : j₁ * p₁ = C.α * k₁ + (C.α + C.g) * j₁
  modeY₂ : j₂ * p₂ = C.α * k₂ + (C.α + C.g) * j₂
  modeZ₁ : k₁ * p₁ = (C.κ - C.g) * j₁ + (C.κ + C.δ) * k₁
  modeZ₂ : k₂ * p₂ = (C.κ - C.g) * j₂ + (C.κ + C.δ) * k₂
  total : C.ν - C.δ * (k₁ + k₂) = C.H

variable {C} (hC : C.Valid)

include hC

theorem Γ_pos : 0 < C.Γ := by
  have := hC.α_pos; have := hC.g_pos; have := hC.g_lt
  have : 0 < C.κ := by linarith
  unfold Γ; positivity

theorem H_pos : 0 < C.H := by
  have := Γ_pos hC; have := hC.δ_pos; have := hC.ν_nonneg
  unfold H; positivity

theorem exists_modes : ∃ p₁ p₂ k₁ k₂ j₁ j₂, C.Modes p₁ p₂ k₁ k₂ j₁ j₂ := by
  have hα := hC.α_pos
  have hδ := hC.δ_pos
  have hg := hC.g_pos
  have hκ := hC.g_lt
  have hΓ := Γ_pos hC
  have hm : 0 < C.α + C.g := by linarith
  have hΓm : C.Γ * (C.α + C.g) = C.g * (C.α + C.κ) := by unfold Γ; field_simp
  obtain ⟨m, hm'⟩ : ∃ m, m = C.α + C.g := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = C.κ + C.δ := ⟨_, rfl⟩
  have hb : 0 < C.α * (C.κ - C.g) := mul_pos hα (sub_pos.2 hκ)
  have hdisc : 0 < (m - q) ^ 2 + 4 * (C.α * (C.κ - C.g)) := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = √((m - q) ^ 2 + 4 * (C.α * (C.κ - C.g))) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 hdisc
  have hr2 : r ^ 2 = (m - q) ^ 2 + 4 * (C.α * (C.κ - C.g)) := by rw [hr, Real.sq_sqrt hdisc.le]
  have hr1 : |m - q| < r := by
    refine abs_lt_of_sq_lt_sq (by rw [hr2]; linarith) hr0.le
  obtain ⟨hr3, hr4⟩ := abs_lt.1 hr1
  obtain ⟨p₁, h₁⟩ : ∃ p, p = (m + q - r) / 2 := ⟨_, rfl⟩
  obtain ⟨p₂, h₂⟩ : ∃ p, p = (m + q + r) / 2 := ⟨_, rfl⟩
  have hsum : p₁ + p₂ = m + q := by rw [h₁, h₂]; ring
  have hprod : p₁ * p₂ = m * (C.Γ + C.δ) := by
    rw [h₁, h₂]
    linear_combination -hr2 / 4 - hΓm + (C.Γ - C.κ) * (hm' - hm') + C.Γ * (-hm') + C.κ * hm' + m * hq
  have hq0 : 0 < m * (C.Γ + C.δ) := by rw [hm']; positivity
  have h₂0 : 0 < p₂ := by rw [h₂]; linarith
  have h₁0 : 0 < p₁ := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h h₂0.le
    linarith
  have h1m : p₁ < m := by rw [h₁]; linarith
  have h2m : m < p₂ := by rw [h₂]; linarith
  have h1q : p₁ < q := by rw [h₁]; linarith
  have h2q : q < p₂ := by rw [h₂]; linarith
  have h12 : 0 < p₂ - p₁ := by linarith
  have hb' : (m - p₁) * (p₂ - m) = C.α * (C.κ - C.g) := by
    linear_combination m * hsum - hprod + m * hq - hΓm + (C.κ - C.Γ) * hm'
  have hN₁ : (p₂ - p₁) * p₁ ≠ 0 := (mul_pos h12 h₁0).ne'
  have hN₂ : (p₂ - p₁) * p₂ ≠ 0 := (mul_pos h12 h₂0).ne'
  have e2 : p₂ = m + q - p₁ := by linarith
  refine ⟨p₁, p₂, (C.α + C.g - p₁) * (C.ν + C.δ - p₁) / ((p₂ - p₁) * p₁),
    (p₂ - (C.α + C.g)) * (C.ν + C.δ - p₂) / ((p₂ - p₁) * p₂),
    -C.α * (C.ν + C.δ - p₁) / ((p₂ - p₁) * p₁), C.α * (C.ν + C.δ - p₂) / ((p₂ - p₁) * p₂),
    h₁0, hq ▸ h1q, hq ▸ h2q, ?_, ?_, ?_, rfl, rfl, hm' ▸ h1m, hm' ▸ h2m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h3 := mul_lt_mul h1m h h₂0 (hm'.symm ▸ hm).le
    linarith
  · rw [hsum, hm', hq]; ring
  · rw [hprod, hm']
  · field_simp; ring
  · field_simp
    rw [← hm']
    have : C.κ = p₁ + p₂ - m - C.δ := by rw [hsum, hq]; ring
    rw [this]; ring
  · field_simp; ring
  · field_simp; ring
  · rw [← hm', mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, ← add_div, div_left_inj₀ hN₁, ← hq]
    have : q = p₁ + p₂ - m := by linarith
    rw [this]
    linear_combination -(C.ν + C.δ - p₁) * hb'
  · rw [← hm', mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, ← add_div, div_left_inj₀ hN₂, ← hq]
    have : q = p₁ + p₂ - m := by linarith
    rw [this]
    linear_combination (C.ν + C.δ - p₂) * hb'
  · rw [← hm']
    have e1 : (m - p₁) * (C.ν + C.δ - p₁) / ((p₂ - p₁) * p₁)
        + (p₂ - m) * (C.ν + C.δ - p₂) / ((p₂ - p₁) * p₂)
        = (m * (C.ν + C.δ) - p₁ * p₂) / (p₁ * p₂) := by
      field_simp; ring
    rw [e1, hprod, H]
    have hm0 : m ≠ 0 := by rw [hm']; exact hm.ne'
    field_simp
    ring

/-- **The weights.** `R` stands for `x₀ / x*`; the function `Lag.store` is used with a bound `ρ` for
`x / x*` that is larger than `R`, except for `ν = 0`, where `ρ = R`. The hypothesis `h` is `Params.CondA`. -/
theorem exists_lag {R : ℝ} (hR : 1 < R)
    (h : C.δ * (C.κ - C.ν) ≤ C.Γ * (C.ν + C.δ) ∨
      C.ν ≤ C.g ∧ C.δ * (C.κ - C.ν) ≤ (C.g - C.ν) * (C.α + C.κ - C.ν)) :
    ∃ (L : Lag) (k₁ k₂ j₁ j₂ l : ℝ), L.Valid ∧ C.Modes L.p₁ L.p₂ k₁ k₂ j₁ j₂ ∧ 0 < l ∧
      L.ρ - 1 = l * (R - 1) ∧ R ≤ L.ρ ∧ (R < L.ρ ∨ C.ν = 0) ∧
      L.D₁ = -(l * C.δ * k₁ / C.H) ∧ L.D₂ = -(l * C.δ * k₂ / C.H) ∧
      L.a₁ + L.a₂ + L.g ≤ l * C.ν / C.H := by
  have hα := hC.α_pos
  have hδ := hC.δ_pos
  have hg := hC.g_pos
  have hκ := hC.g_lt
  have hν := hC.ν_nonneg
  have hΓ := Γ_pos hC
  have hH := H_pos hC
  obtain ⟨p₁, p₂, k₁, k₂, j₁, j₂, hM⟩ := exists_modes hC
  have h₁ := hM.p₁_pos
  have h12 : p₁ < p₂ := hM.p₁_lt.trans hM.p₂_gt
  have h₂ := h₁.trans h12
  have hp : 0 < p₂ - p₁ := sub_pos.2 h12
  -- the case with the weights for `ρ = R`
  suffices key : ∃ b₁ b₂ a₁ a₂ g : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ g ∧ b₁ + b₂ ≤ 1 ∧
      (b₁ + b₂ < 1 ∨ C.ν = 0) ∧ b₁ - a₁ - g * p₂ / (p₂ - p₁) = -(C.δ * k₁ / C.H) ∧
      b₂ - a₂ + g * p₁ / (p₂ - p₁) = -(C.δ * k₂ / C.H) by
    obtain ⟨b₁, b₂, a₁, a₂, g, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := key
    have htot : a₁ + a₂ + g ≤ C.ν / C.H := by
      have t1 := hM.total
      have t2 : C.ν / C.H = 1 + C.δ * k₁ / C.H + C.δ * k₂ / C.H := by
        field_simp; linear_combination t1
      have t3 : g * p₂ / (p₂ - p₁) - g * p₁ / (p₂ - p₁) = g := by field_simp
      linarith
    obtain ⟨l, hl0, hl1, hl2, hl3⟩ : ∃ l : ℝ, 0 < l ∧ 1 ≤ l ∧ l * (b₁ + b₂) ≤ 1 ∧ (1 < l ∨ C.ν = 0) := by
      rcases i7 with h | h
      · have : 0 < 1 + (b₁ + b₂) := by linarith
        refine ⟨2 / (1 + (b₁ + b₂)), by positivity, (one_le_div this).2 (by linarith), ?_,
          Or.inl ((one_lt_div this).2 (by linarith))⟩
        rw [div_mul_eq_mul_div, div_le_one this]
        linarith
      · exact ⟨1, one_pos, le_rfl, by linarith, Or.inr h⟩
    have hR1 : 0 < R - 1 := by linarith
    refine ⟨⟨1 + l * (R - 1), p₁, p₂, l * b₁, l * b₂, l * a₁, l * a₂, l * g⟩, k₁, k₂, j₁, j₂, l,
      ⟨?_, h₁, h12, mul_nonneg hl0.le i1, mul_nonneg hl0.le i2, mul_nonneg hl0.le i3,
        mul_nonneg hl0.le i4, mul_nonneg hl0.le i5, by linarith⟩, hM, hl0, by ring, ?_, ?_, ?_, ?_, ?_⟩
    · have := mul_pos hl0 hR1
      change 1 < 1 + l * (R - 1)
      linarith
    · change R ≤ 1 + l * (R - 1)
      nlinarith
    · refine hl3.imp_left fun h => ?_
      change R < 1 + l * (R - 1)
      nlinarith
    · simp only [Lag.D₁]
      linear_combination l * i8
    · simp only [Lag.D₂]
      linear_combination l * i9
    · change l * a₁ + l * a₂ + l * g ≤ _
      rw [mul_div_assoc]
      have := mul_le_mul_of_nonneg_left htot hl0.le
      linarith
  have hN₁ : 0 < (p₂ - p₁) * p₁ := mul_pos hp h₁
  have hN₂ : 0 < (p₂ - p₁) * p₂ := mul_pos hp h₂
  have hmp := sub_pos.2 hM.m_gt
  have hpm := sub_pos.2 hM.m_lt
  rcases le_or_gt (C.ν + C.δ) p₁ with hc | hc
  · -- both numbers are nonnegative
    have hk₁ : k₁ ≤ 0 := by
      rw [hM.k₁_eq]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hmp.le (by linarith)) hN₁.le
    have hk₂ : k₂ ≤ 0 := by
      rw [hM.k₂_eq]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpm.le (by linarith)) hN₂.le
    have t2 : -(C.δ * k₁ / C.H) + -(C.δ * k₂ / C.H) = 1 - C.ν / C.H := by
      have t1 := hM.total
      field_simp; linear_combination t1
    have hνH : 0 ≤ C.ν / C.H := div_nonneg hν hH.le
    refine ⟨-(C.δ * k₁ / C.H), -(C.δ * k₂ / C.H), 0, 0, 0, ?_, ?_, le_rfl, le_rfl, le_rfl, by linarith,
      ?_, by ring, by ring⟩
    · rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hδ.le hk₁) hH.le
    · rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hδ.le hk₂) hH.le
    · rcases hν.eq_or_lt with h | h
      · exact Or.inr h.symm
      · have := div_pos h hH
        exact Or.inl (by linarith)
  -- the first number is negative; then the first half of (a) holds
  have hrow : C.δ * (C.κ - C.ν) ≤ C.Γ * (C.ν + C.δ) := by
    refine h.resolve_right fun ⟨h3, h4⟩ => ?_
    have h5 : (C.ν + C.δ - p₁) * (p₂ - (C.ν + C.δ))
        = -((C.g - C.ν) * (C.α + C.κ - C.ν) - C.δ * (C.κ - C.ν)) := by
      have hΓm : C.Γ * (C.α + C.g) = C.g * (C.α + C.κ) := by unfold Γ; field_simp
      linear_combination (C.ν + C.δ) * hM.sum - hM.prod - hΓm
    have h6 : 0 < p₂ - (C.ν + C.δ) := by linarith [hM.p₂_gt]
    have h7 := mul_pos (sub_pos.2 hc) h6
    linarith
  have hk₁ : 0 < k₁ := by
    rw [hM.k₁_eq]; exact div_pos (mul_pos hmp (sub_pos.2 hc)) hN₁
  obtain ⟨A, hA⟩ : ∃ A, A = C.δ * k₁ / C.H := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = -(C.δ * k₂ / C.H) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  rw [← hA, ← hB]
  rcases le_or_gt B 0 with hB0 | hB0
  · exact ⟨0, 0, A, -B, 0, le_rfl, le_rfl, hA0.le, by linarith, le_rfl, by norm_num, Or.inl (by norm_num),
      by ring, by ring⟩
  rcases le_or_gt (A * p₁) (B * p₂) with hAB | hAB
  · -- one chain
    have hb : B - A * p₁ / p₂ = C.δ * (C.κ - C.ν) / (C.H * p₂) := by
      have := hM.driveZ
      rw [hA, hB]
      field_simp
      linear_combination -this
    have hlt : C.δ * (C.κ - C.ν) < C.H * p₂ := by
      refine hrow.trans_lt ?_
      have h3 : C.H * (C.Γ + C.δ) = C.Γ * (C.ν + C.δ) := by unfold H; field_simp
      rw [← h3]
      exact mul_lt_mul_of_pos_left hM.p₂_gt' hH
    have hb1 : B - A * p₁ / p₂ < 1 := by
      rw [hb]; exact (div_lt_one (mul_pos hH h₂)).2 hlt
    refine ⟨0, B - A * p₁ / p₂, 0, 0, A * (p₂ - p₁) / p₂, le_rfl, ?_, le_rfl, le_rfl, by positivity,
      by linarith, Or.inl (by linarith), ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ h₂]; exact hAB
    · field_simp; ring
    · field_simp; ring
  · refine ⟨0, 0, A - B * p₂ / p₁, 0, B * (p₂ - p₁) / p₁, le_rfl, le_rfl, ?_, le_rfl, by positivity,
      by norm_num, Or.inl (by norm_num), ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ h₁]; exact hAB.le
    · field_simp; ring
    · field_simp; ring

end Early

end SIRS.VaccinatedNetwork
