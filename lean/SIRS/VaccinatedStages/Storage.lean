module

public import Mathlib

@[expose] public section

/-!
# Two infectious stages with vaccination: storage functions

Units: the mean duration of an infection is `1`, so `γ (α + κ) = α + γ`. The deviations `zh`, `yh` of the
immune people and of the people in the second stage from the equilibrium satisfy a linear system with
the deviation `xh` of the susceptible people as input. Up to terms that decay exponentially, `zh` and
`yh` are linear functions of `η₁ = ξ'` and `η₀ = ξ`, where `ξ'' + D₁ ξ' + D₀ ξ = xh`.

`IsStorage … c₁ c₂ c₃` says: there is a quadratic form `S ≥ 0` in `η₁, η₀` with
`S' ≤ - xh * (c₁ zh + c₂ yh + c₃ xh)` up to decaying terms. This is passivity.
-/

namespace SIRS.VaccinatedStages

/-- The part of `zh` that decays. -/
def rest₁ (α κ γ ν zh η₁ η₀ : ℝ) : ℝ := zh - ((ν - κ) * η₁ + (α + γ) * (ν - 1) * η₀)

/-- The part of `yh` that decays. -/
def rest₂ (α ν δ yh η₁ η₀ : ℝ) : ℝ := yh + α * (η₁ + (ν + δ) * η₀)

/-- The second derivative of `ξ`. -/
def osc (α κ γ δ xh η₁ η₀ : ℝ) : ℝ := xh - (α + γ + κ + δ) * η₁ - (α + γ) * (1 + δ) * η₀

/-- A quadratic form in `η₁, η₀` that stores what the output `c₁ zh + c₂ yh + c₃ xh` supplies. -/
def IsStorage (α κ γ ν δ c₁ c₂ c₃ : ℝ) : Prop :=
  ∃ a b c : ℝ, (∀ η₁ η₀ : ℝ, 0 ≤ a * η₁ ^ 2 + b * (η₁ * η₀) + c * η₀ ^ 2) ∧
    ∀ xh zh yh η₁ η₀ : ℝ,
      (2 * a * η₁ + b * η₀) * osc α κ γ δ xh η₁ η₀ + (b * η₁ + 2 * c * η₀) * η₁
        ≤ -xh * (c₁ * zh + c₂ * yh + c₃ * xh)
          + xh * (c₁ * rest₁ α κ γ ν zh η₁ η₀ + c₂ * rest₂ α ν δ yh η₁ η₀)

/-- A quadratic form with nonnegative discriminant condition is nonnegative. -/
theorem quad_nonneg {a b c : ℝ} (ha : 0 < a) (h : b ^ 2 ≤ 4 * a * c) (x y : ℝ) :
    0 ≤ a * x ^ 2 + b * (x * y) + c * y ^ 2 := by
  have h1 : 4 * a * (a * x ^ 2 + b * (x * y) + c * y ^ 2)
      = (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
  have h2 : 0 ≤ 4 * a * (a * x ^ 2 + b * (x * y) + c * y ^ 2) := by
    rw [h1]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 h) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

section

variable {α κ γ ν δ : ℝ}

/-- `ν < 1`: the immune people themselves. -/
theorem isStorage_z (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hκ : 1 ≤ κ) (hν1 : ν < 1) :
    IsStorage α κ γ ν δ 1 0 0 := by
  have hp : 0 < κ - ν := by linarith
  have hq : 0 < (α + γ) * (1 - ν) := mul_pos (by positivity) (by linarith)
  have h1 : (α + γ) * (1 - ν) ≤ (α + γ + κ + δ) * (κ - ν) := by
    refine mul_le_mul ?_ ?_ ?_ ?_ <;> linarith
  refine ⟨(κ - ν) / 2, (α + γ) * (1 - ν), ((α + γ + κ + δ) * ((α + γ) * (1 - ν))
    + (α + γ) * (1 + δ) * (κ - ν)) / 2, quad_nonneg (by positivity) ?_, fun xh zh yh η₁ η₀ => ?_⟩
  · have h2 := mul_le_mul_of_nonneg_right h1 hq.le
    have h3 : 0 ≤ (κ - ν) * ((α + γ) * (1 + δ) * (κ - ν)) := by positivity
    linarith
  · have h2 := mul_nonneg (sub_nonneg.2 h1) (sq_nonneg η₁)
    have h3 : 0 ≤ (α + γ) * (1 + δ) * ((α + γ) * (1 - ν)) * η₀ ^ 2 := by positivity
    unfold osc rest₁ rest₂
    linarith

/-- `1 ≤ ν`: the immune people, measured from their value at rest for the given `xh`. -/
theorem isStorage_p (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hκ : 1 ≤ κ) (hν1 : 1 ≤ ν) :
    IsStorage α κ γ ν δ 1 0 (-((ν - 1) / (1 + δ))) := by
  have hι : 0 < 1 + δ := by positivity
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (ν - 1) / (1 + δ) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact div_nonneg (by linarith) hι.le
  have hν : ν = 1 + Z * (1 + δ) := by rw [hZ]; field_simp; ring
  -- `B = - b₁`
  obtain ⟨B, hB⟩ : ∃ B, B = κ - 1 + Z * (α + γ + κ - 1) := ⟨_, rfl⟩
  have hB1 : Z * (α + γ) ≤ B := by
    have := mul_nonneg hZ0 (by linarith : 0 ≤ κ - 1)
    linarith
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ Z * (α + γ)).trans hB1
  have hD : 0 ≤ (α + γ + κ + δ) * B - Z * ((α + γ) * (1 + δ)) := by
    have h1 := mul_le_mul (by linarith : 1 + δ ≤ α + γ + κ + δ) hB1 (by positivity) (by positivity)
    linarith
  rw [← hZ]
  refine ⟨(B + Z * (α + γ + κ + δ)) / 2, Z * ((α + γ) * (1 + δ)), B * ((α + γ) * (1 + δ)) / 2,
    fun η₁ η₀ => ?_, fun xh zh yh η₁ η₀ => ?_⟩
  · rcases (add_nonneg hB0 (by positivity : 0 ≤ Z * (α + γ + κ + δ))).eq_or_lt with h | h
    · have h1 : B = 0 := by
        have : 0 ≤ Z * (α + γ + κ + δ) := by positivity
        linarith
      have h2 : Z * (α + γ) = 0 := le_antisymm (hB1.trans h1.le) (by positivity)
      have h3 : Z = 0 := (mul_eq_zero.1 h2).resolve_right (by positivity)
      simp [h1, h3]
    · refine quad_nonneg (by linarith) ?_ _ _
      have h1 := mul_nonneg (mul_nonneg hZ0 hD) (by positivity : 0 ≤ (α + γ) * (1 + δ))
      have h2 : 0 ≤ B * B * ((α + γ) * (1 + δ)) := by positivity
      linarith
  · have h2 := mul_nonneg hD (sq_nonneg η₁)
    have h3 : 0 ≤ Z * osc α κ γ δ xh η₁ η₀ ^ 2 := by positivity
    rw [hν] at *
    unfold osc rest₁ rest₂ at *
    rw [hB] at *
    linarith

/-- The second output, if `(γ - ν) (α + κ - ν) ≤ δ (κ - ν)`. -/
theorem isStorage_star (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hκ : 1 ≤ κ)
    (hb : (α + γ) * (1 - ν) ≤ (κ - ν) * (ν + δ)) :
    IsStorage α κ γ ν δ ((ν + δ) / (1 + δ)) ((ν - 1) / (1 + δ) * ((α + γ) / α)) 0 := by
  have hι : 0 < 1 + δ := by positivity
  obtain ⟨B, hB⟩ : ∃ B, B = ((κ - ν) * (ν + δ) - (α + γ) * (1 - ν)) / (1 + δ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact div_nonneg (by linarith) hι.le
  refine ⟨B / 2, 0, B * ((α + γ) * (1 + δ)) / 2, fun η₁ η₀ => by
    rw [zero_mul, add_zero]; positivity, fun xh zh yh η₁ η₀ => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have h2 : 0 ≤ (α + γ + κ + δ) * B * η₁ ^ 2 := by positivity
  have h3 : -xh * ((ν + δ) / (1 + δ) * zh + (ν - 1) / (1 + δ) * ((α + γ) / α) * yh + 0 * xh)
          + xh * ((ν + δ) / (1 + δ) * rest₁ α κ γ ν zh η₁ η₀
            + (ν - 1) / (1 + δ) * ((α + γ) / α) * rest₂ α ν δ yh η₁ η₀) = xh * (B * η₁) := by
    rw [hB]
    unfold rest₁ rest₂
    field_simp
    ring
  rw [h3]
  unfold osc
  linarith

/-- A positive definite form is at least a multiple of the sum of squares. -/
theorem exists_quad_lower {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : b ^ 2 < 4 * a * c) :
    ∃ k > 0, ∀ x y : ℝ, k * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + b * (x * y) + c * y ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, k = (4 * a * c - b ^ 2) / (4 * (a + c)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by linarith) (by positivity)
  have hk1 : 4 * k * (a + c) = 4 * a * c - b ^ 2 := by rw [hk]; field_simp
  have hka : k < a := by
    by_contra! h1
    have := mul_le_mul_of_nonneg_right h1 (add_pos ha hc).le
    nlinarith [sq_nonneg b, mul_pos ha ha]
  refine ⟨k, hk0, fun x y => ?_⟩
  have := quad_nonneg (b := b) (c := c - k) (sub_pos.2 hka) (by nlinarith [sq_nonneg k]) x y
  linarith

/-- The linear system for `zh` and `yh` is stable, with `xh` as a perturbation. -/
theorem exists_linear_decay (ν : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hκ : γ ≤ κ) :
    ∃ w₁ > 0, ∃ w₂ > 0, ∃ c > 0, ∃ K ≥ 0, ∀ xh zh yh : ℝ,
      2 * w₁ * zh * ((γ - κ) * yh + (ν - κ) * xh - (κ + δ) * zh)
        + 2 * w₂ * yh * (-(α * (xh + zh)) - (α + γ) * yh)
        ≤ -c * (w₁ * zh ^ 2 + w₂ * yh ^ 2) + K * xh ^ 2 := by
  have hκ0 : 0 < κ := hγ.trans_le hκ
  obtain ⟨k, hk⟩ : ∃ k, k = κ - γ := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = (κ + δ) * (α + γ) / α := ⟨_, rfl⟩
  have hpα : p * α = (κ + δ) * (α + γ) := by rw [hp]; field_simp
  have hkp : k < p := by
    rw [hp, lt_div_iff₀ hα, hk]
    nlinarith [mul_pos hα hγ, mul_pos hδ hα, mul_pos hδ hγ, mul_pos hκ0 hγ]
  obtain ⟨w, hw⟩ : ∃ w, w = (k + p) / 2 := ⟨_, rfl⟩
  have hw0 : 0 < w := by linarith
  have hkw : k < w := by linarith
  have hwp : w < p := by linarith
  obtain ⟨c₀, hc₀, hq⟩ := exists_quad_lower (a := 2 * α * (κ + δ)) (b := 2 * α * (k + w))
    (c := 2 * w * (α + γ)) (by positivity) (by positivity) (by
      have h1 : (k + w) ^ 2 < 4 * (w * p) := by nlinarith
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 4 * α ^ 2)
      have h3 : 4 * α ^ 2 * (4 * (w * p)) = 16 * α * w * (p * α) := by ring
      rw [h3, hpα] at h2
      linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = α + w := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  refine ⟨α, hα, w, hw0, c₀ / (2 * u), by positivity,
    2 * ((α * (ν - κ)) ^ 2 + (w * α) ^ 2) / c₀, by positivity, fun xh zh yh => ?_⟩
  have h1 := hq zh yh
  have h2 : 2 * (α * (ν - κ)) * (zh * xh) ≤ c₀ / 2 * zh ^ 2 + 2 * (α * (ν - κ)) ^ 2 / c₀ * xh ^ 2 := by
    have : c₀ / 2 * zh ^ 2 + 2 * (α * (ν - κ)) ^ 2 / c₀ * xh ^ 2 - 2 * (α * (ν - κ)) * (zh * xh)
        = (c₀ * zh - 2 * (α * (ν - κ)) * xh) ^ 2 / (2 * c₀) := by field_simp; ring
    have h3 : 0 ≤ (c₀ * zh - 2 * (α * (ν - κ)) * xh) ^ 2 / (2 * c₀) := by positivity
    linarith
  have h3 : -(2 * (w * α)) * (yh * xh) ≤ c₀ / 2 * yh ^ 2 + 2 * (w * α) ^ 2 / c₀ * xh ^ 2 := by
    have : c₀ / 2 * yh ^ 2 + 2 * (w * α) ^ 2 / c₀ * xh ^ 2 - -(2 * (w * α)) * (yh * xh)
        = (c₀ * yh + 2 * (w * α) * xh) ^ 2 / (2 * c₀) := by field_simp; ring
    have h3 : 0 ≤ (c₀ * yh + 2 * (w * α) * xh) ^ 2 / (2 * c₀) := by positivity
    linarith
  have h4 : c₀ / (2 * u) * (α * zh ^ 2 + w * yh ^ 2) ≤ c₀ / 2 * (zh ^ 2 + yh ^ 2) := by
    have h5 : α * zh ^ 2 + w * yh ^ 2 ≤ u * (zh ^ 2 + yh ^ 2) := by
      have := mul_nonneg hw0.le (sq_nonneg zh)
      have := mul_nonneg hα.le (sq_nonneg yh)
      rw [hu]; linarith
    calc c₀ / (2 * u) * (α * zh ^ 2 + w * yh ^ 2) ≤ c₀ / (2 * u) * (u * (zh ^ 2 + yh ^ 2)) := by
          gcongr
      _ = _ := by field_simp
  have h5 : 2 * ((α * (ν - κ)) ^ 2 + (w * α) ^ 2) / c₀ * xh ^ 2
      = 2 * (α * (ν - κ)) ^ 2 / c₀ * xh ^ 2 + 2 * (w * α) ^ 2 / c₀ * xh ^ 2 := by ring
  rw [h5]
  have h6 : γ - κ = -k := by linarith
  rw [h6]
  linarith

end

end SIRS.VaccinatedStages
