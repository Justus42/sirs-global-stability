module

public import SIRS.FatalNetwork.City
public import SIRS.FatalNetwork.CityUnits

@[expose] public section

/-!
# All deaths in one number

Section 3 of the hand proof. `ρ`, `φy` and `φ` are the probabilities to become susceptible again, starting as an
immune person, in the second and in the first infectious stage, if deaths without the disease are not counted.
The state `(x, a, y, z)` is replaced by `(φ * x, φ * a, φy * y, ρ * z)`. In these variables the city looks like one
without deaths, except that its size changes, and all deaths from the disease are contained in `ψ = 1 - φ`.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

/-- The weights of a city that satisfies (B). -/
structure Weights (C : City) (ρ φy φ M Γ : ℝ) : Prop where
  ρ_pos : 0 < ρ
  φy_pos : 0 < φy
  φ_pos : 0 < φ
  φ_lt : φ < 1
  M_pos : 0 < M
  Γ_pos : 0 < Γ
  hρ : ρ * (C.δ + C.dZ) = C.δ
  hν : ρ * C.ν = C.ν
  hφy : φy * (C.γ + C.dY) = ρ * C.γ
  hφ : φ * (C.α + C.κ + C.dA) = ρ * C.κ + C.α * φy
  hM : M = φ * C.A + φy * C.Y
  hΓ : Γ * M = φ * C.J

variable {C : City}

theorem Ok.exists_weights (h : C.Ok) (hB : C.CondB) (hδ : 0 < C.δ) (hd : ¬C.NoDeaths) :
    ∃ ρ φy φ M Γ, C.Weights ρ φy φ M Γ := by
  obtain ⟨hγ, -, hν⟩ := hB
  have hα := h.α_pos
  have hκ := h.κ_nonneg
  have ha := h.dA_nonneg
  have hy := h.dY_nonneg
  have hz := h.dZ_nonneg
  have hA := h.A_pos
  have hY := h.Y_pos
  have hJ := h.J_pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = C.δ / (C.δ + C.dZ) := ⟨_, rfl⟩
  obtain ⟨φy, hφy⟩ : ∃ φy, φy = ρ * C.γ / (C.γ + C.dY) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (ρ * C.κ + C.α * φy) / (C.α + C.κ + C.dA) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hφy0 : 0 < φy := by rw [hφy]; positivity
  have hφ0 : 0 < φ := by rw [hφ]; positivity
  have eρ : ρ * (C.δ + C.dZ) = C.δ := by rw [hρ]; field_simp
  have eφy : φy * (C.γ + C.dY) = ρ * C.γ := by rw [hφy]; field_simp
  have eφ : φ * (C.α + C.κ + C.dA) = ρ * C.κ + C.α * φy := by rw [hφ]; field_simp
  have hM0 : 0 < φ * C.A + φy * C.Y := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; linarith
  have hφy1 : φy ≤ ρ := by
    rw [hφy, div_le_iff₀ (by positivity)]
    have := mul_nonneg hρ0.le hy
    linarith
  refine ⟨ρ, φy, φ, _, φ * C.J / (φ * C.A + φy * C.Y), hρ0, hφy0, hφ0, ?_, hM0, by positivity, eρ, ?_, eφy, eφ,
    rfl, by field_simp⟩
  · -- somebody dies
    rw [hφ, div_lt_one (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hρ1 hκ
    have h2 := mul_le_mul_of_nonneg_left (hφy1.trans hρ1) hα.le
    by_contra! hc
    have h3 : C.dA = 0 := by linarith
    have h4 : φy = 1 := by
      have : C.α * φy = C.α * 1 := by linarith
      exact mul_left_cancel₀ hα.ne' this
    have h5 : ρ = 1 := by linarith
    rw [h4, h5] at eφy
    rw [h5] at eρ
    exact hd ⟨h3, by linarith, by linarith⟩
  · rcases hν with h1 | h1
    · rw [h1, mul_zero]
    · have : ρ = 1 := by rw [hρ, h1, add_zero, div_self hδ.ne']
      rw [this, one_mul]

namespace Weights

variable {ρ φy φ M Γ : ℝ} (w : C.Weights ρ φy φ M Γ) (h : C.Ok)

include w h

/-- The equation for the immune at the equilibrium. -/
theorem rest_z : C.δ * C.Z + C.μ * (ρ * C.Z) = φ * C.J - C.μ * M + C.ν * C.X := by
  linear_combination -ρ * h.eqZ - C.Z * w.hρ + C.X * w.hν - φ * h.eqA - C.A * w.hφ + C.μ * w.hM
    - φy * h.eqY - C.Y * w.hφy

/-- The equation for the size at the equilibrium. -/
theorem rest_size : C.μ * (1 - C.X) = C.μ * (M + ρ * C.Z) + (1 - φ) * C.J := by
  linear_combination h.eqX - w.rest_z h

/-- The numbers of the city in the units of `CityUnits`. -/
theorem units (hB : C.CondB) (hδ : 0 < C.δ) :
    CityUnits (φ * C.A / M) ((ρ * C.κ / φ + C.μ) / Γ) ((C.γ + C.dY + C.μ) / Γ) (φ * C.X / M)
      (C.ν * C.X / (φ * C.J)) (ρ * C.Z / M) ((C.δ + C.dZ) / Γ) (C.μ / Γ) (1 - φ) := by
  have hρ := w.ρ_pos
  have hφy := w.φy_pos
  have hφ := w.φ_pos
  have hM := w.M_pos
  have hΓ := w.Γ_pos
  have hA := h.A_pos
  have hY := h.Y_pos
  have hX := h.X_pos
  have hJ := h.J_pos
  have hκ := h.κ_nonneg
  have hμ := h.μ_nonneg
  have hν := h.ν_nonneg
  have hdZ := h.dZ_nonneg
  have hdY := h.dY_nonneg
  have hα := h.α_pos
  have e1 : 1 - φ * C.A / M = φy * C.Y / M := by
    rw [eq_div_iff hM.ne', sub_mul, div_mul_cancel₀ _ hM.ne']; linear_combination w.hM
  have hflow : (ρ * C.κ / φ + C.μ) * (φ * C.A) + (C.γ + C.dY + C.μ) * (φy * C.Y) = Γ * M := by
    have : (ρ * C.κ / φ + C.μ) * (φ * C.A) = ρ * C.κ * C.A + C.μ * (φ * C.A) := by field_simp
    rw [this, w.hΓ]
    linear_combination (-φ) * h.eqA - C.A * w.hφ - φy * h.eqY
  -- (B) says that recovery is not faster in the first stage
  have hκγ : ρ * C.κ / φ + C.μ ≤ C.γ + C.dY + C.μ := by
    have h1 : ρ * C.κ ≤ (C.γ + C.dY) * φ := by
      have h2 := hB.2.1
      have h3 : 0 < C.α + C.κ + C.dA := by have := h.dA_nonneg; positivity
      refine le_of_mul_le_mul_right ?_ h3
      have h4 : (C.γ + C.dY) * φ * (C.α + C.κ + C.dA) = ρ * (C.κ * (C.γ + C.dY) + C.α * C.γ) := by
        linear_combination (C.γ + C.dY) * w.hφ + C.α * w.hφy
      rw [h4]
      have := mul_le_mul_of_nonneg_left h2 hρ.le
      linarith
    have : ρ * C.κ / φ ≤ C.γ + C.dY := by rw [div_le_iff₀ hφ]; linarith
    linarith
  have hsum : φ * C.A + φy * C.Y = M := w.hM.symm
  have hκΓ : ρ * C.κ / φ + C.μ ≤ Γ := by
    refine le_of_mul_le_mul_right ?_ hM
    have := mul_le_mul_of_nonneg_right hκγ (by positivity : 0 ≤ φy * C.Y)
    rw [← hflow, ← hsum]; linarith
  have hμΓ : C.μ < Γ := by
    refine lt_of_mul_lt_mul_right ?_ hM.le
    have h1 : 0 < (C.γ + C.dY) * (φy * C.Y) := by have := hB.1; positivity
    have h2 : 0 ≤ ρ * C.κ / φ * (φ * C.A) := by positivity
    rw [← hflow, ← hsum]; linarith
  have hZ : 0 < C.Z := by
    have h1 : 0 < (C.δ + C.μ + C.dZ) * C.Z := by rw [← h.eqZ]; have := hB.1; positivity
    exact pos_of_mul_pos_right h1 (by positivity)
  refine ⟨⟨by positivity, ?_, by positivity, (div_le_one hΓ).2 hκΓ, ?_⟩, by positivity, by positivity,
    by positivity, by positivity, by positivity, (div_lt_one hΓ).2 hμΓ, ?_, by linarith [w.φ_lt], by linarith, ?_⟩
  · have : 0 < φy * C.Y / M := by positivity
    linarith
  · rw [e1]
    have e2 : (ρ * C.κ / φ + C.μ) / Γ * (φ * C.A / M) + (C.γ + C.dY + C.μ) / Γ * (φy * C.Y / M)
        = ((ρ * C.κ / φ + C.μ) * (φ * C.A) + (C.γ + C.dY + C.μ) * (φy * C.Y)) / (Γ * M) := by ring
    rw [e2, hflow, div_self (by positivity)]
  · exact div_le_div_of_nonneg_right (by have : 0 ≤ ρ * C.κ / φ := by positivity
                                         linarith) hΓ.le
  · have h1 : C.ν * C.X / (φ * C.J) = C.ν * C.X / (Γ * M) := by rw [w.hΓ]
    rw [h1]
    field_simp
    linear_combination C.Z * w.hρ + w.rest_z h - w.hΓ

/-- The weighted size, divided by the number of infected people at the equilibrium. -/
theorem size_eq {x a y z : ℝ} (hZ : C.Z ≠ 0) : (φ * x + φ * a + φy * y + ρ * z) / M
    = φ * C.A / M * (a / C.A) + (1 - φ * C.A / M) * (y / C.Y) + φ * C.X / M * (x / C.X)
      + ρ * C.Z / M * (z / C.Z) := by
  have hM := w.M_pos.ne'
  have hA := h.A_pos.ne'
  have hY := h.Y_pos.ne'
  have hX := h.X_pos.ne'
  have e1 : 1 - φ * C.A / M = φy * C.Y / M := by
    rw [eq_div_iff hM, sub_mul, div_mul_cancel₀ _ hM]; linear_combination w.hM
  rw [e1]; field_simp; ring

/-- Equation (2): the derivative of the weighted size. -/
theorem size_deriv {x a y z j : ℝ} (hZ : C.Z ≠ 0) :
    (φ * (C.μ * (1 - x) + C.δ * z - C.ν * x - j) + φ * (j - (C.α + C.κ + C.μ + C.dA) * a)
        + φy * (C.α * a - (C.γ + C.μ + C.dY) * y)
        + ρ * (C.κ * a + C.γ * y + C.ν * x - (C.δ + C.μ + C.dZ) * z)) / M
      = Γ * (-(C.μ / Γ * ((φ * x + φ * a + φy * y + ρ * z) / M
          - (1 + φ * C.X / M + ρ * C.Z / M)))
        - (1 - φ) * ((C.δ + C.dZ) / Γ * (ρ * C.Z / M) * (z / C.Z) - C.ν * C.X / (φ * C.J) * (x / C.X) - 1
          + C.μ / Γ * (1 + ρ * C.Z / M))) := by
  have hM := w.M_pos.ne'
  have hΓ := w.Γ_pos.ne'
  have hX := h.X_pos.ne'
  have h1 : C.ν * C.X / (φ * C.J) = C.ν * C.X / (Γ * M) := by rw [w.hΓ]
  rw [h1]
  field_simp
  linear_combination φ * w.rest_size h - a * w.hφ - y * w.hφy - z * φ * w.hρ + x * w.hν
    - (1 - φ) * w.hΓ

/-- The derivative of the immune. -/
theorem immune_deriv {x a y z : ℝ} (hZ : C.Z ≠ 0) :
    ρ * C.Z / M * ((C.κ * a + C.γ * y + C.ν * x - (C.δ + C.μ + C.dZ) * z) / C.Z)
      = Γ * ((ρ * C.κ / φ + C.μ) / Γ * (φ * C.A / M) * (a / C.A)
        + (C.γ + C.dY + C.μ) / Γ * (1 - φ * C.A / M) * (y / C.Y)
        + C.ν * C.X / (φ * C.J) * (x / C.X) - (C.δ + C.dZ) / Γ * (ρ * C.Z / M) * (z / C.Z)
        - C.μ / Γ * (φ * C.A / M * (a / C.A) + (1 - φ * C.A / M) * (y / C.Y)
          + ρ * C.Z / M * (z / C.Z))) := by
  have hM := w.M_pos.ne'
  have hΓ := w.Γ_pos.ne'
  have hφ := w.φ_pos.ne'
  have hX := h.X_pos.ne'
  have hA := h.A_pos.ne'
  have hY := h.Y_pos.ne'
  have e1 : 1 - φ * C.A / M = φy * C.Y / M := by
    rw [eq_div_iff hM, sub_mul, div_mul_cancel₀ _ hM]; linear_combination w.hM
  have h1 : C.ν * C.X / (φ * C.J) = C.ν * C.X / (Γ * M) := by rw [w.hΓ]
  rw [h1, e1]
  field_simp
  linear_combination x * w.hν - y * w.hφy

/-- The drift of the susceptible. -/
theorem drift_eq {x z : ℝ} (hZ : C.Z ≠ 0) : ((C.μ + C.ν) * (x - C.X) - C.δ * (z - C.Z)) / C.J
    = φ * (C.μ / Γ * (φ * C.X / M) * (x / C.X - 1) / (1 - (1 - φ))
      - ((C.δ + C.dZ) / Γ * (ρ * C.Z / M) * (z / C.Z) - C.ν * C.X / (φ * C.J) * (x / C.X) - 1
          + C.μ / Γ * (1 + ρ * C.Z / M))) := by
  have hφ := w.φ_pos.ne'
  have hX := h.X_pos.ne'
  have hJ := h.J_pos.ne'
  have hM := w.M_pos.ne'
  have hΓ := w.Γ_pos.ne'
  have e : ∀ r : ℝ, r / C.J = φ * (r / (Γ * M)) := fun r => by rw [w.hΓ]; field_simp
  have h1 : C.ν * C.X / (φ * C.J) = C.ν * C.X / (Γ * M) := by rw [w.hΓ]
  rw [e, h1, sub_sub_cancel]
  field_simp
  linear_combination z * w.hρ + w.rest_z h - w.hΓ

end Weights

end SIRS.FatalNetwork.City
