module

public import SIRS.FatalNetwork.FastRecovery.Potential
public import SIRS.FatalNetwork.FastRecovery.Tools

@[expose] public section

/-!
# Very short immunity, no vaccination: the averages

`σ = (x + a) / X` does not see the new infections. `past n` is the average of `σ` over the past with the rate `n`, for
the two rates with `RootS`. It is an affine function of the state. `infected_eq` expresses the infected by `σ` and its
averages.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

/-- The rates of the two averages. -/
def RootS (C : City) (n : ℝ) : Prop :=
  (C.α + C.κ + C.dA) * (C.γ + C.dY - n) * (C.δ + C.dZ - n) = C.δ * (C.κ * (C.γ + C.dY - n) + C.α * C.γ)

/-- Susceptible people and people in the first stage. -/
noncomputable def sig (C : City) (q : Pt) : ℝ := (q.1 + q.2.1) / C.X

/-- The average of `sig` over the past. -/
noncomputable def past (C : City) (n : ℝ) (q : Pt) : ℝ :=
  C.sig q + (C.δ * (q.2.2.2.1 - C.Z) + C.δ * C.γ * (q.2.2.1 - C.Y) / (C.γ + C.dY - n)) / ((C.δ + C.dZ - n) * C.X)

/-- The two weights. -/
noncomputable def wt (C : City) (n n' : ℝ) : ℝ := (C.γ + C.dY - n) / (n' - n)

variable {C : City}

theorem continuous_sig : Continuous C.sig := by unfold sig; fun_prop

theorem continuous_past (n : ℝ) : Continuous (C.past n) := by unfold past sig; fun_prop

theorem past_rest (n : ℝ) : C.past n C.rest = C.sig C.rest := by simp [past, rest]

namespace Ok

variable (h : C.Ok)

include h

theorem exists_roots (hγ : 0 < C.γ) (hδ : 0 < C.δ) (hd : ¬C.NoDeaths)
    (hI : C.α * C.γ < C.κ * (C.δ + C.dZ - (C.γ + C.dY))) :
    ∃ n₁ n₂, 0 < n₁ ∧ n₁ < C.γ + C.dY ∧ C.γ + C.dY < n₂ ∧ n₂ < C.δ + C.dZ ∧ C.RootS n₁ ∧ C.RootS n₂ := by
  obtain ⟨P, hP⟩ : ∃ P, P = C.γ + C.dY := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = C.δ + C.dZ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = C.α + C.κ + C.dA := ⟨_, rfl⟩
  have hα := h.α_pos
  have hκ := h.κ_nonneg
  have hA := h.dA_nonneg
  have hY := h.dY_nonneg
  have hZ := h.dZ_nonneg
  have hP0 : 0 < P := by linarith
  have hαγ := mul_pos hα hγ
  have hPE : P < E := by
    rw [← hP, ← hE] at hI
    by_contra! h1
    nlinarith
  let f : ℝ → ℝ := fun n => R * (P - n) * (E - n) - C.δ * (C.κ * (P - n) + C.α * C.γ)
  have hf : Continuous f := by fun_prop
  have f0 : 0 < f 0 := by
    have e : f 0 = R * P * C.dZ + C.δ * (C.α * C.dY + C.dA * P) := by
      change R * (P - 0) * (E - 0) - C.δ * (C.κ * (P - 0) + C.α * C.γ) = _
      rw [hE, hR, hP]; ring
    have hR0 : 0 < R := by linarith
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
    have e : f P = -(C.δ * (C.α * C.γ)) := by
      change R * (P - P) * (E - P) - C.δ * (C.κ * (P - P) + C.α * C.γ) = _
      ring
    rw [e]; linarith [mul_pos hδ hαγ]
  have fE : 0 < f E := by
    have e : f E = C.δ * (C.κ * (E - P) - C.α * C.γ) := by
      change R * (P - E) * (E - E) - C.δ * (C.κ * (P - E) + C.α * C.γ) = _
      ring
    rw [e]; exact mul_pos hδ (by rw [← hP, ← hE] at hI; linarith)
  obtain ⟨n₁, h1, h2⟩ := intermediate_value_Ioo' hP0.le hf.continuousOn ⟨fP, f0⟩
  obtain ⟨n₂, h3, h4⟩ := intermediate_value_Ioo hPE.le hf.continuousOn ⟨fP, fE⟩
  refine ⟨n₁, n₂, h1.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hP]; exact h1.2
  · rw [← hP]; exact h3.1
  · rw [← hE]; exact h3.2
  · rw [RootS, ← hP, ← hE, ← hR]; exact sub_eq_zero.1 h2
  · rw [RootS, ← hP, ← hE, ← hR]; exact sub_eq_zero.1 h4

/-- The derivative of `sig`. -/
theorem sig_deriv (hν : C.ν = 0) {p₁ p₂ : ℝ} {q : ℝ → Pt} {j t : ℝ} (hq : C.Moves p₁ p₂ q j t) :
    HasDerivWithinAt (fun s => C.sig (q s)) (C.J / C.X * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J
      - (q t).2.1 / C.A)) (Iic t) t := by
  refine ((hq.x.add hq.a).div_const C.X).congr_deriv ?_
  have hX := h.X_pos.ne'
  have hA := h.A_pos.ne'
  have hJ := h.J_pos.ne'
  have e : C.J / C.X * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - (q t).2.1 / C.A)
      = (C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1 - C.J / C.A * (q t).2.1) / C.X := by field_simp
  have e2 : C.J / C.A = C.α + C.κ + C.μ + C.dA := by rw [div_eq_iff hA]; exact h.eqA
  rw [e, e2, hν]; ring

/-- `past n` is an average over the past. -/
theorem past_deriv (hν : C.ν = 0) {n : ℝ} (hn : C.RootS n) (h1 : C.γ + C.dY - n ≠ 0) (h2 : C.δ + C.dZ - n ≠ 0)
    {p₁ p₂ : ℝ} {q : ℝ → Pt} {j t : ℝ} (hq : C.Moves p₁ p₂ q j t) :
    HasDerivWithinAt (fun s => C.past n (q s)) (n * (C.sig (q t) - C.past n (q t))
      + C.μ * (C.sig C.rest - C.past n (q t))) (Iic t) t := by
  refine (((hq.x.add hq.a).div_const C.X).add ((((hq.z.sub_const C.Z).const_mul C.δ).add
    (((hq.y.sub_const C.Y).const_mul (C.δ * C.γ)).div_const (C.γ + C.dY - n))).div_const
      ((C.δ + C.dZ - n) * C.X))).congr_deriv ?_
  have hX := h.X_pos.ne'
  have e1 := h.eqX
  have e2 := h.eqA
  have e3 := h.eqY
  have e4 := h.eqZ
  unfold RootS at hn
  rw [hν] at e1 e4
  simp only [past, sig, rest, hν]
  obtain ⟨D, hD⟩ : ∃ D, D = C.γ + C.dY - n := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = C.δ + C.dZ - n := ⟨_, rfl⟩
  rw [← hD, ← hF] at hn ⊢
  rw [← hD] at h1
  rw [← hF] at h2
  have e5 : C.dY = D + n - C.γ := by linarith
  have e6 : C.dZ = F + n - C.δ := by linarith
  rw [e5] at e3
  rw [e6] at e4
  rw [e5, e6]
  generalize (q t).1 = x
  generalize (q t).2.1 = a
  generalize (q t).2.2.1 = y
  generalize (q t).2.2.2.1 = z
  field_simp
  linear_combination (C.A - a) * hn + D * F * e1 + D * F * e2 + C.δ * D * e4 + C.δ * C.γ * e3

/-- The infected people in terms of the averages. -/
theorem infected_eq (hν : C.ν = 0) {n₁ n₂ : ℝ} (h1 : C.γ + C.dY - n₁ ≠ 0) (h2 : C.δ + C.dZ - n₁ ≠ 0)
    (h3 : C.γ + C.dY - n₂ ≠ 0) (h4 : C.δ + C.dZ - n₂ ≠ 0) (h5 : n₂ - n₁ ≠ 0) (q : Pt) :
    -(C.J / C.X * ((C.μ * (1 - q.1) + C.δ * q.2.2.2.1) / C.J - q.2.1 / C.A)) + C.μ * (C.sig C.rest - C.sig q)
      + (C.wt n₁ n₂ * (C.δ + C.dZ - n₁) * (C.past n₁ q - C.sig q)
        + C.wt n₂ n₁ * (C.δ + C.dZ - n₂) * (C.past n₂ q - C.sig q))
      = (C.α + C.κ + C.dA) * C.A / C.X * (q.2.1 / C.A - 1) := by
  have hX := h.X_pos.ne'
  have hA := h.A_pos.ne'
  have hJ := h.J_pos.ne'
  have e1 := h.eqX
  have e2 := h.eqA
  rw [hν] at e1
  have h6 : n₁ - n₂ ≠ 0 := fun h => h5 (by linarith)
  have e3 : C.wt n₁ n₂ * (C.δ + C.dZ - n₁) * (C.past n₁ q - C.sig q)
        + C.wt n₂ n₁ * (C.δ + C.dZ - n₂) * (C.past n₂ q - C.sig q) = C.δ * (q.2.2.2.1 - C.Z) / C.X := by
    have a1 : C.wt n₁ n₂ * (C.δ + C.dZ - n₁) * (C.past n₁ q - C.sig q) = (C.δ * (q.2.2.2.1 - C.Z)
        * (C.γ + C.dY - n₁) + C.δ * C.γ * (q.2.2.1 - C.Y)) / ((n₂ - n₁) * C.X) := by
      unfold wt past; field_simp; ring
    have a2 : C.wt n₂ n₁ * (C.δ + C.dZ - n₂) * (C.past n₂ q - C.sig q) = -((C.δ * (q.2.2.2.1 - C.Z)
        * (C.γ + C.dY - n₂) + C.δ * C.γ * (q.2.2.1 - C.Y)) / ((n₂ - n₁) * C.X)) := by
      unfold wt past
      rw [show n₁ - n₂ = -(n₂ - n₁) by ring]
      field_simp; ring
    rw [a1, a2]; field_simp; ring
  have e4 : C.J / C.X * ((C.μ * (1 - q.1) + C.δ * q.2.2.2.1) / C.J - q.2.1 / C.A)
      = (C.μ * (1 - q.1) + C.δ * q.2.2.2.1 - (C.α + C.κ + C.μ + C.dA) * q.2.1) / C.X := by
    have e2 : C.J / C.A = C.α + C.κ + C.μ + C.dA := by rw [div_eq_iff hA]; exact h.eqA
    rw [← e2]; field_simp
  rw [e3, e4]
  simp only [sig, rest]
  field_simp
  linear_combination -e1 - e2

end Ok

end SIRS.FatalNetwork.City
