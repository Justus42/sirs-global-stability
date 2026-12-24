module

public import SIRS.FatalNetwork.FastRecovery.LongRates

@[expose] public section

/-!
# Longer immunity: averages over the past

The city forgets with three rates. `av₁` is the average of `x / X` with the rate `l₁`, written as a function of the state.
`av l` is the average with the rate `l`, written with an additional variable, because it is not a function of the state
if `l = δ + dZ + ν`. `err` is the difference between the two descriptions. It decays.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

variable (C : City)

/-- The part of the state that belongs to the rate `l`. -/
noncomputable def phi (l : ℝ) (q : Pt) : ℝ :=
  ((C.δ + C.dZ - l) * (q.1 - C.X + (q.2.1 - C.A)) + C.γ * C.δ * (q.2.2.1 - C.Y) / (C.γ + C.dY - l)
    + C.δ * (q.2.2.2.1 - C.Z)) / C.X

/-- The average with the smallest rate. -/
noncomputable def av₁ (l₁ : ℝ) (q : Pt) : ℝ := 1 + C.phi l₁ q / (C.δ + C.dZ + C.ν - l₁)

/-- The average with the rate `l`, where `t` is an additional variable. -/
noncomputable def av (l t : ℝ) : ℝ := (l * t + C.μ) / (l + C.μ)

/-- The error of the additional variable `t`. -/
noncomputable def err (l t : ℝ) (q : Pt) : ℝ := C.phi l q - (C.δ + C.dZ + C.ν - l) * (C.av l t - 1)

/-- The infected people without the equilibrium, as they appear in the differences of two averages. -/
noncomputable def ill (n : ℝ) (q : Pt) : ℝ :=
  (q.2.1 - C.A) / C.X + (n - (C.γ + C.dY)) * (q.2.2.1 - C.Y) / (C.α * C.X)

variable {C}

theorem continuous_phi (l : ℝ) : Continuous (C.phi l) := by unfold phi; fun_prop

theorem continuous_av₁ (l₁ : ℝ) : Continuous (C.av₁ l₁) := by
  have := continuous_phi (C := C) l₁
  unfold av₁; fun_prop

theorem continuous_av (l : ℝ) : Continuous (C.av l) := by unfold av; fun_prop

theorem phi_rest (l : ℝ) : C.phi l C.rest = 0 := by simp [phi, rest]

theorem av₁_rest (l₁ : ℝ) : C.av₁ l₁ C.rest = 1 := by simp [av₁, phi_rest]

theorem av_one {l : ℝ} (h : l + C.μ ≠ 0) : C.av l 1 = 1 := by rw [av, mul_one, div_self h]

theorem err_rest {l : ℝ} (h : l + C.μ ≠ 0) : C.err l 1 C.rest = 0 := by rw [err, phi_rest, av_one h]; ring

/-- The derivative of the average with an additional variable. -/
theorem av_deriv {l s t : ℝ} {τ : ℝ → ℝ} {S : Set ℝ} (h : l + C.μ ≠ 0)
    (hτ : HasDerivWithinAt τ ((l + C.μ) * (s - τ t)) S t) :
    HasDerivWithinAt (fun u => C.av l (τ u)) (l * (s - C.av l (τ t)) + C.μ * (1 - C.av l (τ t))) S t := by
  refine (((hτ.const_mul l).add_const C.μ).div_const (l + C.μ)).congr_deriv ?_
  unfold av; field_simp; ring

namespace Ok

variable (h : C.Ok) {l₁ l₂ l₃ : ℝ} {p₁ p₂ : ℝ} {q : ℝ → Pt} {j t : ℝ}

include h

/-- The derivative of `phi`. -/
theorem phi_deriv {l : ℝ} (hν : C.ν = 0 ∨ C.dZ = 0) (hP : C.γ + C.dY - l ≠ 0)
    (hl : (C.δ + C.dZ - l) * (C.α + C.κ + C.dA - l) * (C.γ + C.dY - l)
      - C.δ * (C.κ * (C.γ + C.dY - l) + C.α * C.γ) = 0) (hq : C.Moves p₁ p₂ q j t) :
    HasDerivWithinAt (fun u => C.phi l (q u))
      (-((l + C.μ) * C.phi l (q t)) + l * (C.δ + C.dZ + C.ν - l) * ((q t).1 / C.X - 1)) (Iic t) t := by
  refine (((((hq.x.sub_const C.X).add (hq.a.sub_const C.A)).const_mul (C.δ + C.dZ - l)).add
    (((hq.y.sub_const C.Y).const_mul (C.γ * C.δ)).div_const (C.γ + C.dY - l))).add
      ((hq.z.sub_const C.Z).const_mul C.δ)).div_const C.X |>.congr_deriv ?_
  have hX := h.X_pos.ne'
  have e1 := h.eqX
  have e2 := h.eqA
  have e3 := h.eqY
  have e4 := h.eqZ
  have e5 : C.ν * C.dZ = 0 := by rcases hν with h1 | h1 <;> rw [h1] <;> ring
  unfold phi
  obtain ⟨D, hD⟩ : ∃ D, D = C.γ + C.dY - l := ⟨_, rfl⟩
  rw [← hD] at hl hP ⊢
  have e6 : C.dY = D + l - C.γ := by linarith
  rw [e6] at e3 ⊢
  generalize (q t).1 = x
  generalize (q t).2.1 = a
  generalize (q t).2.2.1 = y
  generalize (q t).2.2.2.1 = z
  field_simp
  linear_combination (C.A - a) * hl + D * (C.δ + C.dZ - l) * e1 + D * (C.δ + C.dZ - l) * e2 + C.δ * D * e4
    + C.δ * C.γ * e3 + D * (C.X - x) * e5

variable (hl : C.Rates l₁ l₂ l₃) (hν : C.ν = 0 ∨ C.dZ = 0)

include hl

omit h in
theorem _root_.SIRS.FatalNetwork.City.Rates.poly₁ : (C.δ + C.dZ - l₁) * (C.α + C.κ + C.dA - l₁) * (C.γ + C.dY - l₁)
      - C.δ * (C.κ * (C.γ + C.dY - l₁) + C.α * C.γ) = 0 := by rw [hl.poly]; ring

omit h in
theorem _root_.SIRS.FatalNetwork.City.Rates.poly₂ : (C.δ + C.dZ - l₂) * (C.α + C.κ + C.dA - l₂) * (C.γ + C.dY - l₂)
      - C.δ * (C.κ * (C.γ + C.dY - l₂) + C.α * C.γ) = 0 := by rw [hl.poly]; ring

omit h in
theorem _root_.SIRS.FatalNetwork.City.Rates.poly₃ : (C.δ + C.dZ - l₃) * (C.α + C.κ + C.dA - l₃) * (C.γ + C.dY - l₃)
      - C.δ * (C.κ * (C.γ + C.dY - l₃) + C.α * C.γ) = 0 := by rw [hl.poly]; ring

theorem E_pos : 0 < C.δ + C.dZ + C.ν - l₁ := by linarith [hl.lt_H, h.ν_nonneg]

include hν

/-- The derivative of `av₁`. -/
theorem av₁_deriv (hq : C.Moves p₁ p₂ q j t) : HasDerivWithinAt (fun u => C.av₁ l₁ (q u))
    (l₁ * ((q t).1 / C.X - C.av₁ l₁ (q t)) + C.μ * (1 - C.av₁ l₁ (q t))) (Iic t) t := by
  have h1 := (h.E_pos hl).ne'
  refine (((h.phi_deriv hν (sub_pos.2 hl.lt_P).ne' hl.poly₁ hq).div_const _).const_add 1).congr_deriv ?_
  unfold av₁; field_simp; ring

omit hl in
/-- The error decays. -/
theorem err_deriv {l : ℝ} (hP : C.γ + C.dY - l ≠ 0) (hlμ : l + C.μ ≠ 0)
    (hl : (C.δ + C.dZ - l) * (C.α + C.κ + C.dA - l) * (C.γ + C.dY - l)
      - C.δ * (C.κ * (C.γ + C.dY - l) + C.α * C.γ) = 0) (hq : C.Moves p₁ p₂ q j t) {τ : ℝ → ℝ}
    (hτ : HasDerivWithinAt τ ((l + C.μ) * ((q t).1 / C.X - τ t)) (Iic t) t) :
    HasDerivWithinAt (fun u => C.err l (τ u) (q u)) (-((l + C.μ) * C.err l (τ t) (q t))) (Iic t) t := by
  refine ((h.phi_deriv hν hP hl hq).sub (((av_deriv hlμ hτ).sub_const 1).const_mul _)).congr_deriv ?_
  unfold err; ring

omit hν in
/-- The difference of two parts. Here `l` is `l₂` or `l₃`, and `n` is the other one. -/
theorem phi_sub {l n : ℝ} (hP : C.γ + C.dY - l ≠ 0) (hprod : (C.γ + C.dY - l₁) * (l - (C.γ + C.dY)) * (n - (C.γ + C.dY))
      = C.δ * (C.α * C.γ)) (p : Pt) :
    C.phi l₁ p - C.phi l p = (l - l₁) * ((p.1 / C.X - 1) + C.ill n p) := by
  have hX := h.X_pos.ne'
  have hα := h.α_pos.ne'
  have h1 := (sub_pos.2 hl.lt_P).ne'
  unfold phi ill
  field_simp
  linear_combination (l - l₁) * (p.2.2.1 - C.Y) * hprod

/-- The derivative of the difference of two averages. -/
theorem gap_deriv {l n : ℝ} (hP : C.γ + C.dY - l ≠ 0) (hlμ : l + C.μ ≠ 0)
    (hprod : (C.γ + C.dY - l₁) * (l - (C.γ + C.dY)) * (n - (C.γ + C.dY)) = C.δ * (C.α * C.γ))
    (hq : C.Moves p₁ p₂ q j t) {τ : ℝ → ℝ} (hτ : HasDerivWithinAt τ ((l + C.μ) * ((q t).1 / C.X - τ t)) (Iic t) t) :
    HasDerivWithinAt (fun u => C.av₁ l₁ (q u) - C.av l (τ u))
      (-((C.μ + (C.δ + C.dZ + C.ν)) * (C.av₁ l₁ (q t) - C.av l (τ t))) + ((l - l₁) * C.ill n (q t)
        + C.err l (τ t) (q t))) (Iic t) t := by
  refine ((h.av₁_deriv hl hν hq).sub (av_deriv hlμ hτ)).congr_deriv ?_
  have h1 := h.phi_sub hl hP hprod (q t)
  have h2 : C.phi l₁ (q t) = (C.δ + C.dZ + C.ν - l₁) * (C.av₁ l₁ (q t) - 1) := by
    have := (h.E_pos hl).ne'
    unfold av₁; field_simp; ring
  unfold err
  linear_combination h1 - h2

/-- The derivative of the difference of `av₁` and `x / X`. -/
theorem head_deriv (hq : C.Moves p₁ p₂ q j t) : HasDerivWithinAt (fun u => C.av₁ l₁ (q u) - (q u).1 / C.X)
      (-((C.μ + (C.δ + C.dZ + C.ν)) * (C.av₁ l₁ (q t) - (q t).1 / C.X)) + ((C.δ + C.dZ - l₁) * ((q t).2.1 - C.A) / C.X
        + C.γ * C.δ * ((q t).2.2.1 - C.Y) / ((C.γ + C.dY - l₁) * C.X) + (j - C.J) / C.X)) (Iic t) t := by
  refine ((h.av₁_deriv hl hν hq).sub (hq.x.div_const C.X)).congr_deriv ?_
  have h2 : C.phi l₁ (q t) = (C.δ + C.dZ + C.ν - l₁) * (C.av₁ l₁ (q t) - 1) := by
    have := (h.E_pos hl).ne'
    unfold av₁; field_simp; ring
  have h3 : C.phi l₁ (q t) = (C.δ + C.dZ - l₁) * ((q t).1 / C.X - 1) + (C.δ + C.dZ - l₁) * ((q t).2.1 - C.A) / C.X
      + C.γ * C.δ * ((q t).2.2.1 - C.Y) / ((C.γ + C.dY - l₁) * C.X) + C.δ * ((q t).2.2.2.1 - C.Z) / C.X := by
    have hX := h.X_pos.ne'
    have h1 := (sub_pos.2 hl.lt_P).ne'
    unfold phi; field_simp
  have h4 : (C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1 - C.ν * (q t).1 - j) / C.X
      = C.δ * ((q t).2.2.2.1 - C.Z) / C.X - (C.μ + C.ν) * ((q t).1 / C.X - 1) - (j - C.J) / C.X := by
    have hX := h.X_pos.ne'
    have e1 := h.eqX
    field_simp
    linear_combination e1
  rw [h4]
  linear_combination h3 - h2

omit h hν in
/-- The immune are a sum of the three parts. -/
theorem _root_.SIRS.FatalNetwork.City.Rates.immune_eq (p : Pt) : C.δ * (p.2.2.2.1 - C.Z) / C.X = C.weight l₁ l₂ l₃ * C.phi l₁ p
    + C.weight l₂ l₁ l₃ * C.phi l₂ p + C.weight l₃ l₁ l₂ * C.phi l₃ p := by
  have h1 := hl.weight_sum
  have h2 := hl.weight_sum_H
  have h3 := hl.weight_sum_P
  unfold phi
  linear_combination -(C.δ * (p.2.2.2.1 - C.Z) / C.X) * h1 - (p.1 - C.X + (p.2.1 - C.A)) / C.X * h2
    - C.γ * C.δ * (p.2.2.1 - C.Y) / C.X * h3

end Ok

end SIRS.FatalNetwork.City
