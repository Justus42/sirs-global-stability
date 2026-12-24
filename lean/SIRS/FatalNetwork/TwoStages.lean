module

public import SIRS.FatalNetwork.Scalar
public import SIRS.VaccinatedNetwork.Reserve

@[expose] public section

/-!
# The reserve of the two infectious stages

Section 4 of the hand proof. In the units used there the city has `as` people in the first stage and `1 - as`
people in the second one at the equilibrium, with the recovery rates `κ ≤ 1 ≤ γ`, `κ * as + γ * (1 - as) = 1`.
With `e = a / a*` and `v = y / y*` there are `N = as * e + (1 - as) * v` infected people. `loss_above` and
`loss_below` compare the recoveries `κ * as * e + γ * (1 - as) * v` with `N`. The difference is paid by
`VaccinatedNetwork.reserve`.
-/

open Real

namespace SIRS.FatalNetwork

open VaccinatedNetwork (reserve reserve_ge reserve_nonneg reserve_eq)

/-- `2 * log p ≤ p - 1 / p` for `p ≥ 1`. -/
theorem two_log_le {p : ℝ} (hp : 1 ≤ p) : 2 * log p ≤ p - 1 / p := by
  have h1 := Real.self_le_sinh_iff.2 (Real.log_nonneg hp)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith)] at h1
  rw [one_div]; linarith

/-- The units of the two stages. -/
structure Stages (as κ γ : ℝ) : Prop where
  as_pos : 0 < as
  as_lt : as < 1
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1
  flow : κ * as + γ * (1 - as) = 1

namespace Stages

variable {as κ γ : ℝ} (h : Stages as κ γ)

include h

theorem one_le_γ : 1 ≤ γ := by
  have h1 := h.as_lt
  have h2 := mul_nonneg h.as_pos.le (sub_nonneg.2 h.κ_le)
  have h3 : (1 - as) * 1 ≤ (1 - as) * γ := by linarith [h.flow]
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- The recovery rate of the first stage compared with the square root. -/
theorem sqrt_bound {Θ : ℝ} (h1 : Θ ≤ 1) (h2 : Θ ≤ γ * as) : √(1 - κ) ≤ γ - Θ := by
  obtain ⟨k, hk⟩ : ∃ k, k = √(1 - κ) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hk ▸ sqrt_nonneg _
  have hk2 : k ^ 2 = 1 - κ := by rw [hk, sq_sqrt (by linarith [h.κ_le])]
  have ha := h.as_lt
  have ha0 := h.as_pos
  have hf := h.flow
  rw [← hk]
  have hκ : κ = 1 - k ^ 2 := by linarith
  subst hκ
  rcases le_or_gt 1 (as * (1 + k)) with h3 | h3
  · refine le_trans ?_ (by linarith : γ - 1 ≤ γ - Θ)
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 ha)
    nlinarith [mul_nonneg hk0 (sub_nonneg.2 h3)]
  · refine le_trans ?_ (by linarith : γ - γ * as ≤ γ - Θ)
    have hk1 : k ≤ 1 := by nlinarith [h.κ_nonneg]
    nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 h3.le)]

/-- The threshold of the reserve. -/
theorem exists_eps {B : ℝ} (hB : 0 ≤ B) : ∃ ε, 0 < ε ∧ ε < 1 ∧
    ∀ G e v : ℝ, 0 ≤ G → 0 < e → 0 < v → G * (as * e + (1 - as) * v) ≤ B →
      -(G * (as * e + (1 - as) * v)) - hfun (1 + √(1 - κ) * (G * (as * e + (1 - as) * v)))
        ≤ -(G * (κ * as * e + γ * (1 - as) * v)) + reserve ε (γ * as * (e / v - 1)) := by
  have ha := h.as_lt
  have ha0 := h.as_pos
  have hf := h.flow
  have hγ := h.one_le_γ
  have hκ0 := h.κ_nonneg
  have hκ1 := h.κ_le
  obtain ⟨C, hC⟩ : ∃ C, C = B * (γ * as) / (1 - as) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = max B (exp C) := ⟨_, rfl⟩
  have hcB : B ≤ c₀ := hc₀ ▸ le_max_left _ _
  have hcC : exp C ≤ c₀ := hc₀ ▸ le_max_right _ _
  have hc0 : 0 < c₀ := (exp_pos C).trans_le hcC
  have hε : 0 < 1 / (1 + c₀) := by positivity
  have hε1 : 1 / (1 + c₀) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨1 / (1 + c₀), hε, hε1, fun G e v hG he hv hX => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = √(1 - κ) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hk ▸ sqrt_nonneg _
  have hk2 : k ^ 2 = 1 - κ := by rw [hk, sq_sqrt (by linarith)]
  have hk1 : k ≤ 1 := by nlinarith
  obtain ⟨X, hXd⟩ : ∃ X, X = G * (as * e + (1 - as) * v) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hXd]; have := sub_pos.2 ha; positivity
  rw [← hXd] at hX ⊢
  rw [← hk]
  have hh : 0 ≤ hfun (1 + k * X) := hfun_nonneg (by positivity)
  -- the difference
  have hdiff : G * (κ * as * e + γ * (1 - as) * v) = X - (1 - κ) * (G * (as * (e - v))) := by
    rw [hXd]; linear_combination (G * v) * hf
  rw [hdiff]
  rcases le_or_gt v e with hT | hT
  · have h1 : 0 ≤ (1 - κ) * (G * (as * (e - v))) :=
      mul_nonneg (by linarith) (mul_nonneg hG (mul_nonneg ha0.le (by linarith)))
    have h2 := reserve_nonneg (t := γ * as * (e / v - 1)) hε hε1
    linarith
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = γ * as * (1 - e / v) := ⟨_, rfl⟩
  have hev : e / v < 1 := (div_lt_one hv).2 hT
  have hev0 : 0 < e / v := div_pos he hv
  have hγ0 : 0 < γ := by linarith
  have hΘ0 : 0 < Θ := by rw [hΘ]; have := sub_pos.2 hev; positivity
  have hΘ1 : Θ < γ * as := by
    rw [hΘ]; have : 0 < γ * as := by positivity
    nlinarith
  have hγΘ : 0 < γ - Θ := by nlinarith
  have harg : γ * as * (e / v - 1) = -Θ := by rw [hΘ]; ring
  have hloss : (G * (as * (e - v))) * (γ - Θ) = -(X * Θ) := by
    have : e = v * (e / v) := (mul_div_cancel₀ _ hv.ne').symm
    rw [hXd, hΘ]
    generalize e / v = q at *
    rw [this]; ring
  have hloss' : G * (as * (e - v)) = -(X * Θ / (γ - Θ)) := by
    rw [← neg_div, eq_div_iff hγΘ.ne', hloss]
  rw [harg, hloss']
  have hεc : ∀ c, c ≤ c₀ → 1 / (1 + c₀) * (1 + c) ≤ 1 := fun c hc => by
    rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
  rcases le_or_gt Θ 1 with h1 | h1
  · -- the tangent
    have h2 := h.sqrt_bound h1 hΘ1.le
    rw [← hk] at h2
    have h3 : (1 - κ) * (X * Θ / (γ - Θ)) ≤ k * X * Θ := by
      rw [← hk2, mul_div_assoc', div_le_iff₀ hγΘ]
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ k * X * Θ)
      linarith
    have h4 := reserve_ge (Θ := Θ) hε (by positivity : 0 ≤ k * X) (hεc _ (by nlinarith))
    rw [hfun_one_add] at *
    linarith
  · -- far away the reserve is large
    have h3 : (1 - κ) * (X * Θ / (γ - Θ)) ≤ C := by
      have h4 : 1 - as ≤ γ - Θ := by nlinarith
      have h5 : X * Θ / (γ - Θ) ≤ C := by
        rw [hC]
        have := mul_le_mul hX hΘ1.le hΘ0.le hB
        exact div_le_div₀ (by positivity) this (by linarith) h4
      have h6 : 0 ≤ X * Θ / (γ - Θ) := by positivity
      nlinarith
    have h4 := reserve_ge (Θ := Θ) hε hc0.le (hεc _ le_rfl)
    have h5 : C ≤ log (1 + c₀) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    have h6 := mul_pos hc0 (sub_pos.2 h1)
    linarith

/-- For a negative slope. -/
theorem loss_below {ε G e v : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hG : 0 ≤ G) (he : 0 < e) (hv : 0 < v) :
    G * (as * e + (1 - as) * v) - (1 - κ) * hfun (1 + G * (as * e + (1 - as) * v))
      ≤ G * (κ * as * e + γ * (1 - as) * v) + reserve ε (γ * as * (e / v - 1)) := by
  have ha := h.as_lt
  have ha0 := h.as_pos
  have hf := h.flow
  have hγ := h.one_le_γ
  have hκ0 := h.κ_nonneg
  have hκ1 := h.κ_le
  obtain ⟨X, hXd⟩ : ∃ X, X = G * (as * e + (1 - as) * v) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hXd]; have := sub_pos.2 ha; positivity
  rw [← hXd]
  have hh : 0 ≤ hfun (1 + X) := hfun_nonneg (by positivity)
  have hdiff : G * (κ * as * e + γ * (1 - as) * v) = X - (1 - κ) * (G * (as * (e - v))) := by
    rw [hXd]; linear_combination (G * v) * hf
  rw [hdiff]
  have h0 := mul_nonneg (sub_nonneg.2 hκ1) hh
  rcases le_or_gt e v with hT | hT
  · have h1 : 0 ≤ (1 - κ) * (G * (as * (v - e))) :=
      mul_nonneg (by linarith) (mul_nonneg hG (mul_nonneg ha0.le (by linarith)))
    have h2 := reserve_nonneg (t := γ * as * (e / v - 1)) hε hε1
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = as * (e / v - 1) := ⟨_, rfl⟩
  have hev : 1 < e / v := (one_lt_div hv).2 hT
  have hτ0 : 0 < τ := by rw [hτ]; have := sub_pos.2 hev; positivity
  have hp : 0 < 1 + τ := by linarith
  have h1 : hfun (1 + τ) ≤ reserve ε (γ * as * (e / v - 1)) := by
    have h2 : τ ≤ γ * as * (e / v - 1) := by
      rw [mul_assoc, ← hτ]; nlinarith
    rw [reserve_eq hε (by linarith)]
    exact hfun_one_add_mono hτ0.le h2
  have h3 : G * (as * (e - v)) = X - X / (1 + τ) := by
    have e1 : X = G * v * (1 + τ) := by
      have : e = v * (e / v) := (mul_div_cancel₀ _ hv.ne').symm
      rw [hXd, hτ]
      generalize e / v = q at *
      rw [this]; ring
    have e2 : G * (as * (e - v)) = G * v * τ := by
      have : e = v * (e / v) := (mul_div_cancel₀ _ hv.ne').symm
      rw [hτ]
      generalize e / v = q at *
      rw [this]; ring
    rw [e2, e1]; field_simp; ring
  have h4 : X - X / (1 + τ) ≤ hfun (1 + τ) + hfun (1 + X) := by
    have h5 := two_log_le (by linarith : 1 ≤ 1 + τ)
    have h6 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + X) hp)
    rw [Real.log_div (by linarith) hp.ne'] at h6
    have h7 : (1 + X) / (1 + τ) = 1 / (1 + τ) + X / (1 + τ) := by ring
    rw [h7] at h6
    unfold hfun
    linarith
  rw [h3]
  have h8 := hfun_nonneg hp
  have h9 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hκ1)
  nlinarith

end Stages

end SIRS.FatalNetwork
