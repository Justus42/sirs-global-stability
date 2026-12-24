module

public import SIRS.VaccinatedNetwork.City

@[expose] public section

/-!
# Two lagging averages of the susceptible fraction

Let `s` be a positive function of time with values at most `ρ`, and let `t₁`, `t₂` follow it with a lag:

  `t₁' = p₁ * (s - t₁)`,  `t₂' = p₂ * (s - t₂)`,  `0 < p₁ < p₂`.

Then `t₁₂ = (p₂ * t₁ - p₁ * t₂) / (p₂ - p₁)` follows `t₁` with a lag: `t₁₂' = p₂ * (t₁ - t₁₂)`.
`Lag.dot_le` bounds

  `h (1 / s) + (1 - 1 / s) * (D₀ * (s - 1) + D₁ * (t₁ - 1) + D₂ * (t₂ - 1)) / (ρ - 1)`

from below by the derivative of the function `Lag.store` of `t₁` and `t₂`, if `D₁` and `D₂` decompose as in
`Lag.D₁`, `Lag.D₂`. Here `h r = r - 1 - log r`. This replaces the integrals over the history in
`verallgemeinerung/impfung-netz/SATZ.md`, sections 3 to 5, by functions of the present state.
-/

namespace SIRS.VaccinatedNetwork

/-- `h (1 / s)` controls `(s - 1)²` as long as `s` is bounded. -/
theorem sq_le_hfun_inv' {s ρ : ℝ} (hs : 0 < s) (hρ : 1 ≤ ρ) (hsρ : s ≤ ρ) :
    (s - 1) ^ 2 ≤ 2 * ρ ^ 2 * hfun (1 / s) := by
  have hh := hfun_nonneg (one_div_pos.2 hs)
  rcases le_total s 1 with h | h
  · have h1 := sq_le_hfun_inv hs h
    have h2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
    nlinarith
  · have h1 := sq_le_hfun (one_div_pos.2 hs) ((div_le_one hs).2 h)
    have h2 : (s - 1) ^ 2 = s ^ 2 * (1 - 1 / s) ^ 2 := by field_simp
    have h3 : s ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hs.le hsρ 2
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_right h3 hh, mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]

/-- A lagging average, from below. -/
theorem lag_identity {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (1 - 1 / s) * (s - t) = (1 - 1 / t) * (s - t) + (s - t) ^ 2 / (s * t) := by
  field_simp; ring

/-- A lagging average, from above, with `n = (ρ - t) / (ρ - 1)`. -/
theorem capped_lag_identity {s t ρ : ℝ} (hs0 : 0 < s) (hρ : 1 < ρ) (ht : t < ρ) :
    hfun (1 / s) + (1 - 1 / s) * (t - 1) / (ρ - 1)
      = 1 / ρ * ((1 / ((ρ - t) / (ρ - 1)) - 1) * (s - t))
        + ((1 - s / ρ) * (hfun ((ρ - t) / (ρ - 1) / s) + hfun (1 / ((ρ - t) / (ρ - 1))))
          + s / ρ * hfun (1 / s)) := by
  have h1 : 0 < ρ - 1 := by linarith
  have h2 : 0 < ρ - t := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = (ρ - t) / (ρ - 1) := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ div_pos h2 h1
  have ht' : t = ρ - n * (ρ - 1) := by rw [hn]; field_simp; ring
  rw [← hn, ht']
  unfold hfun
  rw [Real.log_div hn0.ne' hs0.ne', one_div s, one_div n, Real.log_inv, Real.log_inv]
  have : ρ ≠ 0 := by linarith
  field_simp
  ring

/-- Three positive numbers with product `1` have the sum `3` or more. -/
theorem three_le {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    3 ≤ x / y + y / z + z / x := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hz)
  have h3 := Real.log_le_sub_one_of_pos (div_pos hz hx)
  rw [Real.log_div hx.ne' hy.ne'] at h1
  rw [Real.log_div hy.ne' hz.ne'] at h2
  rw [Real.log_div hz.ne' hx.ne'] at h3
  linarith

/-- The rates of the two averages and the weights of the parts of the function. -/
structure Lag where
  ρ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  g : ℝ

namespace Lag

structure Valid (L : Lag) : Prop where
  ρ_gt : 1 < L.ρ
  p₁_pos : 0 < L.p₁
  p_lt : L.p₁ < L.p₂
  b₁_nonneg : 0 ≤ L.b₁
  b₂_nonneg : 0 ≤ L.b₂
  a₁_nonneg : 0 ≤ L.a₁
  a₂_nonneg : 0 ≤ L.a₂
  g_nonneg : 0 ≤ L.g
  b_le : L.b₁ + L.b₂ ≤ 1

variable (L : Lag)

/-- The average that follows `t₁`. -/
noncomputable def t₁₂ (t₁ t₂ : ℝ) : ℝ := (L.p₂ * t₁ - L.p₁ * t₂) / (L.p₂ - L.p₁)

noncomputable def D₁ : ℝ := L.b₁ - L.a₁ - L.g * L.p₂ / (L.p₂ - L.p₁)

noncomputable def D₂ : ℝ := L.b₂ - L.a₂ + L.g * L.p₁ / (L.p₂ - L.p₁)

/-- The function of the two averages. -/
noncomputable def store (t₁ t₂ : ℝ) : ℝ :=
  L.b₁ * ((L.ρ - 1) / (L.ρ * L.p₁)) * hfun ((L.ρ - t₁) / (L.ρ - 1))
    + L.b₂ * ((L.ρ - 1) / (L.ρ * L.p₂)) * hfun ((L.ρ - t₂) / (L.ρ - 1))
    + (L.a₁ + L.g) / ((L.ρ - 1) * L.p₁) * hfun t₁ + L.a₂ / ((L.ρ - 1) * L.p₂) * hfun t₂
    + L.g / ((L.ρ - 1) * L.p₂) * hfun (L.t₁₂ t₁ t₂)

/-- Its derivative. -/
noncomputable def storeDot (s t₁ t₂ : ℝ) : ℝ :=
  L.b₁ * (1 / L.ρ * ((1 / ((L.ρ - t₁) / (L.ρ - 1)) - 1) * (s - t₁)))
    + L.b₂ * (1 / L.ρ * ((1 / ((L.ρ - t₂) / (L.ρ - 1)) - 1) * (s - t₂)))
    + (L.a₁ + L.g) / (L.ρ - 1) * ((1 - 1 / t₁) * (s - t₁))
    + L.a₂ / (L.ρ - 1) * ((1 - 1 / t₂) * (s - t₂))
    + L.g / (L.ρ - 1) * ((1 - 1 / L.t₁₂ t₁ t₂) * (t₁ - L.t₁₂ t₁ t₂))

/-- The numbers for which the function makes sense. -/
def Ok (t₁ t₂ : ℝ) : Prop := 0 < t₁ ∧ t₁ < L.ρ ∧ 0 < t₂ ∧ t₂ < L.ρ ∧ 0 < L.t₁₂ t₁ t₂

variable {L} (hL : L.Valid) {s t₁ t₂ : ℝ}

include hL

theorem store_nonneg (h : L.Ok t₁ t₂) : 0 ≤ L.store t₁ t₂ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hρ : 0 < L.ρ - 1 := sub_pos.2 hL.ρ_gt
  have hρ0 : 0 < L.ρ := by linarith
  have hp₁ := hL.p₁_pos
  have hp₂ := hp₁.trans hL.p_lt
  have k1 := hfun_nonneg (div_pos (sub_pos.2 h2) hρ)
  have k2 := hfun_nonneg (div_pos (sub_pos.2 h4) hρ)
  have k3 := hfun_nonneg h1
  have k4 := hfun_nonneg h3
  have k5 := hfun_nonneg h5
  have := hL.b₁_nonneg
  have := hL.b₂_nonneg
  have := hL.a₁_nonneg
  have := hL.a₂_nonneg
  have := hL.g_nonneg
  unfold store
  positivity

omit hL in
theorem store_one (hρ : 1 < L.ρ) (hp : L.p₁ < L.p₂) : L.store 1 1 = 0 := by
  have h1 : L.ρ - 1 ≠ 0 := by linarith
  have h2 : L.p₂ - L.p₁ ≠ 0 := by linarith
  simp [store, t₁₂, div_self h1, div_self h2, hfun]

/-- **The inequality for the two averages.** What is left over is at least `s / ρ * h (1 / s)`. -/
theorem dot_le (hs : 0 < s) (hsρ : s ≤ L.ρ) (h : L.Ok t₁ t₂) {D₀ : ℝ} (hD : L.a₁ + L.a₂ + L.g ≤ D₀) :
    L.storeDot s t₁ t₂ + s / L.ρ * hfun (1 / s)
      ≤ hfun (1 / s) + (1 - 1 / s) * (D₀ * (s - 1) + L.D₁ * (t₁ - 1) + L.D₂ * (t₂ - 1)) / (L.ρ - 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hρ : 0 < L.ρ - 1 := sub_pos.2 hL.ρ_gt
  have hρ0 : 0 < L.ρ := by linarith
  have hp : 0 < L.p₂ - L.p₁ := sub_pos.2 hL.p_lt
  have hhs := hfun_nonneg (one_div_pos.2 hs)
  have hsρ' : s / L.ρ ≤ 1 := (div_le_one hρ0).2 hsρ
  have c1 := capped_lag_identity hs hL.ρ_gt h2
  have c2 := capped_lag_identity hs hL.ρ_gt h4
  have n1 := div_pos (sub_pos.2 h2) hρ
  have n2 := div_pos (sub_pos.2 h4) hρ
  have r1 := mul_nonneg (sub_nonneg.2 hsρ') (add_nonneg (hfun_nonneg (div_pos n1 hs))
    (hfun_nonneg (one_div_pos.2 n1)))
  have r2 := mul_nonneg (sub_nonneg.2 hsρ') (add_nonneg (hfun_nonneg (div_pos n2 hs))
    (hfun_nonneg (one_div_pos.2 n2)))
  have l1 := lag_identity hs.ne' h1.ne'
  have l2 := lag_identity hs.ne' h3.ne'
  have q1 : 0 ≤ (s - t₁) ^ 2 / (s * t₁) := by positivity
  have q2 : 0 ≤ (s - t₂) ^ 2 / (s * t₂) := by positivity
  have hu : 0 ≤ (1 - 1 / s) * (s - 1) := by
    have : (1 - 1 / s) * (s - 1) = (s - 1) ^ 2 / s := by field_simp
    rw [this]; positivity
  -- the chain
  have hch : (1 - 1 / t₁) * (s - t₁) + (1 - 1 / L.t₁₂ t₁ t₂) * (t₁ - L.t₁₂ t₁ t₂)
      ≤ (1 - 1 / s) * (s - L.t₁₂ t₁ t₂) := by
    have k := three_le hs h1 h5
    have : (1 - 1 / s) * (s - L.t₁₂ t₁ t₂) - ((1 - 1 / t₁) * (s - t₁)
        + (1 - 1 / L.t₁₂ t₁ t₂) * (t₁ - L.t₁₂ t₁ t₂))
        = s / t₁ + t₁ / L.t₁₂ t₁ t₂ + L.t₁₂ t₁ t₂ / s - 3 := by
      field_simp; ring
    linarith
  have htt : L.t₁₂ t₁ t₂ - 1 = L.p₂ / (L.p₂ - L.p₁) * (t₁ - 1) - L.p₁ / (L.p₂ - L.p₁) * (t₂ - 1) := by
    unfold t₁₂; field_simp; ring
  obtain ⟨j, hj⟩ : ∃ j, j = 1 / (L.ρ - 1) := ⟨_, rfl⟩
  have hj0 : 0 < j := hj ▸ one_div_pos.2 hρ
  have e1 : (1 - 1 / s) * (D₀ * (s - 1) + L.D₁ * (t₁ - 1) + L.D₂ * (t₂ - 1)) / (L.ρ - 1)
      = L.b₁ * ((1 - 1 / s) * (t₁ - 1) / (L.ρ - 1)) + L.b₂ * ((1 - 1 / s) * (t₂ - 1) / (L.ρ - 1))
        + j * ((D₀ - (L.a₁ + L.a₂ + L.g)) * ((1 - 1 / s) * (s - 1))
          + L.a₁ * ((1 - 1 / s) * (s - t₁)) + L.a₂ * ((1 - 1 / s) * (s - t₂))
          + L.g * ((1 - 1 / s) * (s - L.t₁₂ t₁ t₂))) := by
    have : L.D₁ * (t₁ - 1) + L.D₂ * (t₂ - 1) = L.b₁ * (t₁ - 1) + L.b₂ * (t₂ - 1) - L.a₁ * (t₁ - 1)
        - L.a₂ * (t₂ - 1) - L.g * (L.t₁₂ t₁ t₂ - 1) := by
      rw [htt, D₁, D₂]; ring
    rw [hj]
    linear_combination (1 - 1 / s) / (L.ρ - 1) * this
  have e2 : L.storeDot s t₁ t₂
      = L.b₁ * (1 / L.ρ * ((1 / ((L.ρ - t₁) / (L.ρ - 1)) - 1) * (s - t₁)))
        + L.b₂ * (1 / L.ρ * ((1 / ((L.ρ - t₂) / (L.ρ - 1)) - 1) * (s - t₂)))
        + j * (L.a₁ * ((1 - 1 / t₁) * (s - t₁)) + L.a₂ * ((1 - 1 / t₂) * (s - t₂))
          + L.g * ((1 - 1 / t₁) * (s - t₁) + (1 - 1 / L.t₁₂ t₁ t₂) * (t₁ - L.t₁₂ t₁ t₂))) := by
    rw [hj, storeDot]; ring
  have i1 := mul_nonneg hL.b₁_nonneg r1
  have i2 := mul_nonneg hL.b₂_nonneg r2
  have i3 : 0 ≤ (1 - L.b₁ - L.b₂) * ((1 - s / L.ρ) * hfun (1 / s)) :=
    mul_nonneg (by linarith [hL.b_le]) (mul_nonneg (sub_nonneg.2 hsρ') hhs)
  have i4 : j * (L.a₁ * ((1 - 1 / t₁) * (s - t₁)) + L.a₂ * ((1 - 1 / t₂) * (s - t₂))
          + L.g * ((1 - 1 / t₁) * (s - t₁) + (1 - 1 / L.t₁₂ t₁ t₂) * (t₁ - L.t₁₂ t₁ t₂)))
      ≤ j * ((D₀ - (L.a₁ + L.a₂ + L.g)) * ((1 - 1 / s) * (s - 1))
          + L.a₁ * ((1 - 1 / s) * (s - t₁)) + L.a₂ * ((1 - 1 / s) * (s - t₂))
          + L.g * ((1 - 1 / s) * (s - L.t₁₂ t₁ t₂))) := by
    refine mul_le_mul_of_nonneg_left ?_ hj0.le
    have m1 := mul_nonneg (sub_nonneg.2 hD) hu
    have m2 := mul_le_mul_of_nonneg_left (by linarith : (1 - 1 / t₁) * (s - t₁)
      ≤ (1 - 1 / s) * (s - t₁)) hL.a₁_nonneg
    have m3 := mul_le_mul_of_nonneg_left (by linarith : (1 - 1 / t₂) * (s - t₂)
      ≤ (1 - 1 / s) * (s - t₂)) hL.a₂_nonneg
    have m4 := mul_le_mul_of_nonneg_left hch hL.g_nonneg
    linarith
  rw [e1, e2]
  linear_combination i1 + i2 + i3 + i4 - L.b₁ * c1 - L.b₂ * c2

/-- The derivative along the two averages. -/
theorem hasDerivWithinAt_store {f f₁ f₂ : ℝ → ℝ} {t : ℝ} {S : Set ℝ}
    (h₁ : HasDerivWithinAt f₁ (L.p₁ * (f t - f₁ t)) S t)
    (h₂ : HasDerivWithinAt f₂ (L.p₂ * (f t - f₂ t)) S t) (h : L.Ok (f₁ t) (f₂ t)) :
    HasDerivWithinAt (fun τ => L.store (f₁ τ) (f₂ τ)) (L.storeDot (f t) (f₁ t) (f₂ t)) S t := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := h
  have hρ : L.ρ - 1 ≠ 0 := (sub_pos.2 hL.ρ_gt).ne'
  have hρ0 : L.ρ ≠ 0 := by linarith [hL.ρ_gt]
  have hp₁ := hL.p₁_pos.ne'
  have hp₂ := (hL.p₁_pos.trans hL.p_lt).ne'
  have hp : L.p₂ - L.p₁ ≠ 0 := (sub_pos.2 hL.p_lt).ne'
  have hh : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivWithinAt g g' S t → 0 < g t →
      HasDerivWithinAt (fun τ => hfun (g τ)) ((1 - 1 / g t) * g') S t := fun {g g'} hg h0 => by
    refine ((hg.sub_const 1).sub (hg.log h0.ne')).congr_deriv ?_
    field_simp
  have n1 := div_pos (sub_pos.2 k2) (sub_pos.2 hL.ρ_gt)
  have n2 := div_pos (sub_pos.2 k4) (sub_pos.2 hL.ρ_gt)
  have d1 := hh ((h₁.const_sub L.ρ).div_const (L.ρ - 1)) n1
  have d2 := hh ((h₂.const_sub L.ρ).div_const (L.ρ - 1)) n2
  have d5 : HasDerivWithinAt (fun τ => L.t₁₂ (f₁ τ) (f₂ τ))
      (L.p₂ * (f₁ t - L.t₁₂ (f₁ t) (f₂ t))) S t := by
    refine (((h₁.const_mul L.p₂).sub (h₂.const_mul L.p₁)).div_const (L.p₂ - L.p₁)).congr_deriv ?_
    unfold t₁₂; field_simp; ring
  refine ((((d1.const_mul _).add (d2.const_mul _)).add ((hh h₁ k1).const_mul _)).add
    ((hh h₂ k3).const_mul _)).add ((hh d5 k5).const_mul _) |>.congr_deriv ?_
  have r1 : L.ρ - f₁ t ≠ 0 := (sub_pos.2 k2).ne'
  have r2 : L.ρ - f₂ t ≠ 0 := (sub_pos.2 k4).ne'
  unfold storeDot
  generalize L.t₁₂ (f₁ t) (f₂ t) = w at k5 ⊢
  congr 1
  · congr 1
    · congr 1
      · congr 1 <;> field_simp <;> ring
      · field_simp
    · field_simp
  · field_simp

end Lag

end SIRS.VaccinatedNetwork
