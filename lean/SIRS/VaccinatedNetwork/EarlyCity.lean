module

public import SIRS.VaccinatedNetwork.EarlyRates

@[expose] public section

/-!
# The inequality for one city whose first stage recovers faster

`X = s - 1`, `Y`, `Z` are the deviations of `x`, `y`, `z` from the equilibrium, divided by `x*`, and `t₁`,
`t₂` are the two lagging averages of `s`. They are additional variables: they start anywhere, so `Y` and `Z`
differ from the combinations of `t₁` and `t₂` in `SIRS/VaccinatedNetwork/EarlyRates.lean` by errors `v`, `w`,
which decay (`Early.quadDot_le`). The function of the city is

  `Lag.store t₁ t₂ + η * ((t₁ - 1)² + (t₂ - 1)²) + K * ((κ - g) * v² + α * w²)`,

and `Early.exists_store` is the inequality, as long as `ξ ≤ s ≤ ρ`.
-/

namespace SIRS.VaccinatedNetwork

namespace Early

/-- Everything that belongs to one city: the averages, the modes, and the weights `η`, `K`. -/
structure Store where
  L : Lag
  k₁ : ℝ
  k₂ : ℝ
  j₁ : ℝ
  j₂ : ℝ
  η : ℝ
  K : ℝ

namespace Store

variable (S : Store) (C : Early)

/-- The error of `Y`. -/
def errY (Y t₁ t₂ : ℝ) : ℝ := Y - S.j₁ * (t₁ - 1) - S.j₂ * (t₂ - 1)

/-- The error of `Z`. -/
def errZ (Z t₁ t₂ : ℝ) : ℝ := Z - S.k₁ * (t₁ - 1) - S.k₂ * (t₂ - 1)

/-- The function of the city. -/
noncomputable def val (Y Z t₁ t₂ : ℝ) : ℝ :=
  S.L.store t₁ t₂ + S.η * ((t₁ - 1) ^ 2 + (t₂ - 1) ^ 2)
    + S.K * ((C.κ - C.g) * S.errY Y t₁ t₂ ^ 2 + C.α * S.errZ Z t₁ t₂ ^ 2)

/-- Its derivative. -/
noncomputable def dot (s Y Z t₁ t₂ : ℝ) : ℝ :=
  S.L.storeDot s t₁ t₂ + S.η * (2 * (t₁ - 1) * (S.L.p₁ * (s - t₁)) + 2 * (t₂ - 1) * (S.L.p₂ * (s - t₂)))
    + S.K * (-2 * ((C.α + C.g) * (C.κ - C.g) * S.errY Y t₁ t₂ ^ 2
      + 2 * C.α * (C.κ - C.g) * S.errY Y t₁ t₂ * S.errZ Z t₁ t₂
      + C.α * (C.κ + C.δ) * S.errZ Z t₁ t₂ ^ 2))

/-- What is needed of the weights. -/
structure Valid : Prop where
  lag : S.L.Valid
  modes : C.Modes S.L.p₁ S.L.p₂ S.k₁ S.k₂ S.j₁ S.j₂
  η_pos : 0 < S.η
  K_pos : 0 < S.K

variable {S C}

theorem val_nonneg (hC : C.Valid) (hS : S.Valid C) {Y Z t₁ t₂ : ℝ} (h : S.L.Ok t₁ t₂) :
    0 ≤ S.val C Y Z t₁ t₂ := by
  have h1 := Lag.store_nonneg hS.lag h
  have := hS.η_pos
  have := hS.K_pos
  have := hC.α_pos
  have : 0 < C.κ - C.g := sub_pos.2 hC.g_lt
  unfold val
  positivity

theorem val_self (hS : S.Valid C) : S.val C 0 0 1 1 = 0 := by
  simp [val, errY, errZ, Lag.store_one hS.lag.ρ_gt hS.lag.p_lt]

/-- The function vanishes only at the equilibrium. -/
theorem eq_of_val_eq_zero (hC : C.Valid) (hS : S.Valid C) {Y Z t₁ t₂ : ℝ} (h : S.L.Ok t₁ t₂)
    (h0 : S.val C Y Z t₁ t₂ = 0) : Z = 0 ∧ t₁ = 1 ∧ t₂ = 1 := by
  have h1 := Lag.store_nonneg hS.lag h
  have hη := hS.η_pos
  have hK := hS.K_pos
  have hα := hC.α_pos
  have hκ : 0 < C.κ - C.g := sub_pos.2 hC.g_lt
  unfold val at h0
  have k1 : 0 ≤ S.η * (t₁ - 1) ^ 2 := by positivity
  have k2 : 0 ≤ S.η * (t₂ - 1) ^ 2 := by positivity
  have k3 : 0 ≤ S.K * ((C.κ - C.g) * S.errY Y t₁ t₂ ^ 2) := by positivity
  have k4 : 0 ≤ S.K * (C.α * S.errZ Z t₁ t₂ ^ 2) := by positivity
  have e1 : S.η * (t₁ - 1) ^ 2 = 0 := by linarith
  have e2 : S.η * (t₂ - 1) ^ 2 = 0 := by linarith
  have e4 : S.K * (C.α * S.errZ Z t₁ t₂ ^ 2) = 0 := by linarith
  have f1 : t₁ = 1 := by simpa [hη.ne', sub_eq_zero] using e1
  have f2 : t₂ = 1 := by simpa [hη.ne', sub_eq_zero] using e2
  have f4 : S.errZ Z t₁ t₂ = 0 := by simpa [hK.ne', hα.ne'] using e4
  refine ⟨?_, f1, f2⟩
  simpa [errZ, f1, f2] using f4

/-- The derivative of the function. -/
theorem hasDerivWithinAt_val (hS : S.Valid C) {f fY fZ f₁ f₂ : ℝ → ℝ} {t : ℝ} {I : Set ℝ}
    (hY : HasDerivWithinAt fY (-C.α * (f t - 1 + fZ t) - (C.α + C.g) * fY t) I t)
    (hZ : HasDerivWithinAt fZ ((C.ν - C.κ) * (f t - 1) + (C.g - C.κ) * fY t - (C.κ + C.δ) * fZ t) I t)
    (h₁ : HasDerivWithinAt f₁ (S.L.p₁ * (f t - f₁ t)) I t)
    (h₂ : HasDerivWithinAt f₂ (S.L.p₂ * (f t - f₂ t)) I t) (h : S.L.Ok (f₁ t) (f₂ t)) :
    HasDerivWithinAt (fun τ => S.val C (fY τ) (fZ τ) (f₁ τ) (f₂ τ))
      (S.dot C (f t) (fY t) (fZ t) (f₁ t) (f₂ t)) I t := by
  have hM := hS.modes
  have d1 := Lag.hasDerivWithinAt_store hS.lag h₁ h₂ h
  have d2 := (((h₁.sub_const 1).pow 2).add ((h₂.sub_const 1).pow 2)).const_mul S.η
  have dY : HasDerivWithinAt (fun τ => S.errY (fY τ) (f₁ τ) (f₂ τ))
      (-C.α * S.errZ (fZ t) (f₁ t) (f₂ t) - (C.α + C.g) * S.errY (fY t) (f₁ t) (f₂ t)) I t := by
    refine ((hY.sub ((h₁.sub_const 1).const_mul S.j₁)).sub
      ((h₂.sub_const 1).const_mul S.j₂)).congr_deriv ?_
    unfold errY errZ
    linear_combination -(f t - 1) * hM.driveY + (f₁ t - 1) * hM.modeY₁ + (f₂ t - 1) * hM.modeY₂
  have dZ : HasDerivWithinAt (fun τ => S.errZ (fZ τ) (f₁ τ) (f₂ τ))
      ((C.g - C.κ) * S.errY (fY t) (f₁ t) (f₂ t) - (C.κ + C.δ) * S.errZ (fZ t) (f₁ t) (f₂ t)) I t := by
    refine ((hZ.sub ((h₁.sub_const 1).const_mul S.k₁)).sub
      ((h₂.sub_const 1).const_mul S.k₂)).congr_deriv ?_
    unfold errY errZ
    linear_combination -(f t - 1) * hM.driveZ + (f₁ t - 1) * hM.modeZ₁ + (f₂ t - 1) * hM.modeZ₂
  have d3 := (((dY.pow 2).const_mul (C.κ - C.g)).add ((dZ.pow 2).const_mul C.α)).const_mul S.K
  refine ((d1.add d2).add d3).congr_deriv ?_
  unfold dot
  generalize S.errY (fY t) (f₁ t) (f₂ t) = v
  generalize S.errZ (fZ t) (f₁ t) (f₂ t) = w
  norm_num
  ring

/-- The errors decay. -/
theorem quadDot_le (hC : C.Valid) (v w : ℝ) :
    2 * C.α * (C.δ + C.g) * w ^ 2 + 2 * C.g * (C.κ - C.g) * v ^ 2 ≤ 2 * ((C.α + C.g) * (C.κ - C.g) * v ^ 2
      + 2 * C.α * (C.κ - C.g) * v * w + C.α * (C.κ + C.δ) * w ^ 2) := by
  have hα := hC.α_pos
  have hg := hC.g_pos
  have hκ : 0 < C.κ - C.g := sub_pos.2 hC.g_lt
  have h1 : 0 ≤ (C.κ - C.g) * (C.α * (v + w) ^ 2) := by positivity
  linear_combination 2 * h1

end Store

/-- **The inequality for the city.** `R` stands for `x₀ / x*`; new infections at the equilibrium are
`H * (R - 1) * x*`. -/
theorem exists_store {C : Early} (hC : C.Valid) {R : ℝ} (hR : 1 < R)
    (h : C.δ * (C.κ - C.ν) ≤ C.Γ * (C.ν + C.δ) ∨
      C.ν ≤ C.g ∧ C.δ * (C.κ - C.ν) ≤ (C.g - C.ν) * (C.α + C.κ - C.ν)) :
    ∃ L : Lag, L.Valid ∧ R ≤ L.ρ ∧ (R < L.ρ ∨ C.ν = 0) ∧ ∀ ξ > 0, ∃ S : Store, S.L = L ∧ S.Valid C ∧
      ∀ s Y Z t₁ t₂ : ℝ, ξ ≤ s → s ≤ L.ρ → L.Ok t₁ t₂ →
        S.dot C s Y Z t₁ t₂
          ≤ hfun (1 / s) + (1 - 1 / s) * ((C.ν * (s - 1) - C.δ * Z) / (C.H * (R - 1))) ∧
        (S.dot C s Y Z t₁ t₂
          = hfun (1 / s) + (1 - 1 / s) * ((C.ν * (s - 1) - C.δ * Z) / (C.H * (R - 1))) →
          s = 1 ∧ Y = 0 ∧ Z = 0 ∧ t₁ = 1 ∧ t₂ = 1) := by
  obtain ⟨L, k₁, k₂, j₁, j₂, l, hL, hM, hl, hρ, hRρ, hRρ', hD₁, hD₂, hD₀⟩ := exists_lag hC hR h
  refine ⟨L, hL, hRρ, hRρ', fun ξ hξ => ?_⟩
  have hα := hC.α_pos
  have hδ := hC.δ_pos
  have hg := hC.g_pos
  have hκ : 0 < C.κ - C.g := sub_pos.2 hC.g_lt
  have hH := H_pos hC
  have hρ1 := hL.ρ_gt
  have hρ0 : 0 < L.ρ := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hp₁ := hL.p₁_pos
  have hp₂ := hp₁.trans hL.p_lt
  obtain ⟨c, hc⟩ : ∃ c, c = ξ / (2 * L.ρ ^ 3) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = C.δ / (C.H * (R - 1)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = c / (4 * L.p₂) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨M, hM'⟩ : ∃ M, M = 2 * C.α * (C.δ + C.g) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM']; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = E ^ 2 / (ξ ^ 2 * c) / M + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨⟨L, k₁, k₂, j₁, j₂, η, K⟩, rfl, ⟨hL, hM, hη0, hK0⟩, fun s Y Z t₁ t₂ hs hsρ hok => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Store, S = ⟨L, k₁, k₂, j₁, j₂, η, K⟩ := ⟨_, rfl⟩
  rw [← hS]
  have hs0 : 0 < s := hξ.trans_le hs
  have h1 := Lag.dot_le hL hs0 hsρ hok hD₀
  obtain ⟨v, hv⟩ : ∃ v, v = S.errY Y t₁ t₂ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = S.errZ Z t₁ t₂ := ⟨_, rfl⟩
  have hY : Y = j₁ * (t₁ - 1) + j₂ * (t₂ - 1) + v := by rw [hv, hS]; unfold Store.errY; ring
  have hZ : Z = k₁ * (t₁ - 1) + k₂ * (t₂ - 1) + w := by rw [hw, hS]; unfold Store.errZ; ring
  -- the drift
  have h2 : (C.ν * (s - 1) - C.δ * Z) / (C.H * (R - 1))
      = (l * C.ν / C.H * (s - 1) + L.D₁ * (t₁ - 1) + L.D₂ * (t₂ - 1)) / (L.ρ - 1) - E * w := by
    rw [hρ, hD₁, hD₂, hZ, hE]
    field_simp
    ring
  -- the reserve
  have h3 : c * (s - 1) ^ 2 ≤ s / L.ρ * hfun (1 / s) := by
    have k1 := sq_le_hfun_inv' hs0 hρ1.le hsρ
    have k2 := hfun_nonneg (one_div_pos.2 hs0)
    calc c * (s - 1) ^ 2 ≤ c * (2 * L.ρ ^ 2 * hfun (1 / s)) := mul_le_mul_of_nonneg_left k1 hc0.le
      _ = ξ / L.ρ * hfun (1 / s) := by rw [hc]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hρ0.le) k2
  -- the error
  have h4 : (1 - 1 / s) * (E * w) ≤ c / 4 * (s - 1) ^ 2 + E ^ 2 / (ξ ^ 2 * c) * w ^ 2 := by
    have k1 : (1 - 1 / s) * (E * w) ≤ c / 4 * (s - 1) ^ 2 + E ^ 2 / (s ^ 2 * c) * w ^ 2 := by
      have : c / 4 * (s - 1) ^ 2 + E ^ 2 / (s ^ 2 * c) * w ^ 2 - (1 - 1 / s) * (E * w)
          = c / 4 * ((s - 1) - 2 * E * w / (s * c)) ^ 2 := by field_simp; ring
      have : 0 ≤ c / 4 * ((s - 1) - 2 * E * w / (s * c)) ^ 2 := by positivity
      linarith
    refine k1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg w)))
    exact div_le_div_of_nonneg_left (sq_nonneg E) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hξ.le hs 2) hc0.le)
  -- the squares
  have h5 : ∀ p t : ℝ, 0 < p → p ≤ L.p₂ → η * (2 * (t - 1) * (p * (s - t)))
      ≤ c / 4 * (s - 1) ^ 2 - η * p * (t - 1) ^ 2 := fun p t hp hpp => by
    have k1 : η * p ≤ c / 4 := by
      have : η * L.p₂ = c / 4 := by rw [hη]; field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_left hpp hη0.le
    have k2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg (s - 1))
    have k3 : 0 ≤ η * p * (s - t) ^ 2 := by positivity
    linear_combination k2 + k3
  have h6 := h5 L.p₁ t₁ hp₁ hL.p_lt.le
  have h7 := h5 L.p₂ t₂ hp₂ le_rfl
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * C.g * (C.κ - C.g) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have h8 := Store.quadDot_le hC v w
  rw [← hM', ← hN] at h8
  have h9 : E ^ 2 / (ξ ^ 2 * c) * w ^ 2 = (K - 1) * (M * w ^ 2) := by rw [hK]; field_simp; ring
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * ((C.α + C.g) * (C.κ - C.g) * v ^ 2
      + 2 * C.α * (C.κ - C.g) * v * w + C.α * (C.κ + C.δ) * w ^ 2) := ⟨_, rfl⟩
  rw [← hq] at h8
  have h10 := mul_le_mul_of_nonneg_left h8 (by rw [hK]; simp; positivity : 0 ≤ K - 1)
  have h10' : 0 ≤ (K - 1) * (N * v ^ 2) :=
    mul_nonneg (by rw [hK]; simp; positivity) (by positivity)
  have h11 : S.dot C s Y Z t₁ t₂ = L.storeDot s t₁ t₂
      + (η * (2 * (t₁ - 1) * (L.p₁ * (s - t₁))) + η * (2 * (t₂ - 1) * (L.p₂ * (s - t₂)))) - K * q := by
    rw [Store.dot, ← hv, ← hw, hq, hS]; ring
  have h12 : (1 - 1 / s) * ((C.ν * (s - 1) - C.δ * Z) / (C.H * (R - 1)))
      = (1 - 1 / s) * (l * C.ν / C.H * (s - 1) + L.D₁ * (t₁ - 1) + L.D₂ * (t₂ - 1)) / (L.ρ - 1)
        - (1 - 1 / s) * (E * w) := by rw [h2]; ring
  have key : S.dot C s Y Z t₁ t₂ + (c / 4 * (s - 1) ^ 2 + η * L.p₁ * (t₁ - 1) ^ 2
      + η * L.p₂ * (t₂ - 1) ^ 2 + (M * w ^ 2 + N * v ^ 2))
      ≤ hfun (1 / s) + (1 - 1 / s) * ((C.ν * (s - 1) - C.δ * Z) / (C.H * (R - 1))) := by
    rw [h11, h12]
    linarith
  have n1 : 0 ≤ c / 4 * (s - 1) ^ 2 := by positivity
  have n2 : 0 ≤ η * L.p₁ * (t₁ - 1) ^ 2 := by positivity
  have n3 : 0 ≤ η * L.p₂ * (t₂ - 1) ^ 2 := by positivity
  have n4 : 0 ≤ M * w ^ 2 := by positivity
  have n5 : 0 ≤ N * v ^ 2 := by positivity
  refine ⟨by linarith, fun heq => ?_⟩
  rw [heq] at key
  have e1 : c / 4 * (s - 1) ^ 2 = 0 := by linarith
  have e2 : η * L.p₁ * (t₁ - 1) ^ 2 = 0 := by linarith
  have e3 : η * L.p₂ * (t₂ - 1) ^ 2 = 0 := by linarith
  have e4 : M * w ^ 2 = 0 := by linarith
  have e5 : N * v ^ 2 = 0 := by linarith
  have f1 : s = 1 := by simpa [hc0.ne', sub_eq_zero] using e1
  have f2 : t₁ = 1 := by simpa [hη0.ne', hp₁.ne', sub_eq_zero] using e2
  have f3 : t₂ = 1 := by simpa [hη0.ne', hp₂.ne', sub_eq_zero] using e3
  have f4 : w = 0 := by simpa [hM0.ne'] using e4
  have f5 : v = 0 := by simpa [hN0.ne'] using e5
  exact ⟨f1, by rw [hY, f2, f3, f5]; ring, by rw [hZ, f2, f3, f4]; ring, f2, f3⟩

end Early

end SIRS.VaccinatedNetwork
