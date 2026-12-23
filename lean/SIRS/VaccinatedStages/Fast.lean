module

public import SIRS.VaccinatedStages.Passive

@[expose] public section

/-!
# Two infectious stages with vaccination: the two cases of the passivity proof

`good_of_fast`: `Rates.Good` holds if vaccination is at least as fast as the average recovery, or if
`(γ - ν) (α + κ - ν) ≤ δ (κ - ν)`.
-/

namespace SIRS.VaccinatedStages.Rates

variable {R : Rates}

/-- The case distinction, in units in which the mean duration of an infection and the number of
infected people at the equilibrium are `1`. -/
theorem good_normal (hR : R.Valid) (hδ : 0 < R.δ) (hγκ : R.γ ≤ R.κ) (hEY : R.E + R.Y = 1) (hr : (R.α + R.κ) * R.E = 1)
    (h : 1 ≤ R.ν ∨ (R.α + R.γ) * (1 - R.ν) ≤ (R.κ - R.ν) * (R.ν + R.δ)) : R.Good := by
  have hα := hR.α_pos
  have hγ0 := hR.γ_pos
  have hν := hR.ν_nonneg
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hY := hR.Y_pos
  have hq0 := hR.q_nonneg
  have hq1 : 0 ≤ 1 - R.q := sub_nonneg.2 hR.q_le_one
  have hι : 0 < 1 + R.δ := by positivity
  have hA := hR.A_pos
  have hXlt := hR.X_lt
  have hγ : R.γ * (R.α + R.κ) = R.α + R.γ := by
    have h1 : (R.α + R.γ) * R.E = R.γ := by linear_combination hR.eq_Y + R.γ * hEY
    linear_combination (R.α + R.γ) * hr - (R.α + R.κ) * h1
  have hκ : 1 ≤ R.κ := by
    by_contra! h1
    have h2 := mul_pos hγ0 (sub_pos.2 h1)
    have h3 := mul_pos hα (sub_pos.2 (hγκ.trans_lt h1))
    linarith
  have hbal : (R.ν + R.δ) * (R.X₀ - R.X) = 1 + R.δ := by
    rw [hR.balance, hEY, hr]; ring
  have hYα : R.Y * (R.α + R.γ) = R.α := by linear_combination R.α * hEY - hR.eq_Y
  -- the two sorts of outputs
  have hz : ∀ s e v, R.zh s e v = -(R.X * (s - 1) + (R.E * e + R.Y * v) - 1) := fun s e v => by
    unfold zh; linear_combination hEY
  have hbound : ∀ s, 0 ≤ s → R.X * s ≤ R.X₀ →
      (√s ^ 2 - 1) * (R.ν * R.X / (1 + R.δ) + R.δ * R.X / (1 + R.δ)) ≤ 1 := fun s hs h1 => by
    rw [Real.sq_sqrt hs, ← add_div, mul_div_assoc', div_le_one hι]
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 R.X) hA.le
    linarith
  have htot : ∀ s e v, 0 ≤ s → R.δ * (R.X * s + (R.E * e + R.Y * v)) ≤ (R.ν + R.δ) * R.X₀ →
      R.δ * (R.X * √s ^ 2 + (R.E * e + R.Y * v)) ≤ 1 + R.δ + (R.ν + R.δ) * R.X := fun s e v hs h1 => by
    rw [Real.sq_sqrt hs]; linarith
  have hne : ∀ s, 0 ≤ s → s ≠ 1 → √s ≠ 1 := fun s _ h1 h2 => h1 (Real.sqrt_eq_one.1 h2)
  have hcomb : ∀ {x y : ℝ}, x ≤ 0 → y ≤ 0 → (1 - R.q) * x + R.q * y ≤ 0 := fun hx hy => by
    have := mul_nonpos_of_nonneg_of_nonpos hq1 hx
    have := mul_nonpos_of_nonneg_of_nonpos hq0 hy
    linarith
  have hcomb' : ∀ {x y : ℝ}, x < 0 → y < 0 → (1 - R.q) * x + R.q * y < 0 := fun {x y} hx hy => by
    rcases hq0.eq_or_lt with h1 | h1
    · rw [← h1]; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hq1 hx.le
      have := mul_neg_of_pos_of_neg h1 hy
      linarith
  rcases le_or_gt 1 R.ν with hν1 | hν1
  · -- vaccination at least as fast as the average recovery
    have hS := isStorage_p hα hγ0 hδ hκ hν1
    refine good_of_storage hR hδ hr hγ hS hS fun s e v hs he hv h1 h2 => ?_
    have ho : R.out 1 0 (-((R.ν - 1) / (1 + R.δ))) s e v
        = R.zh s e v - (R.ν - 1) / (1 + R.δ) * (R.X * (√s ^ 2 - 1)) := by
      rw [Real.sq_sqrt hs]; unfold out; ring
    have hc := common_eq_p (ν := R.ν) (X := R.X) (g := √s) (M := R.E * e + R.Y * v) hδ
    have hz' : -(R.X * (√s ^ 2 - 1) + (R.E * e + R.Y * v) - 1) = R.zh s e v := by
      rw [Real.sq_sqrt hs, hz]
    rw [hz', ← ho] at hc
    have hb2 : (0 : ℝ) ≤ R.δ * R.X / (1 + R.δ) := by positivity
    have l0 := loss₀_neg hδ hν hX (by positivity) (Real.sqrt_nonneg s) he hb2 (hbound s hs h2)
      (htot s e v hs h1) hc
    have l1 := loss₁_neg hδ hν hX hE hY hEY (Real.sqrt_nonneg s) he hv hb2
      (by rw [zero_mul]; positivity) (hbound s hs h2) (htot s e v hs h1) hc
    exact ⟨hcomb l0.1 l1.1, fun hs1 => hcomb' (l0.2 (hne s hs hs1)) (l1.2 (hne s hs hs1))⟩
  · replace h := h.resolve_left (not_le.2 hν1)
    have hS := isStorage_z hα hγ0 hδ hκ hν1
    obtain ⟨b₁, hb₁⟩ : ∃ b, b = R.ν * R.X / (1 + R.δ) := ⟨_, rfl⟩
    obtain ⟨b₂, hb₂⟩ : ∃ b, b = R.δ * R.X / (1 + R.δ) := ⟨_, rfl⟩
    have h1 : 0 ≤ b₁ := by rw [hb₁]; positivity
    have h2 : 0 < b₂ := by rw [hb₂]; positivity
    have hm : R.δ * R.X / (1 + R.δ) * (1 - R.ν) ≤ R.δ * R.X / (1 + R.δ) := by
      rw [← hb₂]; linarith [mul_nonneg h2.le hν]
    have hz' : ∀ s e v, 0 ≤ s → -(R.X * (√s ^ 2 - 1) + (R.E * e + R.Y * v) - 1) = R.zh s e v :=
      fun s e v hs => by rw [Real.sq_sqrt hs, hz]
    have ho : ∀ s e v, R.out 1 0 0 s e v = R.zh s e v := fun s e v => by unfold out; ring
    have l0 : ∀ s e v, 0 ≤ s → 0 < e → 0 < v →
        R.δ * (R.X * s + (R.E * e + R.Y * v)) ≤ (R.ν + R.δ) * R.X₀ → R.X * s ≤ R.X₀ →
        loss₀ R.δ R.ν R.X √s e (R.zh s e v) (R.zh s e v) ≤ 0
          ∧ (√s ≠ 1 → loss₀ R.δ R.ν R.X √s e (R.zh s e v) (R.zh s e v) < 0) :=
      fun s e v hs he hv h1 h2 => by
        have hc' := common_eq_z (ν := R.ν) (X := R.X) (g := √s) (M := R.E * e + R.Y * v) hδ
        rw [hz' s e v hs] at hc'
        exact loss₀_neg hδ hν hX (by positivity) (Real.sqrt_nonneg s) he hm (hbound s hs h2)
          (htot s e v hs h1) hc'
    -- `G ^ 2 = R0`
    obtain ⟨G, hG⟩ : ∃ G, G = √(R.X₀ / R.X) := ⟨_, rfl⟩
    have hG0 : 0 ≤ G := hG ▸ Real.sqrt_nonneg _
    have hG2 : (G ^ 2 - 1) * (b₁ + b₂) = 1 := by
      rw [hG, Real.sq_sqrt (div_pos (hX.trans hXlt) hX).le, hb₁, hb₂]
      field_simp
      linarith
    rcases le_or_gt (b₂ * (1 - R.ν) * (G + 1)) (2 * (b₁ + b₂)) with hC | hC
    · refine good_of_storage hR hδ hr hγ hS hS fun s e v hs he hv h1 h2 => ?_
      have hsG : √s ≤ G := by
        rw [hG]
        exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hX]; linarith)
      have hC' : R.δ * R.X / (1 + R.δ) * (1 - R.ν) * (√s + 1)
          ≤ 2 * (R.ν * R.X / (1 + R.δ) + R.δ * R.X / (1 + R.δ)) := by
        rw [← hb₁, ← hb₂]
        refine le_trans (mul_le_mul_of_nonneg_left (by linarith) ?_) hC
        exact mul_nonneg (by rw [hb₂]; positivity) (by linarith)
      have hc' := common_eq_z (ν := R.ν) (X := R.X) (g := √s) (M := R.E * e + R.Y * v) hδ
      rw [hz' s e v hs] at hc'
      have l0 := l0 s e v hs he hv h1 h2
      have l1 := loss₁_neg hδ hν hX hE hY hEY (Real.sqrt_nonneg s) he hv hm hC' (hbound s hs h2)
        (htot s e v hs h1) hc'
      unfold loss
      rw [ho]
      exact ⟨hcomb l0.1 l1.1, fun hs1 => hcomb' (l0.2 (hne s hs hs1)) (l1.2 (hne s hs hs1))⟩
    · -- large `R0`
      have h4 : b₁ ≤ 1 / 4 := by
        have t1 : 2 * (b₁ + b₂) < b₂ * (G + 1) := by
          have := mul_nonneg (mul_nonneg h2.le hν) (by linarith : 0 ≤ G + 1)
          linarith
        have t2 : 2 * b₁ + b₂ < b₂ * G := by linarith
        have t3 : (2 * b₁ + b₂) ^ 2 < (b₂ * G) ^ 2 := pow_lt_pow_left₀ t2 (by positivity) two_ne_zero
        have t4 : 4 * b₁ * (b₁ + b₂) < b₂ ^ 2 * (G ^ 2 - 1) := by linarith
        have t5 : 4 * b₁ * (b₁ + b₂) * (b₁ + b₂) < b₂ ^ 2 := by
          have := mul_lt_mul_of_pos_right t4 (by positivity : 0 < b₁ + b₂)
          have t6 : b₂ ^ 2 * (G ^ 2 - 1) * (b₁ + b₂) = b₂ ^ 2 := by linear_combination b₂ ^ 2 * hG2
          linarith
        by_contra! t6
        have t7 : b₂ ^ 2 ≤ (b₁ + b₂) * (b₁ + b₂) := by nlinarith
        have t8 : (b₁ + b₂) * (b₁ + b₂) ≤ 4 * b₁ * ((b₁ + b₂) * (b₁ + b₂)) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have hS' := isStorage_star hα hγ0 hδ hκ h
      refine good_of_storage hR hδ hr hγ hS hS' fun s e v hs he hv h1 h2 => ?_
      have l0 := l0 s e v hs he hv h1 h2
      have hT : R.out ((R.ν + R.δ) / (1 + R.δ)) ((R.ν - 1) / (1 + R.δ) * ((R.α + R.γ) / R.α)) 0 s e v
          = (R.ν + R.δ) / (1 + R.δ) * R.zh s e v + (R.ν - 1) / (1 + R.δ) * (v - 1) := by
        have : (R.α + R.γ) / R.α * R.yh v = v - 1 := by
          unfold yh
          rw [div_mul_eq_mul_div, div_eq_iff hα.ne']
          linear_combination (v - 1) * hYα
        unfold out
        rw [mul_assoc, this]; ring
      have l1 := loss₁_neg' hδ hν hν1.le hX hE hY hEY (Real.sqrt_nonneg s) he hv (hb₁ ▸ h4)
        (hbound s hs h2) (htot s e v hs h1) (hz' s e v hs).symm hT
      unfold loss
      rw [ho]
      exact ⟨hcomb l0.1 l1.1, fun hs1 => hcomb' (l0.2 (hne s hs hs1)) (l1.2 (hne s hs hs1))⟩

/-- **The passivity case**, in arbitrary units. -/
theorem good_of_fast (hR : R.Valid) (hδ : 0 < R.δ) (hγκ : R.γ ≤ R.κ)
    (h : (R.α + R.κ) * R.E ≤ R.ν * (R.E + R.Y)
      ∨ (R.γ - R.ν) * (R.α + R.κ - R.ν) ≤ R.δ * (R.κ - R.ν)) : R.Good := by
  have hE := hR.E_pos
  have hY := hR.Y_pos
  have hr := hR.r_pos
  have hN : 0 < R.E + R.Y := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = (R.α + R.κ) * R.E / (R.E + R.Y) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcN : c * (R.E + R.Y) = (R.α + R.κ) * R.E := by rw [hc]; field_simp
  refine Good.of_scale hR.X_pos hc0 hN (good_normal (hR.scale hc0 hN)
    (div_pos hδ hc0) (div_le_div_of_nonneg_right hγκ hc0.le) ?_ ?_ ?_)
  · simp only [scale]; field_simp
  · simp only [scale]; field_simp; linarith
  · refine h.imp (fun h => ?_) fun h => ?_
    · simp only [scale]
      rw [one_le_div hc0, ← mul_le_mul_iff_left₀ hN]
      linarith
    · simp only [scale]
      have h1 : c * (R.α + R.γ) = R.γ * (R.α + R.κ) := by
        have h2 : (R.α + R.γ) * R.E = R.γ * (R.E + R.Y) := by linear_combination hR.eq_Y
        have h3 : c * (R.α + R.γ) * (R.E + R.Y) = R.γ * (R.α + R.κ) * (R.E + R.Y) := by
          linear_combination (R.α + R.γ) * hcN + (R.α + R.κ) * h2
        exact mul_right_cancel₀ hN.ne' h3
      have h4 : (R.α / c + R.γ / c) * (1 - R.ν / c) = (R.α + R.γ) * (c - R.ν) / c ^ 2 := by
        field_simp
      have h5 : (R.κ / c - R.ν / c) * (R.ν / c + R.δ / c) = (R.κ - R.ν) * (R.ν + R.δ) / c ^ 2 := by
        field_simp
      rw [h4, h5]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end SIRS.VaccinatedStages.Rates
