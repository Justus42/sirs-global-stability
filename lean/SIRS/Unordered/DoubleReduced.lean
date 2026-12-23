module

public import SIRS.Unordered.DoubleCases

@[expose] public section

/-!
# The loss of one city in terms of ratios, under condition (Z)

`redE` is the loss as a function of `p = x / x*`, of the rescaled weighted size `ω` of the city and of
`s = z / (z* (1 + ω))`. `redE_pos` says that it is positive away from the equilibrium. For `g ≥ 0` this is
`Cell.loss_pos`. For `g < 0` one rescales to a city with `g = 0`.
-/

open Set

namespace SIRS.Unified.Unordered.Double

/-- The loss, with `G = max g 0`. -/
noncomputable def redE (g G gx κ c k ε θ p ω s : ℝ) : ℝ :=
  (1 + θ * (1 + g + κ)) * (1 / p - 1 + Real.log p) + (gx - g + k * θ * gx) * (p - 1 - Real.log p)
    - ((1 + ω) * s - 1) * (1 - 1 / p) + c * ω * (ω + κ * (p - 1))
    + (1 + ω) / (1 + ω + G) * ((1 - 1 / s) * ((1 + ω) * s - (1 + g + ω - g * p))
      + ε * (ω + κ * (p - 1)) * (G / (1 + ω + G) * (s - 1) - (1 + G / (1 + ω + G)) * Real.log s))

theorem redE_pos_of_nonneg {g gx κ c k ε θ p ω s : ℝ} (hk1 : 1 < k) (hk2 : k ≤ 2) (hg : 0 ≤ g)
    (hgx : 0 < gx) (hy0 : gx < 1 + g) (hy1 : g ≤ gx) (hκ : κ = (k - 1) * gx)
    (hc : c * ((k - 1) * (1 + g - gx + k * gx)) = k)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 4 * ε ≤ θ * (1 - ε) ^ 2) (hp : 0 < p) (hs : 0 < s)
    (hlo : -((k - 1) * (1 + g - gx)) ≤ k * ω) (hup : ω ≤ κ) (hx : gx * p ≤ 1 + g + ω) :
    0 < redE g g gx κ c k ε θ p ω s ∨ (p = 1 ∧ ω = 0 ∧ s = 1) := by
  obtain ⟨q, hq⟩ : ∃ q, q = √p := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.2 hp
  have hq2 : q ^ 2 = p := by rw [hq]; exact Real.sq_sqrt hp.le
  have hN : 0 < 1 + g + ω := (mul_pos hgx hp).trans_le hx
  have hb : 0 < 1 + g - gx + k * gx := by nlinarith
  have hM : 1 + g + ω = 1 + ω + g := by ring
  have C : Cell k g gx (1 + g - gx) κ ω (1 + ω) (1 + g + ω) (1 + g) (c * κ) c (g / (1 + g + ω))
      ((1 + ω) / (1 + g + ω)) q q⁻¹ (Real.log q) (1 + g + ω - g * q ^ 2)
      (ω + κ * (q ^ 2 - 1)) :=
    { k_gt := hk1, k_le := hk2, g_nonneg := hg, gx_pos := hgx, y_pos := by linarith,
      y_le := by linarith, eq_Y := rfl, eq_y := by ring, eq_κ := hκ, eq_M := rfl, eq_N := rfl,
      eq_α := by rw [hκ]; linear_combination gx * hc
      eq_c := rfl, eq_ξ := div_mul_cancel₀ _ hN.ne', eq_K := div_mul_cancel₀ _ hN.ne',
      q_pos := hq0, eq_v := mul_inv_cancel₀ hq0.ne', eq_t := rfl, eq_m := rfl, eq_Q := rfl,
      lower := hlo, upper := hup, x_le := by rw [hq2]; exact hx }
  have h1 := C.loss_pos hε0 hε1 hθ (Real.log (s / q))
  have hsq : 0 < s / q := div_pos hs hq0
  have hlogs : Real.log s = Real.log q + Real.log (s / q) := by
    rw [Real.log_div hs.ne' hq0.ne']; ring
  have hlogp : Real.log p = 2 * Real.log q := by rw [← hq2, Real.log_pow]; push_cast; ring
  have key : lossF g gx ω (c * κ) c ((1 + ω) / (1 + g + ω)) q q⁻¹ (Real.log q)
      + θ * gain k gx κ (1 + g) q q⁻¹ (Real.log q)
      + lossL (g / (1 + g + ω)) ((1 + ω) / (1 + g + ω)) (1 + g + ω - g * q ^ 2)
        (ω + κ * (q ^ 2 - 1)) ε q q⁻¹ (Real.log q) (Real.log (s / q))
      = redE g g gx κ c k ε θ p ω s := by
    unfold lossF gain lossL redE
    rw [Real.exp_neg, Real.exp_log hsq, hlogs, hlogp, ← hq2, ← hM]
    generalize Real.log q = t
    generalize Real.log (s / q) = l
    field_simp
    ring
  rw [key] at h1
  refine h1.imp_right fun ⟨h2, h3, h4⟩ => ?_
  rw [h2] at hq2 h4
  refine ⟨by linarith, h3, ?_⟩
  rw [div_one] at h4
  exact Real.eq_one_of_pos_of_log_eq_zero hs h4

/-- **The loss is positive** except at the equilibrium. -/
theorem redE_pos {g gx κ c k ε θ p ω s : ℝ} (hk1 : 1 < k) (hk2 : k ≤ 2)
    (hgx : 0 < gx) (hy0 : gx < 1 + g) (hy1 : g ≤ gx) (hκ : κ = (k - 1) * gx)
    (hc : c * ((k - 1) * (1 + g - gx + k * gx)) = k)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 4 * ε ≤ θ * (1 - ε) ^ 2) (hp : 0 < p) (hs : 0 < s)
    (hlo : -((k - 1) * (1 + g - gx)) ≤ k * ω) (hup : ω ≤ κ) (hx : gx * p ≤ 1 + g + ω) :
    0 < redE g (max g 0) gx κ c k ε θ p ω s ∨ (p = 1 ∧ ω = 0 ∧ s = 1) := by
  rcases le_or_gt 0 g with hg | hg
  · rw [max_eq_left hg]
    exact redE_pos_of_nonneg hk1 hk2 hg hgx hy0 hy1 hκ hc hε0 hε1 hθ hp hs hlo hup hx
  rw [max_eq_right hg.le]
  -- divide by `Y = 1 + g`
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = 1 + g := ⟨_, rfl⟩
  have hY : 0 < Y := by linarith
  have hN : 0 < Y + ω := by rw [hYdef]; exact (mul_pos hgx hp).trans_le hx
  have hM : 0 < 1 + ω := by linarith
  have h1 := redE_pos_of_nonneg (g := 0) (gx := gx / Y) (κ := κ / Y) (c := c * Y) (k := k) (ε := ε)
    (θ := θ) (p := p) (ω := ω / Y) (s := s) hk1 hk2 le_rfl (div_pos hgx hY)
    (by rw [add_zero, div_lt_one hY]; linarith) (div_pos hgx hY).le
    (by rw [hκ]; ring)
    (by
      have e1 : c * Y * ((k - 1) * (1 + 0 - gx / Y + k * (gx / Y)))
          = c * ((k - 1) * (Y - gx + k * gx)) := by field_simp; ring
      rw [e1, hYdef, hc])
    hε0 hε1 hθ hp hs
    (by
      have e1 : k * (ω / Y) = k * ω / Y := by ring
      have e2 : -((k - 1) * (1 + 0 - gx / Y)) = -((k - 1) * (Y - gx)) / Y := by field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by rw [hYdef]; exact hlo) hY.le)
    (div_le_div_of_nonneg_right hup hY.le)
    (by
      have e1 : gx / Y * p = gx * p / Y := by ring
      have e2 : 1 + 0 + ω / Y = (Y + ω) / Y := by field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by rw [hYdef]; exact hx) hY.le)
  have key : redE g 0 gx κ c k ε θ p ω s = -g * (s / p + p / s - 2)
      + Y * redE 0 0 (gx / Y) (κ / Y) (c * Y) k ε θ p (ω / Y) s := by
    have hg' : g = Y - 1 := by linarith
    have hM' : 1 + ω / Y ≠ 0 := by
      have : 1 + ω / Y = (Y + ω) / Y := by field_simp
      rw [this]; positivity
    unfold redE
    simp only [add_zero]
    rw [div_self hM.ne', div_self hM', hg']
    simp only [zero_div, zero_mul, add_zero, zero_sub, sub_zero, one_mul]
    generalize Real.log p = lp
    generalize Real.log s = ls
    field_simp
    ring
  have h2 : 0 ≤ s / p + p / s - 2 := by
    have : s / p + p / s - 2 = (s - p) ^ 2 / (s * p) := by field_simp; ring
    rw [this]; positivity
  have h3 := mul_nonneg (by linarith : 0 ≤ -g) h2
  rw [key]
  rcases h1 with h1 | ⟨h4, h5, h6⟩
  · exact Or.inl (by linarith [mul_pos hY h1])
  · exact Or.inr ⟨h4, by rwa [div_eq_zero_iff, or_iff_left hY.ne'] at h5, h6⟩

end SIRS.Unified.Unordered.Double
