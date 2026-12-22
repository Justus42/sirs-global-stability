module

public import Mathlib

@[expose] public section

/-!
# Two stages of immunity: the inequality for one city

`city_pos` and `cityLoss_one`: the quantity `cityLoss`, by which the function `V` of
`SIRS/ImmuneStages/LyapunovV.lean` decreases in one city up to a positive factor, is zero at the
equilibrium and positive at every other state with positive fractions.

The variables, for a city with equilibrium `(X, Y, Z₁, Z₂)`, `M = Z₁ + Z₂`, `N = Y + M` and state
`(X s, Y v, Z₁ u₁, Z₂ u)`: `t = Y v / N`, `p = M u₁ / N`, `y = M u / N`, `ζ = Z₁ / M`,
`q = 1 - 1 / s`. Then `(1 - q * t) / (1 - q)` is the number `c` of `cityLoss`, and with

  `A ζ = t + ζ * p + (1 - ζ) * y`,   `D = 1 - (1 - q) * A ζ`,
  `B p = y - 1 - t - 2 * p + 2 * √(t + p ^ 2 / y)`

the loss is at least `N * g ζ`, where `q * g ζ = q * ζ * B p + D * (log c - q * y)`. As a function
of `ζ` this is affine. So it is enough to look at `ζ = 0` (`end_zero`), at `ζ = 1` (`end_one`) and
at the `ζ` with `A ζ = 1` (`end_mid`).
-/

namespace SIRS.ImmuneStages

/-- The function `B`. -/
noncomputable def rootB (t y p : ℝ) : ℝ := y - 1 - t - 2 * p + 2 * √(t + p ^ 2 / y)

/-! ### Two inequalities for logarithms -/

/-- `log ((1 - q t) / (1 - q)) > q (1 - t)`. -/
theorem lt_log_quot {q t : ℝ} (hq : q < 1) (hq0 : q ≠ 0) (ht : 0 < t) (ht1 : t < 1) :
    q * (1 - t) < Real.log ((1 - q * t) / (1 - q)) := by
  have h1 : 0 < 1 - q := sub_pos.2 hq
  have h2 : 0 < 1 - q * t := by nlinarith
  have h3 := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  refine lt_of_lt_of_le ?_ h3
  have h4 : 1 - ((1 - q * t) / (1 - q))⁻¹ - q * (1 - t)
      = q ^ 2 * (t * (1 - t)) / (1 - q * t) := by
    field_simp
    ring
  have h5 : 0 < q ^ 2 * (t * (1 - t)) / (1 - q * t) :=
    div_pos (mul_pos (by positivity) (mul_pos ht (sub_pos.2 ht1))) h2
  linarith

/-- `S + 2 / √S ≥ 3`, in a form without fractions. -/
theorem am_gm {S r : ℝ} (hr : 0 < r) (hS : r ^ 2 * S = 1) : 0 ≤ S - 3 + 2 * r := by
  have h1 : r ^ 2 * (S - 3 + 2 * r) = (r - 1) ^ 2 * (2 * r + 1) := by linear_combination hS
  have h2 : 0 ≤ r ^ 2 * (S - 3 + 2 * r) := h1 ▸ mul_nonneg (sq_nonneg _) (by linarith)
  exact nonneg_of_mul_nonneg_right h2 (by positivity)

/-- The polynomial inequality behind `rootB_add_log`. With `k = 1 - t` and `w = √(m / k)` it says
`(t w ^ 2 + k a) (k + t a) (t + k w ^ 2) ≥ a w ^ 2`. -/
theorem poly_ge {t k a w : ℝ} (ht : 0 < t) (hk : 0 < k) (htk : t + k = 1) (ha : 0 < a)
    (hw : 0 < w) (h : a ≠ 1 ∨ w ≠ 1) :
    a * w ^ 2 < (t * w ^ 2 + k * a) * (k + t * a) * (t + k * w ^ 2) := by
  have hk' : k = 1 - t := by linarith
  have e1 : (t * w ^ 2 + k * a) * (k + t * a) = t * k * (w - a) ^ 2 + a * (t * w + k) ^ 2 := by
    subst hk'; ring
  have e2 : t + k * w ^ 2 = (t + k * w) ^ 2 + t * k * (w - 1) ^ 2 := by subst hk'; ring
  have e3 : (t + k * w) * (t * w + k) = w + t * k * (w - 1) ^ 2 := by subst hk'; ring
  have htk0 := mul_pos ht hk
  have h1 : w ^ 2 ≤ ((t + k * w) * (t * w + k)) ^ 2 := by
    rw [e3]
    exact pow_le_pow_left₀ hw.le (le_add_of_nonneg_right (by positivity)) 2
  have h2 : (t * w ^ 2 + k * a) * (k + t * a) * (t + k * w ^ 2)
      = t * k * (w - a) ^ 2 * (t + k * w ^ 2)
        + a * (t * w + k) ^ 2 * (t * k * (w - 1) ^ 2)
        + a * ((t + k * w) * (t * w + k)) ^ 2 := by
    rw [e1, e2]; ring
  have h3 := mul_le_mul_of_nonneg_left h1 ha.le
  have h4 : 0 < t * k * (w - a) ^ 2 * (t + k * w ^ 2)
      + a * (t * w + k) ^ 2 * (t * k * (w - 1) ^ 2) := by
    by_cases hw1 : w = 1
    · have ha1 : w - a ≠ 0 := by
        rw [hw1]
        exact sub_ne_zero.2 (Ne.symm (h.resolve_right (not_not.2 hw1)))
      exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · have := sub_ne_zero.2 hw1
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  linarith

/-- **Second auxiliary inequality** (Hilfssatz 2): `B (1 - t) + log c ≥ q y`, and equality holds
only for `q = 0`, `y = 1 - t`. -/
theorem rootB_add_log {q t y : ℝ} (hq : q < 1) (ht : 0 < t) (ht1 : t < 1) (hy : 0 < y)
    (h : q ≠ 0 ∨ y ≠ 1 - t) :
    0 < rootB t y (1 - t) + (Real.log ((1 - q * t) / (1 - q)) - q * y) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - t := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - q := ⟨_, rfl⟩
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < 1 - q * t := by
    have : 1 - q * t = k + t * a := by rw [hk, ha]; ring
    rw [this]; positivity
  have hQ : 0 < t + k ^ 2 / y := by positivity
  -- the logarithm of `Q c`
  have h1 : k - y * a < Real.log ((t + k ^ 2 / y) * ((1 - q * t) / a)) := by
    have hm : 0 < y * a := mul_pos hy ha0
    have hw : 0 < √(y * a / k) := Real.sqrt_pos.2 (div_pos hm hk0)
    have hw2 : k * √(y * a / k) ^ 2 = y * a := by
      rw [Real.sq_sqrt (div_pos hm hk0).le]; field_simp
    have hne : a ≠ 1 ∨ √(y * a / k) ≠ 1 := by
      by_contra! hcon
      rw [hcon.2, hcon.1] at hw2
      exact h.elim (fun h => h (by linarith [hcon.1])) fun h => h (by linarith)
    have h2 := poly_ge ht hk0 (by linarith) ha0 hw hne
    obtain ⟨w, hwdef⟩ : ∃ w, w = √(y * a / k) := ⟨_, rfl⟩
    rw [← hwdef] at h2 hw2 hw
    have h3 : 0 < t + y * a := by positivity
    have h4 : 1 < (t + k ^ 2 / y) * ((1 - q * t) / a) * (t + y * a) := by
      have h5 : (t + k ^ 2 / y) * ((1 - q * t) / a) * (t + y * a)
          = k * ((t * w ^ 2 + k * a) * (k + t * a) * (t + k * w ^ 2)) / (y * a * a) := by
        have h6 : 1 - q * t = k + t * a := by rw [hk, ha]; ring
        have h7 : k * ((t * w ^ 2 + k * a) * (k + t * a) * (t + k * w ^ 2))
            = (t * (k * w ^ 2) + k ^ 2 * a) * (k + t * a) * (t + k * w ^ 2) := by ring
        rw [h6, h7, hw2]
        field_simp
      rw [h5, one_lt_div (by positivity)]
      calc y * a * a = k * (a * w ^ 2) := by rw [← hw2]; ring
        _ < _ := mul_lt_mul_of_pos_left h2 hk0
    have h5 : 0 < (t + k ^ 2 / y) * ((1 - q * t) / a) := mul_pos hQ (div_pos hc0 ha0)
    have h6 := Real.log_lt_log one_pos h4
    rw [Real.log_one, Real.log_mul h5.ne' h3.ne'] at h6
    have h7 := Real.log_le_sub_one_of_pos h3
    linarith
  rw [Real.log_mul hQ.ne' (div_pos hc0 ha0).ne'] at h1
  -- `2 √Q ≥ 2 + log Q`
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hQ)
  rw [Real.log_sqrt hQ.le] at h2
  have h3 : y * a = y - q * y := by rw [ha]; ring
  rw [rootB, ← hk, ← ha]
  linarith

/-! ### The function `B` -/

/-- **First auxiliary inequality** (Hilfssatz 1). If `t + y - ζ * (y - p) = 1`, then `1 - t` lies
between `y` and `p`. Since `B` is convex and `B y = -(√(t + y) - 1) ^ 2 ≤ 0`, this gives
`B (1 - t) ≤ ζ * B p`. -/
theorem rootB_convex {t y p ζ : ℝ} (ht : 0 < t) (hy : 0 < y) (hp : 0 < p) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hA : t + ζ * p + (1 - ζ) * y = 1) : rootB t y (1 - t) ≤ ζ * rootB t y p := by
  have hk : 1 - t = (1 - ζ) * y + ζ * p := by linarith
  have h1 : 0 < t + p ^ 2 / y := by positivity
  have h2 : 0 < t + y := by positivity
  have s1 := Real.sq_sqrt h1.le
  have s2 := Real.sq_sqrt h2.le
  have r1 := Real.sqrt_pos.2 h1
  have r2 := Real.sqrt_pos.2 h2
  have hζ' : 0 ≤ 1 - ζ := by linarith
  -- Cauchy-Schwarz
  have hcs : t + p ≤ √(t + p ^ 2 / y) * √(t + y) := by
    rw [← Real.sqrt_mul h1.le]
    refine Real.le_sqrt_of_sq_le ?_
    have : (t + p ^ 2 / y) * (t + y) - (t + p) ^ 2 = t * (y - p) ^ 2 / y := by
      field_simp
      ring
    have : 0 ≤ t * (y - p) ^ 2 / y := by positivity
    linarith
  have hconv : √(t + (1 - t) ^ 2 / y) ≤ (1 - ζ) * √(t + y) + ζ * √(t + p ^ 2 / y) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : ((1 - ζ) * √(t + y) + ζ * √(t + p ^ 2 / y)) ^ 2
        = (1 - ζ) ^ 2 * (t + y) + ζ ^ 2 * (t + p ^ 2 / y)
          + 2 * (ζ * (1 - ζ)) * (√(t + p ^ 2 / y) * √(t + y)) := by
      linear_combination (1 - ζ) ^ 2 * s2 + ζ ^ 2 * s1
    have h4 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * (ζ * (1 - ζ)))
    have h5 : t + (1 - t) ^ 2 / y = (1 - ζ) ^ 2 * (t + y) + ζ ^ 2 * (t + p ^ 2 / y)
        + 2 * (ζ * (1 - ζ)) * (t + p) := by
      rw [hk]
      field_simp
      ring
    rw [h3, h5]
    linarith
  have h6 : 0 ≤ (1 - ζ) * (√(t + y) - 1) ^ 2 := by positivity
  have h7 : (1 - ζ) * (√(t + y) - 1) ^ 2 = (1 - ζ) * (t + y + 1 - 2 * √(t + y)) := by
    linear_combination (1 - ζ) * s2
  rw [h7] at h6
  unfold rootB
  linarith

/-- `√(t + p² / y) ≥ (t + p) r` for `r = 1 / √(t + y)`. -/
theorem root_ge {t y p r : ℝ} (ht : 0 < t) (hy : 0 < y) (hr : r ^ 2 * (t + y) = 1) :
    (t + p) * r ≤ √(t + p ^ 2 / y) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : (t + p) ^ 2 ≤ (t + p ^ 2 / y) * (t + y) := by
    have : (t + p ^ 2 / y) * (t + y) - (t + p) ^ 2 = t * (y - p) ^ 2 / y := by
      field_simp
      ring
    have : 0 ≤ t * (y - p) ^ 2 / y := by positivity
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
  calc ((t + p) * r) ^ 2 = (t + p) ^ 2 * r ^ 2 := by ring
    _ ≤ _ := h2
    _ = (t + p ^ 2 / y) * (r ^ 2 * (t + y)) := by ring
    _ = _ := by rw [hr, mul_one]

/-! ### The three values of `ζ` -/

/-- The case `ζ = 0`. -/
theorem end_zero {q t y : ℝ} (hq : q < 1) (hq0 : q ≠ 0) (ht : 0 < t) (hy : 0 < y)
    (h : 0 < q * (1 - (t + y))) :
    0 < Real.log ((1 - q * t) / (1 - q)) - q * y := by
  have h1 : 0 < 1 - q := sub_pos.2 hq
  rcases lt_or_ge t 1 with ht1 | ht1
  · have h2 := lt_log_quot hq hq0 ht ht1
    linarith
  · have hqn : q < 0 := by
      by_contra! hcon
      have := mul_nonneg hcon (by linarith : 0 ≤ t + y - 1)
      linarith
    have h2 : 0 ≤ Real.log ((1 - q * t) / (1 - q)) := by
      refine Real.log_nonneg ((one_le_div h1).2 ?_)
      have := mul_nonneg (neg_nonneg.2 hqn.le) (sub_nonneg.2 ht1)
      linarith
    have := mul_pos (neg_pos.2 hqn) hy
    linarith

/-- The case `A ζ = 1`. -/
theorem end_mid {q t y p ζ : ℝ} (hq : q < 1) (hq0 : q ≠ 0) (ht : 0 < t) (hy : 0 < y) (hp : 0 < p)
    (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hA : t + ζ * p + (1 - ζ) * y = 1) :
    0 < ζ * rootB t y p + (Real.log ((1 - q * t) / (1 - q)) - q * y) := by
  have ht1 : t < 1 := by
    rcases hζ.eq_or_lt with h | h
    · rw [← h] at hA; linarith
    · have := mul_pos h hp
      have := mul_nonneg (sub_nonneg.2 hζ1) hy.le
      linarith
  have h1 := rootB_add_log hq ht ht1 hy (Or.inl hq0)
  have h2 := rootB_convex ht hy hp hζ hζ1 hA
  linarith

/-- The case `ζ = 1`. -/
theorem end_one {q t y p : ℝ} (hq : q < 1) (hq0 : q ≠ 0) (ht : 0 < t) (hy : 0 < y) (hp : 0 < p)
    (h : 0 < q * (1 - (t + p))) :
    0 ≤ rootB t y p
      + (1 - (1 - q) * (t + p)) / q * (Real.log ((1 - q * t) / (1 - q)) - q * y) := by
  have h1 : 0 < 1 - q := sub_pos.2 hq
  have hS : 0 < t + y := by positivity
  obtain ⟨r, hr, hrS⟩ : ∃ r, 0 < r ∧ r ^ 2 * (t + y) = 1 := ⟨(√(t + y))⁻¹,
    inv_pos.2 (Real.sqrt_pos.2 hS), by
      rw [inv_pow, Real.sq_sqrt hS.le, inv_mul_cancel₀ hS.ne']⟩
  have hroot := root_ge (p := p) ht hy hrS
  have hamgm := am_gm hr hrS
  have hψ : 0 < t + p := by positivity
  rcases lt_or_ge t 1 with ht1 | ht1
  · -- `t < 1`
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log ((1 - q * t) / (1 - q)) - q * y := ⟨_, rfl⟩
    have h2 := lt_log_quot hq hq0 ht ht1
    have h3 : (1 - (1 - q) * (t + p)) / q * Λ = (t + p) * Λ + q * (1 - (t + p)) * (Λ / q ^ 2) := by
      field_simp
      ring
    -- `Λ ≥ q (1 - t - y)`
    have h4 : (1 - (t + p)) * (1 - t - y) ≤ q * (1 - (t + p)) * (Λ / q ^ 2) := by
      have h5 : q * (1 - (t + p)) * (Λ / q ^ 2)
          = q * (1 - (t + p)) * ((Λ - q * (1 - t - y)) / q ^ 2) + (1 - (t + p)) * (1 - t - y) := by
        field_simp
        ring
      have h6 : 0 ≤ q * (1 - (t + p)) * ((Λ - q * (1 - t - y)) / q ^ 2) :=
        mul_nonneg h.le (div_nonneg (by rw [hΛ]; linarith) (sq_nonneg q))
      linarith
    rw [← hΛ, h3]
    -- it remains to show `(t + p) * (t + y - 3 + Λ) + 2 * √(t + p² / y) ≥ 0`
    suffices h7 : 0 ≤ (t + p) * (t + y - 3 + Λ) + 2 * √(t + p ^ 2 / y) by
      unfold rootB
      linarith
    rcases le_or_gt 0 Λ with hΛ0 | hΛ0
    · have h8 := mul_nonneg hψ.le hΛ0
      have h9 := mul_nonneg hψ.le hamgm
      linarith
    · -- here `y - (1 - t)` has the sign of `q`
      have hy1 : 0 < q * (t + y - 1) := by rw [hΛ] at hΛ0; linarith
      have hsq : (t + p) ^ 2 * (y - (1 - t)) ^ 2 ≤ (y - p) ^ 2 := by
        have e1 : (y - p) ^ 2 - (t + p) ^ 2 * (y - (1 - t)) ^ 2
            = (t + y) * (1 - (t + p)) * ((y - p) + (t + p) * (y - (1 - t))) := by ring
        have e2 : (y - p) + (t + p) * (y - (1 - t))
            = (t + y) * (1 - (t + p)) + 2 * ((t + p) * (t + y - 1)) := by ring
        have e3 : 0 < (1 - (t + p)) * (t + y - 1) := by
          have := mul_pos h hy1
          have e4 : q * (1 - (t + p)) * (q * (t + y - 1))
              = q ^ 2 * ((1 - (t + p)) * (t + y - 1)) := by ring
          rw [e4] at this
          exact pos_of_mul_pos_right this (sq_nonneg q)
        have e5 : (t + y) * (1 - (t + p)) * ((t + y) * (1 - (t + p)) + 2 * ((t + p) * (t + y - 1)))
            = ((t + y) * (1 - (t + p))) ^ 2
              + 2 * (t + y) * (t + p) * ((1 - (t + p)) * (t + y - 1)) := by ring
        have e6 : 0 ≤ ((t + y) * (1 - (t + p))) ^ 2
              + 2 * (t + y) * (t + p) * ((1 - (t + p)) * (t + y - 1)) := by positivity
        rw [← e5, ← e2, ← e1] at e6
        linarith
      have h8 : (t + p) * √(t + (1 - t) ^ 2 / y) ≤ √(t + p ^ 2 / y) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have e1 : (t + y) * ((t + p ^ 2 / y) - (t + p) ^ 2 * (t + (1 - t) ^ 2 / y))
            = t / y * ((y - p) ^ 2 - (t + p) ^ 2 * (y - (1 - t)) ^ 2) := by
          field_simp
          ring
        have e2 : 0 ≤ t / y * ((y - p) ^ 2 - (t + p) ^ 2 * (y - (1 - t)) ^ 2) :=
          mul_nonneg (by positivity) (sub_nonneg.2 hsq)
        rw [← e1] at e2
        linarith [nonneg_of_mul_nonneg_right e2 hS]
      have h9 := rootB_add_log hq ht ht1 hy (Or.inl hq0)
      rw [← hΛ, rootB] at h9
      have h10 := mul_pos hψ h9
      linarith
  · -- `t ≥ 1`, hence `q < 0`
    obtain ⟨b, hb⟩ : ∃ b, b = -q := ⟨_, rfl⟩
    have hb0 : 0 < b := by
      rw [hb]
      by_contra! hcon
      have := mul_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ t + p - 1)
      linarith
    have hqb : q = -b := by linarith
    subst hqb
    have hbt : 0 < 1 + b * t := by positivity
    have hc : 0 < (1 - -b * t) / (1 - -b) := div_pos (by linarith) h1
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log ((1 - -b * t) / (1 - -b)) := ⟨_, rfl⟩
    have h2 : b * (t - 1) / (1 + b * t) ≤ ℓ := by
      refine le_trans (le_of_eq ?_) (hℓ ▸ Real.one_sub_inv_le_log_of_pos hc)
      have e1 : (1 - -b * t) / (1 - -b) = (1 + b * t) / (1 + b) := by congr 1 <;> ring
      have e2 : 1 + b ≠ 0 := by linarith
      rw [e1]
      field_simp
      ring
    rw [← hℓ]
    have h3 : (1 - (1 - -b) * (t + p)) / -b * (ℓ - -b * y)
        = (t + p - 1 + b * (t + p)) * (y + ℓ / b) := by
      field_simp
      ring
    have h4 : (t - 1) / (1 + b * t) ≤ ℓ / b := by
      rw [le_div_iff₀ hb0]
      refine le_trans (le_of_eq ?_) h2
      ring
    have h5 : 0 < t + p - 1 + b * (t + p) := by
      have := mul_pos hb0 hψ
      linarith
    have h6 := mul_le_mul_of_nonneg_left h4 h5.le
    rw [h3]
    rcases le_or_gt (t + p) 2 with h2ψ | h2ψ
    · have h7 : (t + p - 1) * (t - 1)
          ≤ (t + p - 1 + b * (t + p)) * ((t - 1) / (1 + b * t)) := by
        rw [← mul_div_assoc, le_div_iff₀ hbt]
        have h8 : 0 ≤ (t - 1) * (b * (t + p - t * (t + p - 1))) := by
          refine mul_nonneg (by linarith) (mul_nonneg hb0.le ?_)
          have := mul_nonneg ht.le (by linarith : 0 ≤ 2 - (t + p))
          linarith
        linarith
      have h8 := mul_nonneg hψ.le hamgm
      have h9 := mul_pos (mul_pos hb0 hψ) hy
      unfold rootB
      linarith
    · have h7 : t - 1 ≤ (t + p - 1 + b * (t + p)) * ((t - 1) / (1 + b * t)) := by
        rw [← mul_div_assoc, le_div_iff₀ hbt]
        have h8 := mul_nonneg (by linarith : 0 ≤ t - 1)
          (add_nonneg (by linarith : 0 ≤ t + p - 2) (mul_nonneg hb0.le hp.le))
        linarith
      -- compare with `t = 1`
      have hS1 : 0 < 1 + y := by positivity
      obtain ⟨r', hr', hrS'⟩ : ∃ r, 0 < r ∧ r ^ 2 * (1 + y) = 1 := ⟨(√(1 + y))⁻¹,
        inv_pos.2 (Real.sqrt_pos.2 hS1), by
          rw [inv_pow, Real.sq_sqrt hS1.le, inv_mul_cancel₀ hS1.ne']⟩
      have h8 := root_ge (p := p) one_pos hy hrS'
      have h9 : √(1 + p ^ 2 / y) ≤ √(t + p ^ 2 / y) := Real.sqrt_le_sqrt (by linarith)
      have h10 := mul_nonneg (by linarith : 0 ≤ 1 + p) (am_gm hr' hrS')
      have h11 := mul_pos (mul_pos hb0 hψ) hy
      have h12 := mul_nonneg (by linarith : 0 ≤ t - 1) hy.le
      unfold rootB
      linarith

/-- **All values of `ζ`**, by the three cases: the left-hand side is an affine function of `ζ`. -/
theorem affine_pos {q t y p ζ : ℝ} (hq : q < 1) (hq0 : q ≠ 0) (ht : 0 < t) (hy : 0 < y)
    (hp : 0 < p) (hζ : 0 < ζ) (hζ1 : ζ < 1) (h : 0 < q * (1 - (t + ζ * p + (1 - ζ) * y))) :
    0 < ζ * rootB t y p + (1 - (1 - q) * (t + ζ * p + (1 - ζ) * y)) / q
      * (Real.log ((1 - q * t) / (1 - q)) - q * y) := by
  let G : ℝ → ℝ := fun η => η * rootB t y p + (1 - (1 - q) * (t + η * p + (1 - η) * y)) / q
      * (Real.log ((1 - q * t) / (1 - q)) - q * y)
  let a : ℝ → ℝ := fun η => q * (1 - (t + η * p + (1 - η) * y))
  replace h : 0 < a ζ := h
  have h1 : 0 < 1 - q := sub_pos.2 hq
  -- where `a` vanishes
  have hmid : ∀ η, 0 ≤ η → η ≤ 1 → a η = 0 → 0 < G η := fun η h0 h2 h3 => by
    have h4 : t + η * p + (1 - η) * y = 1 := by
      linarith [(mul_eq_zero.1 h3).resolve_left hq0]
    have h5 := end_mid hq hq0 ht hy hp h0 h2 h4
    have h6 : (1 - (1 - q) * (t + η * p + (1 - η) * y)) / q = 1 := by
      rw [h4, div_eq_one_iff_eq hq0]; ring
    change 0 < η * rootB t y p + _
    rwa [h6, one_mul]
  -- a point to the left of `ζ`
  obtain ⟨η₀, hη₀, hη₀ζ, hG₀⟩ : ∃ η, 0 ≤ η ∧ η < ζ ∧ 0 < G η := by
    rcases lt_or_ge 0 (a 0) with h0 | h0
    · refine ⟨0, le_rfl, hζ, ?_⟩
      have h2 : 0 < q * (1 - (t + y)) := by
        have : a 0 = q * (1 - (t + y)) := by simp only [a]; ring
        rwa [← this]
      have h3 := end_zero hq hq0 ht hy h2
      have h4 : G 0 = (1 + (1 - q) * (q * (1 - (t + y))) / q ^ 2)
          * (Real.log ((1 - q * t) / (1 - q)) - q * y) := by
        simp only [G]
        field_simp
        ring
      rw [h4]
      exact mul_pos (add_pos_of_pos_of_nonneg one_pos (by positivity)) h3
    · have h2 : 0 < a ζ - a 0 := by linarith
      have h3 : 0 ≤ -a 0 * ζ / (a ζ - a 0) :=
        div_nonneg (mul_nonneg (by linarith) hζ.le) h2.le
      have h4 : -a 0 * ζ / (a ζ - a 0) < ζ := by
        rw [div_lt_iff₀ h2]
        linarith [mul_pos h hζ]
      refine ⟨_, h3, h4, hmid _ h3 (h4.trans hζ1).le ?_⟩
      have h5 : ∀ η, a η = a 0 + η * (a ζ - a 0) / ζ := fun η => by
        simp only [a]
        field_simp
        ring
      rw [h5, div_mul_cancel₀ _ h2.ne', mul_div_cancel_right₀ _ hζ.ne']
      ring
  -- a point to the right of `ζ`
  obtain ⟨η₁, hη₁, hη₁ζ, hG₁⟩ : ∃ η, η ≤ 1 ∧ ζ < η ∧ 0 ≤ G η := by
    rcases lt_or_ge 0 (a 1) with h0 | h0
    · refine ⟨1, le_rfl, hζ1, ?_⟩
      have h2 : t + 1 * p + (1 - 1) * y = t + p := by ring
      have h3 := end_one hq hq0 ht hy hp (by simp only [a, h2] at h0; exact h0)
      change 0 ≤ 1 * rootB t y p + (1 - (1 - q) * (t + 1 * p + (1 - 1) * y)) / q * _
      rwa [h2, one_mul]
    · have h2 : 0 < a ζ - a 1 := by linarith
      have h7 : 0 < 1 - ζ := sub_pos.2 hζ1
      have h3 : 0 ≤ -a 1 * (1 - ζ) / (a ζ - a 1) :=
        div_nonneg (mul_nonneg (by linarith) h7.le) h2.le
      have h4 : -a 1 * (1 - ζ) / (a ζ - a 1) < 1 - ζ := by
        rw [div_lt_iff₀ h2]
        linarith [mul_pos h h7]
      refine ⟨1 - -a 1 * (1 - ζ) / (a ζ - a 1), by linarith, by linarith,
        (hmid _ (by linarith) (by linarith) ?_).le⟩
      have h5 : ∀ η, a (1 - η) = a 1 + η * (a ζ - a 1) / (1 - ζ) := fun η => by
        simp only [a]
        field_simp
        ring
      rw [h5, div_mul_cancel₀ _ h2.ne', mul_div_cancel_right₀ _ h7.ne']
      ring
  have h2 : (η₁ - η₀) * G ζ = (η₁ - ζ) * G η₀ + (ζ - η₀) * G η₁ := by
    simp only [G]
    ring
  have h3 : 0 < (η₁ - η₀) * G ζ := by
    rw [h2]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hη₁ζ) hG₀)
      (mul_nonneg (sub_pos.2 hη₀ζ).le hG₁)
  exact pos_of_mul_pos_right h3 (by linarith)

/-! ### The inequality for one city -/

/-- The quantity by which `V` decreases in one city, up to a positive factor. The state is
`(X * s, Y * v, Z₁ * u₁, Z₂ * u)`. -/
noncomputable def cityLoss (Y Z₁ Z₂ s v u₁ u : ℝ) : ℝ :=
  Real.log (1 + (s - 1) * (1 - Y * v / (Y + Z₁ + Z₂)))
    - (Z₁ + Z₂) / (Y + Z₁ + Z₂) * ((1 - 1 / s) * u)
    + Z₁ * ((1 - 1 / u) * (u - u₁)) + Y * Z₁ / (Z₁ + Z₂) * ((1 - 1 / u₁) * (u₁ - v))

section City

variable {X Y Z₁ Z₂ s v u₁ u : ℝ}

theorem cityLoss_one : cityLoss Y Z₁ Z₂ 1 1 1 1 = 0 := by simp [cityLoss]

/-- The argument of the logarithm is positive, and `cityLoss` is positive except at the
equilibrium. -/
theorem city_pos (X0 : 0 < X) (Y0 : 0 < Y) (Z₁0 : 0 < Z₁) (Z₂0 : 0 < Z₂)
    (s0 : 0 < s) (v0 : 0 < v) (u₁0 : 0 < u₁) (u0 : 0 < u) (hE : X + Y + Z₁ + Z₂ = 1)
    (hS : X * s + Y * v + Z₁ * u₁ + Z₂ * u = 1) :
    0 < 1 + (s - 1) * (1 - Y * v / (Y + Z₁ + Z₂)) ∧
      (¬(s = 1 ∧ v = 1 ∧ u₁ = 1 ∧ u = 1) → 0 < cityLoss Y Z₁ Z₂ s v u₁ u) := by
  obtain ⟨M, hM⟩ : ∃ M, M = Z₁ + Z₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Y + M := ⟨_, rfl⟩
  have M0 : 0 < M := by linarith
  have N0 : 0 < N := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = M / N := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Z₁ / M := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Y * v / N := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = l * u₁ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = l * u := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - 1 / s := ⟨_, rfl⟩
  have l0 : 0 < l := hl ▸ div_pos M0 N0
  have ζ0 : 0 < ζ := hζ ▸ div_pos Z₁0 M0
  have ζ1 : ζ < 1 := by rw [hζ, div_lt_one M0]; linarith
  have t0 : 0 < t := ht ▸ div_pos (mul_pos Y0 v0) N0
  have p0 : 0 < p := hp ▸ mul_pos l0 u₁0
  have y0 : 0 < y := hy ▸ mul_pos l0 u0
  have q1 : q < 1 := by rw [hq]; linarith [one_div_pos.2 s0]
  have eM : M = l * N := by rw [hl]; field_simp
  have eZ₁ : Z₁ = ζ * (l * N) := by rw [hζ, ← eM]; field_simp
  have eZ₂ : Z₂ = (1 - ζ) * (l * N) := by linarith
  have eY : Y = (1 - l) * N := by linarith
  have es : s = 1 / (1 - q) := by rw [hq]; simp
  have hq' : 0 < 1 - q := sub_pos.2 q1
  -- the sum of the fractions
  have hsum : X * s + N * (t + ζ * p + (1 - ζ) * y) = 1 := by
    have h1 : N * t = Y * v := by rw [ht]; field_simp
    calc _ = X * s + N * t + ζ * (l * N) * u₁ + (1 - ζ) * (l * N) * u := by rw [hp, hy]; ring
      _ = 1 := by rw [h1, ← eZ₁, ← eZ₂, hS]
  obtain ⟨A, hA⟩ : ∃ A, A = t + ζ * p + (1 - ζ) * y := ⟨_, rfl⟩
  rw [← hA] at hsum
  have hqD : q = N * (1 - (1 - q) * A) := by
    have h1 : X = (1 - N * A) * (1 - q) := by
      have : X * s = 1 - N * A := by linarith
      rw [← this, es]; field_simp
    linarith
  have hqA : N * (1 - A) = q * (X * s) := by linear_combination -hqD - q * hsum
  have htA : t < A := by
    rw [hA]
    linarith [mul_pos ζ0 p0, mul_pos (sub_pos.2 ζ1) y0]
  have hqt : 0 < 1 - q * t := by
    rcases le_or_gt q 0 with h | h
    · linarith [mul_nonneg (neg_nonneg.2 h) t0.le]
    · have h1 : 0 < 1 - A :=
        pos_of_mul_pos_right (hqA ▸ mul_pos h (mul_pos X0 s0)) N0.le
      have h2 := mul_lt_mul_of_pos_left (htA.trans (by linarith : A < 1)) h
      linarith
  have hc : 1 + (s - 1) * (1 - Y * v / (Y + Z₁ + Z₂)) = (1 - q * t) / (1 - q) := by
    rw [show Y + Z₁ + Z₂ = N by linarith, ← ht, es]
    field_simp
    ring
  refine ⟨hc ▸ div_pos hqt hq', fun hne => ?_⟩
  -- the terms of the immune stages
  obtain ⟨E, hEdef⟩ : ∃ E, E = ζ * (y - 1 - t - 2 * p + (p / l + l * (p / y + t / p))) := ⟨_, rfl⟩
  have hloss : cityLoss Y Z₁ Z₂ s v u₁ u
      = Real.log ((1 - q * t) / (1 - q)) - q * y + N * E := by
    have h1 : (Z₁ + Z₂) / (Y + Z₁ + Z₂) = l := by
      rw [show Y + Z₁ + Z₂ = N by linarith, ← hM, hl]
    have h2 : Y * Z₁ / (Z₁ + Z₂) = Y * ζ := by rw [← hM, hζ]; ring
    have h3 : t = (1 - l) * v := by rw [ht, eY]; field_simp
    rw [cityLoss, hc, h1, h2, ← hq, eZ₁, eY, hEdef, h3, hp, hy]
    field_simp
    ring
  have hEge : ζ * rootB t y p ≤ E := by
    have h1 : 0 < t + p ^ 2 / y := by positivity
    have h2 := Real.sq_sqrt h1.le
    have h3 : p / l + l * (p / y + t / p) - 2 * √(t + p ^ 2 / y)
        = (p - l * √(t + p ^ 2 / y)) ^ 2 / (l * p) := by
      have h4 : p / y + t / p = √(t + p ^ 2 / y) ^ 2 / p := by rw [h2]; field_simp; ring
      rw [h4]
      field_simp
      ring
    have h4 : 0 ≤ (p - l * √(t + p ^ 2 / y)) ^ 2 / (l * p) := by positivity
    rw [hEdef, rootB]
    exact mul_le_mul_of_nonneg_left (by linarith) ζ0.le
  rw [hloss]
  by_cases hq0 : q = 0
  · -- `s = 1`
    have hA1 : A = 1 := by
      rw [hq0, zero_mul] at hqA
      linarith [(mul_eq_zero.1 hqA).resolve_left N0.ne']
    rw [hA1] at hA
    have ht1 : t < 1 := hA1 ▸ htA
    rw [hq0]
    simp only [zero_mul, sub_zero, div_one, Real.log_one, zero_add]
    refine mul_pos N0 ?_
    by_cases hyt : y = 1 - t
    · -- then `p = y`
      have hpy : p = y := by
        have h1 : ζ * (p - y) = 0 := by linarith
        linarith [(mul_eq_zero.1 h1).resolve_left ζ0.ne']
      have h1 : E = ζ * ((y - l) ^ 2 / (l * y)) := by
        rw [hEdef, hpy, show t = 1 - y by linarith]
        field_simp
        ring
      rw [h1]
      refine mul_pos ζ0 (div_pos (sq_pos_of_ne_zero fun h2 => hne ?_) (mul_pos l0 y0))
      have hyl : y = l := by linarith
      have h3 : u = 1 := mul_left_cancel₀ l0.ne' (by rw [← hy, mul_one, hyl])
      have h4 : u₁ = 1 := mul_left_cancel₀ l0.ne' (by rw [← hp, mul_one, hpy, hyl])
      have h5 : s = 1 := by rw [es, hq0]; norm_num
      refine ⟨h5, ?_, h4, h3⟩
      rw [h5, h4, h3] at hS
      exact mul_left_cancel₀ Y0.ne' (by linarith)
    · have h1 := rootB_add_log (q := 0) one_pos t0 ht1 y0 (Or.inr hyt)
      simp only [zero_mul, sub_zero, div_one, Real.log_one, add_zero] at h1
      exact h1.trans_le ((rootB_convex t0 y0 p0 ζ0.le ζ1.le hA.symm).trans hEge)
  · have h1 : 0 < q * (1 - A) := by
      have h2 : N * (q * (1 - A)) = q ^ 2 * (X * s) := by linear_combination q * hqA
      have h3 : 0 < N * (q * (1 - A)) := by
        rw [h2]; exact mul_pos (by positivity) (mul_pos X0 s0)
      exact pos_of_mul_pos_right h3 N0.le
    have h2 := affine_pos q1 hq0 t0 y0 p0 ζ0 ζ1 (hA ▸ h1)
    rw [← hA] at h2
    have h3 : (1 - (1 - q) * A) / q = 1 / N := by
      rw [div_eq_div_iff hq0 N0.ne']
      linarith
    rw [h3] at h2
    have h4 := mul_pos N0 (h2.trans_le (add_le_add_left hEge _))
    refine h4.trans_le (le_of_eq ?_)
    field_simp
    ring

end City

end SIRS.ImmuneStages
