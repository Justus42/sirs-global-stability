module

public import SIRS.FatalNetwork.Scalar

@[expose] public section

/-!
# The inequality for one city without natural deaths

Section 7 of `verallgemeinerung/todesfaelle-netz/SATZ.md`. Here `s` and `ζ` are the numbers of susceptible and of
immune people divided by their values at the equilibrium, `ℓ` is the number of susceptible people at the
equilibrium, `n` is the vaccination there, and `g` is the slope of the storage function at `ζ`.
`X = |g| * N`, where `N` is the number of infected people.
-/

open Real

namespace SIRS.FatalNetwork

/-- The part of the inequality without `X`. -/
noncomputable def core (n s ζ g : ℝ) : ℝ :=
  hfun (1 / s) + (1 / s - 1) * ((1 + n) * (ζ - 1) - n * (s - 1))
    + g * (1 + (1 + n) * (ζ - 1) - n * (s - 1))

variable {ℓ n s ζ g X : ℝ}

theorem core_fast (hs : 0 < s) (hζ : 0 < ζ) :
    core n s ζ (1 - 1 / ζ) = ζ / s - 1 + log s + n * (ζ - s) ^ 2 / (s * ζ) := by
  unfold core
  rw [hfun_inv_eq]
  field_simp
  ring

/-! ### More immune people than at the equilibrium, fast vaccination -/

theorem fast_above_right (hζ : 1 < ζ) (hn : 0 ≤ n) (hs : 1 ≤ s) (hX : 0 ≤ X) (hX1 : X ≤ 1 - 1 / ζ) :
    0 < core n s ζ (1 - 1 / ζ) - X - X ^ 2 / 2 := by
  have hζ0 : 0 < ζ := by linarith
  have hs0 : 0 < s := by linarith
  set g := 1 - 1 / ζ with hg
  have h1ζ : 1 / ζ < 1 := by rw [div_lt_one hζ0]; exact hζ
  have h1ζ' : 0 < 1 / ζ := by positivity
  have h1 : 1 - g = 1 / ζ := by rw [hg]; ring
  have h2 : -log (1 - g) = log ζ := by rw [h1, one_div, log_inv, neg_neg]
  have h3 := neg_log_one_sub_gt (g := g) (by linarith) (by linarith)
  have h4 := log_le_sub_one_of_pos (div_pos hζ0 hs0)
  rw [log_div hζ0.ne' hs0.ne'] at h4
  rw [core_fast hs0 hζ0]
  have h5 : 0 ≤ n * (ζ - s) ^ 2 / (s * ζ) := by positivity
  have h6 : X ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hX hX1 2
  linarith

theorem fast_above_left_aux (hζ : 1 < ζ) (hℓ : 0 < ℓ) (hn : ℓ ≤ n) (hs0 : 0 < s) (hs : s ≤ 1) :
    log ζ + 4 * ((1 - 1 / ζ) * (ℓ * (1 - s))) ≤ core n s ζ (1 - 1 / ζ) := by
  have hζ0 : 0 < ζ := by linarith
  have h4 := log_le_sub_one_of_pos (div_pos hζ0 hs0)
  rw [log_div hζ0.ne' hs0.ne'] at h4
  rw [core_fast hs0 hζ0]
  have h5 : 4 * ((1 - 1 / ζ) * (ℓ * (1 - s))) ≤ n * (ζ - s) ^ 2 / (s * ζ) := by
    have h6 : 4 * ((1 - 1 / ζ) * (ℓ * (1 - s))) = 4 * (ζ - 1) * ℓ * (1 - s) / ζ := by field_simp
    rw [h6, div_le_div_iff₀ hζ0 (by positivity)]
    have h7 : 4 * (ζ - 1) * (1 - s) ≤ (ζ - s) ^ 2 := by nlinarith [sq_nonneg (ζ - 1 - (1 - s))]
    have h8 : 0 ≤ 4 * (ζ - 1) * (1 - s) :=
      mul_nonneg (by linarith) (by linarith)
    have h9 : 4 * (ζ - 1) * (1 - s) * s ≤ (ζ - s) ^ 2 := by nlinarith
    have h10 : ℓ * (4 * (ζ - 1) * (1 - s) * s) ≤ n * (ζ - s) ^ 2 :=
      mul_le_mul hn h9 (mul_nonneg h8 hs0.le) (by linarith)
    nlinarith
  linarith

theorem fast_above_left_log (hζ : 1 < ζ) (hℓ : 0 < ℓ) (hn : ℓ ≤ n) (hs0 : 0 < s) (hs : s ≤ 1) (hX : 0 ≤ X)
    (hX1 : X ≤ (1 - 1 / ζ) * (1 + ℓ * (1 - s))) :
    0 < core n s ζ (1 - 1 / ζ) - X - hfun (1 + X) := by
  have h := fast_above_left_aux hζ hℓ hn hs0 hs
  have hζ0 : 0 < ζ := by linarith
  set g := 1 - 1 / ζ with hg
  have h1ζ : 1 / ζ < 1 := by rw [div_lt_one hζ0]; exact hζ
  have h1ζ' : 0 < 1 / ζ := by positivity
  have h1 : 1 - g = 1 / ζ := by rw [hg]; ring
  have h2 : -log (1 - g) = log ζ := by rw [h1, one_div, log_inv, neg_neg]
  have h3 := neg_log_one_sub_add_log (g := g) (by linarith) (by linarith)
  have hd : 0 ≤ g * (ℓ * (1 - s)) := mul_nonneg (by linarith) (mul_nonneg hℓ.le (by linarith))
  have h4 : hfun (1 + X) ≤ hfun (1 + (g + g * (ℓ * (1 - s)))) :=
    hfun_one_add_mono hX (by linarith)
  have h5 := hfun_one_add_add_le (by linarith : 0 ≤ g) hd
  have h6 := hfun_one_add (X := g)
  linarith

theorem fast_above_left_sq (hζ : 1 < ζ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hn : ℓ ≤ n) (hs0 : 0 < s) (hs : s ≤ 1)
    (hX : 0 ≤ X) (hX1 : X ≤ (1 - 1 / ζ) * (1 + ℓ * (1 - s))) :
    0 < core n s ζ (1 - 1 / ζ) - X - X ^ 2 / 2 := by
  have h := fast_above_left_aux hζ hℓ hn hs0 hs
  have hζ0 : 0 < ζ := by linarith
  set g := 1 - 1 / ζ with hg
  have h1ζ : 1 / ζ < 1 := by rw [div_lt_one hζ0]; exact hζ
  have h1ζ' : 0 < 1 / ζ := by positivity
  have h1 : 1 - g = 1 / ζ := by rw [hg]; ring
  have h2 : -log (1 - g) = log ζ := by rw [h1, one_div, log_inv, neg_neg]
  have h3 := neg_log_one_sub_gt (g := g) (by linarith) (by linarith)
  have h0 : 0 ≤ ℓ * (1 - s) := mul_nonneg hℓ.le (by linarith)
  have h0' : ℓ * (1 - s) ≤ 1 := by nlinarith
  have hg0 : 0 < g := by linarith
  have hg1 : g < 1 := by linarith
  have h4 : X ^ 2 ≤ (g * (1 + ℓ * (1 - s))) ^ 2 := pow_le_pow_left₀ hX hX1 2
  generalize ℓ * (1 - s) = d at *
  have h5 : 0 ≤ g * d := by positivity
  have h6 : g * d * g ≤ g * d := by nlinarith
  have h7 : g * d * (g * d) ≤ g * d := by nlinarith
  nlinarith

/-! ### More immune people than at the equilibrium, slow vaccination -/

/-- Fewer susceptible people than at the equilibrium. -/
theorem slow_above_left (hζ : 1 < ζ) (hℓ : 0 < ℓ) (hn0 : 0 ≤ n) (hs0 : 0 < s) (hs : s ≤ 1)
    (hg0 : 0 < g) (hg1 : g * (1 + ℓ) ≤ (1 + n) * (ζ - 1)) (hg2 : g * (1 + ℓ) ≤ 1) (hg3 : g ≤ ζ - 1)
    (hX : 0 ≤ X) (hX1 : X ≤ g * (1 + ℓ * (1 - s))) : 0 < core n s ζ g - X - X ^ 2 / 2 := by
  have h1 := VaccinatedNetwork.sq_le_hfun_inv hs0 hs
  have hV : 1 - s ≤ 1 / s - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hs0]; nlinarith [sq_nonneg (s - 1)]
  have h4 : X ^ 2 ≤ (g * (1 + ℓ * (1 - s))) ^ 2 := pow_le_pow_left₀ hX hX1 2
  unfold core
  generalize 1 / s - 1 = V at *
  generalize hfun (1 / s) = H at *
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - s := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = ζ - 1 := ⟨_, rfl⟩
  have hsw : s = 1 - w := by linarith
  have hζξ : ζ = 1 + ξ := by linarith
  subst hsw hζξ
  simp only [sub_sub_cancel, add_sub_cancel_left] at *
  have hw0 : 0 ≤ w := by linarith
  have hξ0 : 0 < ξ := by linarith
  have a1 : 0 ≤ g * ℓ * w := by positivity
  have a2 : g * ℓ * w ≤ w := by nlinarith
  have a3 : (g * (1 + ℓ * w)) ^ 2 ≤ (g + w) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); nlinarith
  have a4 : (1 + n) * ξ * w ≤ (1 + n) * ξ * V := mul_le_mul_of_nonneg_left hV (by positivity)
  have a5 : g * (1 + ℓ) * w ≤ (1 + n) * ξ * w := mul_le_mul_of_nonneg_right hg1 hw0
  have a6 : 0 ≤ n * w * V := by have : 0 ≤ V := by linarith
                                positivity
  have a7 : 0 ≤ n * (ξ + w) * g := by positivity
  have a8 : g * g ≤ g * ξ := mul_le_mul_of_nonneg_left hg3 hg0.le
  nlinarith

/-- The value at `g` as a quadratic function of `g`. Here `y = 1 - 1 / s`. -/
theorem slow_above_right_core :
    core n s ζ g - g * (1 - ℓ * (s - 1)) - g ^ 2 / 2
      = hfun (1 / s) - (1 - 1 / s) * ((1 + n) * (ζ - 1) - n * (s - 1))
        + ((1 + n) * (ζ - 1) - n * (s - 1) + ℓ * (s - 1)) * g - 1 / 2 * g ^ 2 := by
  unfold core; ring

/-- The first test point, `g = p * θ` with `p = 1 / (1 + ℓ)`, `θ = m / (1 + m)`. -/
theorem slow_above_first {y p θ m u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hy0 : 0 ≤ y) (hyp : y ≤ p)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hm : m * (1 - θ) = θ) (hu : u * (1 - y) = y) (hn0 : 0 ≤ n)
    (hn : n * p ≤ 1 - p) :
    0 < -y - log (1 - y) + n * u * (y - θ * p) + θ * (p - y) * (m - u) - p ^ 2 * θ ^ 2 / 2 := by
  have hy1 : y < 1 := by linarith
  have hu0 : 0 ≤ u := by
    by_contra h
    push Not at h
    nlinarith
  have hyu : y ≤ u := by nlinarith
  have hm0 : θ < m := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hθ0 hθ0]
  have hlog : y ^ 2 / 2 ≤ -y - log (1 - y) := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h]; simp
    · linarith [neg_log_one_sub_gt h hy1]
  rcases le_total (θ * p) y with h | h
  · have hy0' : 0 < y := lt_of_lt_of_le (by positivity) h
    have h1 : 0 ≤ n * u * (y - θ * p) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 < (-y - log (1 - y) - θ * y * (m - u)) + (θ * (m - u)) * p - θ ^ 2 / 2 * p ^ 2 := by
      refine concave_pos (x := y) (y := 1) (by positivity) ?_ ?_ hyp hp1.le
      · have h3 := neg_log_one_sub_gt hy0' hy1
        have h4 : y ^ 2 * θ ^ 2 ≤ y ^ 2 := by
          have : θ ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg y]
        nlinarith
      · have h3 := neg_log_one_sub_gt hθ0 hθ1
        have h4 := neg_log_tangent (by linarith : 0 < 1 - θ) (by linarith : 0 < 1 - y)
        have h5 : (1 - y) / (1 - θ) * (1 - θ) = 1 - y := by field_simp
        have h5' : 0 < 1 - θ := by linarith
        set r := (1 - y) / (1 - θ)
        have h6 : θ * (1 - y) * (m - u) = r * θ ^ 2 - θ * y := by
          have : θ * (1 - y) * (m - u) = θ * (r * (1 - θ)) * m - θ * (u * (1 - y)) := by rw [h5]; ring
          rw [this, hu]
          have : θ * (r * (1 - θ)) * m = θ * r * (m * (1 - θ)) := by ring
          rw [this, hm]; ring
        have h7 : -y - r + r * θ ^ 2 - θ * y = -1 - θ := by
          have : y = 1 - r * (1 - θ) := by linarith
          rw [this]; ring
        nlinarith
    nlinarith
  · have h1 : n * p * (u * (θ * p - y)) ≤ (1 - p) * (u * (θ * p - y)) :=
      mul_le_mul_of_nonneg_right hn (mul_nonneg hu0 (by linarith))
    obtain ⟨η, hη⟩ : ∃ η, η * p = y := ⟨y / p, by field_simp⟩
    have hη0 : 0 ≤ η := by
      by_contra h
      push Not at h
      nlinarith
    have hηθ : η ≤ θ := by
      by_contra h2
      push Not at h2
      nlinarith
    have h2 : n * (u * (θ * p - y)) ≤ (1 - p) * (u * (θ - η)) := by
      have h3 : n * (u * (θ * p - y)) = n * p * (u * (θ - η)) := by rw [← hη]; ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right hn (mul_nonneg hu0 (by linarith))
    have h3 : θ * (p - y) * (m - u) - (1 - p) * (u * (θ - η))
        = m * (θ - η) * p + (1 - p) * η * u := by
      rw [← hη] at hu ⊢
      linear_combination η * p * hm - θ * hu
    have h4 : (1 - p) * η * y ≤ (1 - p) * η * u :=
      mul_le_mul_of_nonneg_left hyu (mul_nonneg (by linarith) hη0)
    have h5 : 0 < η ^ 2 * (1 - p / 2) + m * (θ - η) - p * θ ^ 2 / 2 := by
      have h6 : 0 ≤ (θ - η) * (m - (θ + η) / 2) := mul_nonneg (by linarith) (by linarith)
      have h7 : 0 < η ^ 2 + m * (θ - η) := by
        rcases hη0.eq_or_lt with h | h
        · rw [← h]; nlinarith
        · have := mul_nonneg (hθ0.trans hm0).le (sub_nonneg.2 hηθ); nlinarith [pow_pos h 2]
      nlinarith
    rw [← hη] at hlog h4 ⊢
    rw [← hη] at h2 h3
    nlinarith [mul_pos hp0 h5]

/-- The second test point, `g = p`. -/
theorem slow_above_second {y p u ξ G : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p * (1 + ℓ) = 1) (hℓ : 0 < ℓ)
    (hn0 : 0 ≤ n) (hy0 : 0 ≤ y) (hyp : y ≤ p) (hyu : y ≤ u) (hG : ξ * (1 - G) = G) (hG1 : G < 1)
    (hu : u * ℓ ≤ 1) (hlog : y ^ 2 / 2 ≤ -y - log (1 - y)) (h : p ≤ G) :
    0 < -y - log (1 - y) + ξ * (p - y) + n * ((ξ - u) * (p - y)) + ℓ * u * p - p ^ 2 / 2 := by
  have hξ : 0 < ξ := by
    by_contra h1
    push Not at h1
    nlinarith
  have h1 : 1 ≤ ξ * ℓ := by
    have h2 : p ≤ ξ * (1 - p) := by nlinarith
    have h3 : 1 - p = p * ℓ := by linarith
    rw [h3] at h2
    have h4 : p * 1 ≤ p * (ξ * ℓ) := by linarith
    exact le_of_mul_le_mul_left h4 hp0
  have h2 : u ≤ ξ := le_of_mul_le_mul_right (hu.trans h1) hℓ
  have h3 : 0 ≤ n * ((ξ - u) * (p - y)) := mul_nonneg hn0 (mul_nonneg (by linarith) (by linarith))
  have h4 : p ≤ ξ := by nlinarith
  have h5 : p * (p - y) ≤ ξ * (p - y) := mul_le_mul_of_nonneg_right h4 (by linarith)
  have h6 : ℓ * u * p = (1 - p) * u := by linear_combination u * hp
  have h7 : (1 - p) * y ≤ (1 - p) * u := mul_le_mul_of_nonneg_left hyu (by linarith)
  rw [h6]
  have h8 : 0 < (y - p) ^ 2 / 2 + (1 - p) * y := by
    rcases hy0.eq_or_lt with h8 | h8
    · rw [← h8]; nlinarith [mul_pos hp0 hp0]
    · nlinarith [sq_nonneg (y - p), mul_pos (sub_pos.2 hp1) h8]
  have h9 : (y - p) ^ 2 / 2 + (1 - p) * y = y ^ 2 / 2 + p * (p - y) + (1 - p) * y - p ^ 2 / 2 := by ring
  linarith

/-- The third test point, `g = 1 - 1 / ζ`. -/
theorem slow_above_third {y u ξ G : ℝ} (hℓ : 0 < ℓ) (hn0 : 0 ≤ n) (hu0 : 0 ≤ u) (huy : u * (1 - y) = y)
    (hy1 : y < 1) (hGζ : ξ * (1 - G) = G) (hG0 : 0 < G) (hG1 : G < 1) :
    0 < -y - log (1 - y) + ξ * (G - y) + n * ((ξ - u) * (G - y)) + ℓ * u * G - G ^ 2 / 2 := by
  have h1 : 0 ≤ (ξ - u) * (G - y) := by
    have e : (ξ - u) * (G - y) = (ξ - u) ^ 2 * ((1 - G) * (1 - y)) := by
      have h2 : G - y = (ξ - u) * ((1 - G) * (1 - y)) := by
        linear_combination -(1 - y) * hGζ + (1 - G) * huy
      rw [h2]; ring
    rw [e]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have h2 : 0 ≤ n * ((ξ - u) * (G - y)) := mul_nonneg hn0 h1
  have h3 : 0 ≤ ℓ * u * G := by positivity
  have h4 := neg_log_one_sub_gt hG0 hG1
  have h5 := neg_log_tangent (by linarith : 0 < 1 - G) (by linarith : 0 < 1 - y)
  have h6 : (1 - y) / (1 - G) = (1 - y) * (1 + ξ) := by
    rw [div_eq_iff (by linarith)]
    linear_combination -(1 - y) * hGζ
  rw [h6] at h5
  have h7 : -y + 1 - (1 - y) * (1 + ξ) + ξ * (G - y) = -G := by linear_combination -hGζ
  linarith

/-- More susceptible people than at the equilibrium. The slope `g` is `p * θ`, or it is between `p * θ` and
both `p` and `1 - 1 / ζ`. -/
theorem slow_above_right {p θ m : ℝ} (hζ : 1 < ζ) (hℓ : 0 < ℓ) (hn0 : 0 ≤ n) (hn : n ≤ ℓ) (hs : 1 ≤ s)
    (hp : p * (1 + ℓ) = 1) (hm : m = (1 + n) * (ζ - 1)) (hθ : θ = m / (1 + m)) (hg0 : p * θ ≤ g)
    (hg : g = p * θ ∨ (g ≤ p ∧ g ≤ 1 - 1 / ζ)) (hX : 0 ≤ X) (hX1 : X ≤ g * (1 - ℓ * (s - 1))) :
    0 < core n s ζ g - X - X ^ 2 / 2 := by
  have hs0 : 0 < s := by linarith
  have hζ0 : 0 < ζ := by linarith
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by
    by_contra h
    push Not at h
    nlinarith
  have hp1 : p < 1 := by nlinarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hmθ : m * (1 - θ) = θ := by rw [hθ]; field_simp; ring
  have hgpos : 0 < g := lt_of_lt_of_le (by positivity) hg0
  have hN0 : 0 ≤ 1 - ℓ * (s - 1) := by
    by_contra h
    push Not at h
    nlinarith
  have hN1 : 1 - ℓ * (s - 1) ≤ 1 := by nlinarith
  have hXg : X ≤ g := hX1.trans (by nlinarith)
  have hX2 : X ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hX hXg 2
  suffices h : 0 < core n s ζ g - g * (1 - ℓ * (s - 1)) - g ^ 2 / 2 by linarith
  rw [slow_above_right_core]
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - 1 / s := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = s - 1 := ⟨_, rfl⟩
  have hs1 : 1 / s = 1 - y := by linarith
  have hsy : s * (1 - y) = 1 := by rw [← hs1]; field_simp
  have huy : u * (1 - y) = y := by rw [hu]; linarith
  have hy1 : y < 1 := by have : 0 < 1 / s := by positivity
                         linarith
  have hy0 : 0 ≤ y := by have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs
                         linarith
  have hu0 : 0 ≤ u := by linarith
  have hyu : y ≤ u := by nlinarith
  have hyp : y ≤ p := by
    have h1 : y * (1 + ℓ) ≤ 1 := by
      have : y * (1 + ℓ) = u * ℓ * (1 - y) + y := by linear_combination -ℓ * huy
      rw [this]
      have : u * ℓ * (1 - y) ≤ 1 * (1 - y) :=
        mul_le_mul_of_nonneg_right (by rw [hu]; linarith) (by linarith)
      linarith
    nlinarith
  have hH : hfun (1 / s) = -y - log (1 - y) := by rw [hs1]; unfold hfun; ring
  have hnp : n * p ≤ 1 - p := by nlinarith
  rw [hH, ← hy, ← hm, ← hu]
  have key1 : 0 < (-y - log (1 - y) - y * (m - n * u)) + (m - n * u + ℓ * u) * (p * θ)
      - 1 / 2 * (p * θ) ^ 2 := by
    have h := slow_above_first hp0 hp1 hy0 hyp hθ0 hθ1 hmθ huy hn0 hnp
    have e : (-y - log (1 - y) - y * (m - n * u)) + (m - n * u + ℓ * u) * (p * θ) - 1 / 2 * (p * θ) ^ 2
        = -y - log (1 - y) + n * u * (y - θ * p) + θ * (p - y) * (m - u) - p ^ 2 * θ ^ 2 / 2 := by
      linear_combination -y * hmθ + θ * u * hp + θ * huy
    rw [e]; exact h
  rcases hg with rfl | ⟨hgp, hgζ⟩
  · exact key1
  set ξ := ζ - 1 with hξ
  have hξ0 : 0 < ξ := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = 1 - 1 / ζ := ⟨_, rfl⟩
  have hGζ : ξ * (1 - G) = G := by rw [hG, hξ]; field_simp; ring
  have hG1 : G < 1 := by have : 0 < 1 / ζ := by positivity
                         linarith
  have hG0 : 0 < G := lt_of_lt_of_le hgpos (by rw [hG]; exact hgζ)
  have hlog : y ^ 2 / 2 ≤ -y - log (1 - y) := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h]; simp
    · linarith [neg_log_one_sub_gt h hy1]
  have e2 : ∀ x : ℝ, (-y - log (1 - y) - y * (m - n * u)) + (m - n * u + ℓ * u) * x - 1 / 2 * x ^ 2
      = -y - log (1 - y) + ξ * (x - y) + n * ((ξ - u) * (x - y)) + ℓ * u * x - x ^ 2 / 2 := fun x => by
    rw [hm]; ring
  have hξp : p ≤ G → 0 < -y - log (1 - y) + ξ * (p - y) + n * ((ξ - u) * (p - y)) + ℓ * u * p - p ^ 2 / 2 :=
    slow_above_second hp0 hp1 hp hℓ hn0 hy0 hyp hyu hGζ hG1 (by rw [hu]; linarith) hlog
  rcases le_total p G with h | h
  · refine concave_pos (x := p * θ) (y := p) (by norm_num) key1 ?_ hg0 hgp
    rw [e2]; exact hξp h
  · refine concave_pos (x := p * θ) (y := G) (by norm_num) key1 ?_ hg0 (by rw [hG]; exact hgζ)
    rw [e2]
    exact slow_above_third hℓ hn0 hu0 huy hy1 hGζ hG0 hG1

end SIRS.FatalNetwork
