module

public import Mathlib

@[expose] public section

/-!
# Inequalities behind the two-city theorems

Pure statements about real numbers. `Q` below is `-V'` for two cities; see `CoupledTheorem.lean`.

* `a i`, `c i`: deviations of `x i`, `z i` from the equilibrium, times `p i`
* `h`: the weighted infection, `1` at the equilibrium; `s`: the share of city 1 in it
* `θ`: that share at the equilibrium
-/

namespace SIRS.TwoCity.Core

/-- `-V'`, as a function of the deviations, of `h` and of the share `s`. -/
def Q (θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ : ℝ) : ℝ :=
  A₁ * (h * (s * b₁₁ + (1 - s) * b₁₂)) * a₁ ^ 2 + A₂ * (h * (s * b₂₁ + (1 - s) * b₂₂)) * a₂ ^ 2
    + K₁ * c₁ ^ 2 + K₂ * c₂ ^ 2
    + (1 - h) * ((s * b₁₁ + (1 - s) * b₁₂ - l₁ * I₁) * a₁
      + (s * b₂₁ + (1 - s) * b₂₂ - l₂ * I₂) * a₂)
    + h * (s - θ) * (l₁ * (b₁₁ - b₁₂) * a₁ + l₂ * (b₂₁ - b₂₂) * a₂)

variable {θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ η : ℝ}

/-- The quadratic form of condition (B1), for one end of the range of `s`. -/
def F (θ η A₁ A₂ K₁ K₂ l₁ l₂ m₁ m₂ b₁ b₂ I₁ I₂ a₁ a₂ c₁ c₂ : ℝ) : ℝ :=
  η * A₁ * b₁ * a₁ ^ 2 + K₁ * c₁ ^ 2 + (a₁ + a₂ + c₁ + c₂) * (b₁ - l₁ * I₁) * a₁
    + (θ * (a₁ + a₂ + c₁ + c₂) - a₁ - c₁) * l₁ * m₁ * a₁
  + (η * A₂ * b₂ * a₂ ^ 2 + K₂ * c₂ ^ 2 + (a₁ + a₂ + c₁ + c₂) * (b₂ - l₂ * I₂) * a₂
    + (θ * (a₁ + a₂ + c₁ + c₂) - a₁ - c₁) * l₂ * m₂ * a₂)

/-- Large `h`: the form is affine in `s`, so its two ends decide. -/
theorem Q_pos_of_ge (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (h₁₁ : 0 ≤ b₁₁) (h₁₂ : 0 ≤ b₁₂) (h₂₁ : 0 ≤ b₂₁)
    (h₂₂ : 0 ≤ b₂₂) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη : η ≤ h)
    (hG : 1 - h = a₁ + a₂ + c₁ + c₂) (hv : h * (s - θ) = θ * (1 - h) - a₁ - c₁)
    (F₁ : 0 < F θ η A₁ A₂ K₁ K₂ l₁ l₂ (b₁₁ - b₁₂) (b₂₁ - b₂₂) b₁₁ b₂₁ I₁ I₂ a₁ a₂ c₁ c₂)
    (F₂ : 0 < F θ η A₁ A₂ K₁ K₂ l₁ l₂ (b₁₁ - b₁₂) (b₂₁ - b₂₂) b₁₂ b₂₂ I₁ I₂ a₁ a₂ c₁ c₂) :
    0 < Q θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ := by
  have hs1' : 0 ≤ 1 - s := by linarith
  have hη' : 0 ≤ h - η := by linarith
  have key : Q θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ =
      s * F θ η A₁ A₂ K₁ K₂ l₁ l₂ (b₁₁ - b₁₂) (b₂₁ - b₂₂) b₁₁ b₂₁ I₁ I₂ a₁ a₂ c₁ c₂
      + (1 - s) * F θ η A₁ A₂ K₁ K₂ l₁ l₂ (b₁₁ - b₁₂) (b₂₁ - b₂₂) b₁₂ b₂₂ I₁ I₂ a₁ a₂ c₁ c₂
      + (h - η) * (A₁ * (s * b₁₁ + (1 - s) * b₁₂) * a₁ ^ 2
        + A₂ * (s * b₂₁ + (1 - s) * b₂₂) * a₂ ^ 2) := by
    unfold Q F
    rw [hv, ← hG]
    ring
  have hrest : 0 ≤ (h - η) * (A₁ * (s * b₁₁ + (1 - s) * b₁₂) * a₁ ^ 2
        + A₂ * (s * b₂₁ + (1 - s) * b₂₂) * a₂ ^ 2) := by positivity
  rw [key]
  rcases hs0.eq_or_lt with h0 | h0
  · subst h0
    linarith
  · have := mul_pos h0 F₁
    have := mul_nonneg hs1' F₂.le
    linarith

/-- The function of condition (B2): the minimum over `c` for small `h`, divided by `(1 - h)²`. -/
noncomputable def f (θ K₁ K₂ l₁ l₂ m₁ m₂ β₁ β₂ I₁ I₂ t : ℝ) : ℝ :=
  (β₁ - l₁ * I₁ + t * (l₁ * m₁)) * (θ - t) - (β₁ - l₁ * I₁ + t * (l₁ * m₁)) ^ 2 / (4 * K₁)
  + ((β₂ - l₂ * I₂ + t * (l₂ * m₂)) * (1 - θ + t)
    - (β₂ - l₂ * I₂ + t * (l₂ * m₂)) ^ 2 / (4 * K₂))

/-- `f` minus `C t²` is concave in `t`, so the ends of a segment decide. -/
theorem f_pos_segment {m₁ m₂ β₁ β₂ C σ u : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hC : l₂ * m₂ - l₁ * m₁ ≤ C) (hC0 : 0 ≤ C) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h1 : C * (σ * (1 - θ)) ^ 2 < f θ K₁ K₂ l₁ l₂ m₁ m₂ β₁ β₂ I₁ I₂ (σ * (1 - θ)))
    (h0 : C * (σ * -θ) ^ 2 < f θ K₁ K₂ l₁ l₂ m₁ m₂ β₁ β₂ I₁ I₂ (σ * -θ)) :
    0 < f θ K₁ K₂ l₁ l₂ m₁ m₂ β₁ β₂ I₁ I₂ (σ * (u - θ)) := by
  have hu1' : 0 ≤ 1 - u := by linarith
  have key : f θ K₁ K₂ l₁ l₂ m₁ m₂ β₁ β₂ I₁ I₂ (σ * (u - θ)) =
      u * (f θ K₁ K₂ l₁ l₂ m₁ m₂ β₁ β₂ I₁ I₂ (σ * (1 - θ)) - C * (σ * (1 - θ)) ^ 2)
      + (1 - u) * (f θ K₁ K₂ l₁ l₂ m₁ m₂ β₁ β₂ I₁ I₂ (σ * -θ) - C * (σ * -θ) ^ 2)
      + C * (σ * (u - θ)) ^ 2
      + u * (1 - u) * σ ^ 2 * ((C - (l₂ * m₂ - l₁ * m₁)) + (l₁ * m₁) ^ 2 / (4 * K₁)
        + (l₂ * m₂) ^ 2 / (4 * K₂)) := by
    unfold f
    field_simp
    ring
  have hr : 0 ≤ C - (l₂ * m₂ - l₁ * m₁) := by linarith
  have h3 : 0 ≤ C * (σ * (u - θ)) ^ 2 + u * (1 - u) * σ ^ 2 * ((C - (l₂ * m₂ - l₁ * m₁))
      + (l₁ * m₁) ^ 2 / (4 * K₁) + (l₂ * m₂) ^ 2 / (4 * K₂)) := by positivity
  rw [key]
  rcases hu0.eq_or_lt with h | h
  · subst h
    linarith
  · have := mul_pos h (sub_pos.2 h1)
    have := mul_nonneg hu1' (sub_pos.2 h0).le
    linarith

/-- `f` is concave in the share `s`. -/
theorem f_pos_share {m₁ m₂ t : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : 0 < f θ K₁ K₂ l₁ l₂ m₁ m₂ b₁₁ b₂₁ I₁ I₂ t)
    (h0 : 0 < f θ K₁ K₂ l₁ l₂ m₁ m₂ b₁₂ b₂₂ I₁ I₂ t) :
    0 < f θ K₁ K₂ l₁ l₂ m₁ m₂ (s * b₁₁ + (1 - s) * b₁₂) (s * b₂₁ + (1 - s) * b₂₂) I₁ I₂ t := by
  have hs1' : 0 ≤ 1 - s := by linarith
  have key : f θ K₁ K₂ l₁ l₂ m₁ m₂ (s * b₁₁ + (1 - s) * b₁₂) (s * b₂₁ + (1 - s) * b₂₂) I₁ I₂ t =
      s * f θ K₁ K₂ l₁ l₂ m₁ m₂ b₁₁ b₂₁ I₁ I₂ t + (1 - s) * f θ K₁ K₂ l₁ l₂ m₁ m₂ b₁₂ b₂₂ I₁ I₂ t
      + s * (1 - s) * ((b₁₁ - b₁₂) ^ 2 / (4 * K₁) + (b₂₁ - b₂₂) ^ 2 / (4 * K₂)) := by
    unfold f
    field_simp
    ring
  have h3 : 0 ≤ s * (1 - s) * ((b₁₁ - b₁₂) ^ 2 / (4 * K₁) + (b₂₁ - b₂₂) ^ 2 / (4 * K₂)) := by
    positivity
  rw [key]
  rcases hs0.eq_or_lt with h | h
  · subst h
    linarith
  · have := mul_pos h h1
    have := mul_nonneg hs1' h0.le
    linarith

/-- Small `h`: the four corners of condition (B2) decide. -/
theorem Q_pos_of_lt {C : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h₁₁ : 0 ≤ b₁₁) (h₁₂ : 0 ≤ b₁₂) (h₂₁ : 0 ≤ b₂₁) (h₂₂ : 0 ≤ b₂₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hη : h < η) (hη1 : η < 1)
    (hC : l₂ * (b₂₁ - b₂₂) - l₁ * (b₁₁ - b₁₂) ≤ C) (hC0 : 0 ≤ C)
    (hG : 1 - h = a₁ + a₂ + c₁ + c₂) (hv : h * (s - θ) = θ * (1 - h) - a₁ - c₁)
    (h11 : C * (η / (1 - η) * (1 - θ)) ^ 2 < f θ K₁ K₂ l₁ l₂ (b₁₁ - b₁₂) (b₂₁ - b₂₂) b₁₁ b₂₁ I₁ I₂
      (η / (1 - η) * (1 - θ)))
    (h10 : C * (η / (1 - η) * -θ) ^ 2 < f θ K₁ K₂ l₁ l₂ (b₁₁ - b₁₂) (b₂₁ - b₂₂) b₁₁ b₂₁ I₁ I₂
      (η / (1 - η) * -θ))
    (h01 : C * (η / (1 - η) * (1 - θ)) ^ 2 < f θ K₁ K₂ l₁ l₂ (b₁₁ - b₁₂) (b₂₁ - b₂₂) b₁₂ b₂₂ I₁ I₂
      (η / (1 - η) * (1 - θ)))
    (h00 : C * (η / (1 - η) * -θ) ^ 2 < f θ K₁ K₂ l₁ l₂ (b₁₁ - b₁₂) (b₂₁ - b₂₂) b₁₂ b₂₂ I₁ I₂
      (η / (1 - η) * -θ)) :
    0 < Q θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ := by
  have hG0 : 0 < 1 - h := by linarith
  have hη0 : 0 < η := by linarith
  have hη2 : 0 < 1 - η := by linarith
  have hs1' : 0 ≤ 1 - s := by linarith
  -- `r` compares `h / (1 - h)` with `η / (1 - η)`
  obtain ⟨r, hr⟩ : ∃ r, r = h * (1 - η) / ((1 - h) * η) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    nlinarith
  have hr1' : 0 ≤ 1 - r := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = r * s + (1 - r) * θ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    have : 0 ≤ r * (1 - s) + (1 - r) * (1 - θ) :=
      add_nonneg (mul_nonneg hr0 hs1') (mul_nonneg hr1' (by linarith))
    rw [hu]; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = η / (1 - η) * (u - θ) := ⟨_, rfl⟩
  have htG : h * (s - θ) = t * (1 - h) := by
    rw [ht, hu, hr]
    field_simp
    ring
  have hf := f_pos_share (s := s) hK₁ hK₂ hs0 hs1
    (f_pos_segment hK₁ hK₂ hC hC0 hu0 hu1 h11 h10) (f_pos_segment hK₁ hK₂ hC hC0 hu0 hu1 h01 h00)
  rw [← ht] at hf
  have ha₁ : a₁ = (1 - h) * (θ - t) - c₁ := by linarith
  have ha₂ : a₂ = (1 - h) * (1 - θ + t) - c₂ := by linarith
  have hfirst : 0 ≤ A₁ * (h * (s * b₁₁ + (1 - s) * b₁₂)) * a₁ ^ 2
      + A₂ * (h * (s * b₂₁ + (1 - s) * b₂₂)) * a₂ ^ 2 := by positivity
  obtain ⟨L₁, hL₁⟩ : ∃ L, L = s * b₁₁ + (1 - s) * b₁₂ - l₁ * I₁ + t * (l₁ * (b₁₁ - b₁₂)) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = s * b₂₁ + (1 - s) * b₂₂ - l₂ * I₂ + t * (l₂ * (b₂₁ - b₂₂)) := ⟨_, rfl⟩
  have key : Q θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ =
      (A₁ * (h * (s * b₁₁ + (1 - s) * b₁₂)) * a₁ ^ 2
        + A₂ * (h * (s * b₂₁ + (1 - s) * b₂₂)) * a₂ ^ 2)
      + (1 - h) ^ 2 * (L₁ * (θ - t) - L₁ ^ 2 / (4 * K₁) + (L₂ * (1 - θ + t) - L₂ ^ 2 / (4 * K₂)))
      + (K₁ * (c₁ - (1 - h) * L₁ / (2 * K₁)) ^ 2 + K₂ * (c₂ - (1 - h) * L₂ / (2 * K₂)) ^ 2) := by
    have e1 : Q θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ =
        (A₁ * (h * (s * b₁₁ + (1 - s) * b₁₂)) * a₁ ^ 2
          + A₂ * (h * (s * b₂₁ + (1 - s) * b₂₂)) * a₂ ^ 2)
        + K₁ * c₁ ^ 2 + K₂ * c₂ ^ 2 + (1 - h) * (L₁ * a₁ + L₂ * a₂) := by
      unfold Q
      rw [htG, hL₁, hL₂]
      ring
    have e2 : (1 - h) * (L₁ * a₁ + L₂ * a₂) =
        (1 - h) * (L₁ * ((1 - h) * (θ - t) - c₁) + L₂ * ((1 - h) * (1 - θ + t) - c₂)) := by
      rw [← ha₁, ← ha₂]
    rw [e1, e2]
    field_simp
    ring
  have hf' : 0 < L₁ * (θ - t) - L₁ ^ 2 / (4 * K₁) + (L₂ * (1 - θ + t) - L₂ ^ 2 / (4 * K₂)) := by
    rw [hL₁, hL₂]; exact hf
  rw [key]
  have := mul_pos (pow_pos hG0 2) hf'
  have : 0 ≤ K₁ * (c₁ - (1 - h) * L₁ / (2 * K₁)) ^ 2 + K₂ * (c₂ - (1 - h) * L₂ / (2 * K₂)) ^ 2 := by
    positivity
  linarith

theorem abs_combination {θ a G v c : ℝ} (hθ : 0 ≤ θ) (h : a = θ * G - v - c) :
    |a| ≤ θ * |G| + |v| + |c| := by
  rw [h]
  refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans ?_) _)
  rw [abs_mul, abs_of_nonneg hθ]

theorem abs_product_le (G v c₁ c₂ : ℝ) :
    (|G| + |v|) * (|G| + 2 * |v| + |c₁| + |c₂|) ≤ 3 * G ^ 2 + 4 * v ^ 2 + 2 * (c₁ ^ 2 + c₂ ^ 2) := by
  rw [← sq_abs G, ← sq_abs v, ← sq_abs c₁, ← sq_abs c₂]
  generalize |G| = g; generalize |v| = u; generalize |c₁| = p; generalize |c₂| = q
  linarith [sq_nonneg (g - u), sq_nonneg (g / 2 - p), sq_nonneg (g / 2 - q),
    sq_nonneg (u / 2 - p), sq_nonneg (u / 2 - q)]

/-- `v = h w` is controlled without a case distinction in the statement. -/
theorem sq_v_le {θ h w v G a₁ a₂ c₁ c₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh : 0 < h)
    (hw1 : |w| ≤ 1) (hG : G = 1 - h) (hv : v = h * w) (hva : v = θ * G - a₁ - c₁)
    (hvb : v = -((1 - θ) * G) + a₂ + c₂) :
    v ^ 2 ≤ 3 * (h * a₁ ^ 2 + h * a₂ ^ 2) + 3 / 2 * (G ^ 2 + c₁ ^ 2 + c₂ ^ 2) := by
  rcases le_total (1 / 2) h with hh2 | hh2
  · have e1 : v ^ 2 ≤ 3 * (θ ^ 2 * G ^ 2 + a₁ ^ 2 + c₁ ^ 2) := by
      rw [hva]
      linarith [sq_nonneg (θ * G + a₁), sq_nonneg (θ * G + c₁), sq_nonneg (a₁ - c₁)]
    have e2 : v ^ 2 ≤ 3 * ((1 - θ) ^ 2 * G ^ 2 + a₂ ^ 2 + c₂ ^ 2) := by
      rw [hvb]
      linarith [sq_nonneg ((1 - θ) * G + a₂), sq_nonneg ((1 - θ) * G + c₂), sq_nonneg (a₂ - c₂)]
    have e3 : θ ^ 2 + (1 - θ) ^ 2 ≤ 1 := by
      linarith [mul_nonneg hθ0 (sub_nonneg.2 hθ1)]
    have e4 := mul_le_mul_of_nonneg_right e3 (sq_nonneg G)
    have e5 := mul_le_mul_of_nonneg_right hh2 (sq_nonneg a₁)
    have e6 := mul_le_mul_of_nonneg_right hh2 (sq_nonneg a₂)
    linarith
  · have e1 : v ^ 2 ≤ G ^ 2 := by
      refine sq_le_sq.2 ?_
      rw [hv, abs_mul, abs_of_pos hh]
      have : h * |w| ≤ h := mul_le_of_le_one_right hh.le hw1
      have : G ≤ |G| := le_abs_self G
      linarith
    have : 0 ≤ h * a₁ ^ 2 + h * a₂ ^ 2 := by positivity
    have := sq_nonneg G; have := sq_nonneg c₁; have := sq_nonneg c₂
    linarith

/-- The explicit neighbourhood (B0). `κ` is the common value of `μ i * I i`. -/
theorem Q_pos_of_small {κ M k₁ k₂ : ℝ} (hM : 0 ≤ M) (hκ : 18 * M < κ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh : 0 < h)
    (hl₁0 : 0 ≤ l₁) (hl₁1 : l₁ ≤ 1) (hl₂0 : 0 ≤ l₂) (hl₂1 : l₂ ≤ 1)
    (hI₁ : I₁ = θ * b₁₁ + (1 - θ) * b₁₂) (hI₂ : I₂ = θ * b₂₁ + (1 - θ) * b₂₂)
    (hκ₁ : (1 - l₁) * I₁ = κ) (hκ₂ : (1 - l₂) * I₂ = κ)
    (hm₁ : |b₁₁ - b₁₂| ≤ M) (hm₂ : |b₂₁ - b₂₂| ≤ M)
    (hK₁ : 2 * κ ≤ K₁) (hK₂ : 2 * κ ≤ K₂)
    (hk₁ : 12 * M < k₁) (hk₂ : 12 * M < k₂)
    (h₁₁ : k₁ ≤ A₁ * b₁₁) (h₁₂ : k₁ ≤ A₁ * b₁₂) (h₂₁ : k₂ ≤ A₂ * b₂₁) (h₂₂ : k₂ ≤ A₂ * b₂₂)
    (hG : 1 - h = a₁ + a₂ + c₁ + c₂) (hv : h * (s - θ) = θ * (1 - h) - a₁ - c₁)
    (hne : ¬(a₁ = 0 ∧ a₂ = 0 ∧ c₁ = 0 ∧ c₂ = 0)) :
    0 < Q θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ := by
  have hs1' : 0 ≤ 1 - s := by linarith
  obtain ⟨G, hGdef⟩ : ∃ G, G = 1 - h := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s - θ := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v, v = h * w := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = |a₁| + |a₂| := ⟨_, rfl⟩
  have hw1 : |w| ≤ 1 := by rw [hw, abs_le]; constructor <;> linarith
  have hva : v = θ * G - a₁ - c₁ := by rw [hvdef, hw, hv, hGdef]
  have hvb : v = -((1 - θ) * G) + a₂ + c₂ := by rw [hva, hGdef, hG]; ring
  have hGs : G = a₁ + a₂ + c₁ + c₂ := by rw [hGdef, hG]
  have hκ0 : 0 < κ := by linarith
  -- the first terms
  have p₁ : k₁ * (h * a₁ ^ 2) ≤ A₁ * (h * (s * b₁₁ + (1 - s) * b₁₂)) * a₁ ^ 2 := by
    have : k₁ ≤ A₁ * (s * b₁₁ + (1 - s) * b₁₂) := by
      have := mul_le_mul_of_nonneg_left h₁₁ hs0
      have := mul_le_mul_of_nonneg_left h₁₂ hs1'
      linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ h * a₁ ^ 2 by positivity)
    linarith
  have p₂ : k₂ * (h * a₂ ^ 2) ≤ A₂ * (h * (s * b₂₁ + (1 - s) * b₂₂)) * a₂ ^ 2 := by
    have : k₂ ≤ A₂ * (s * b₂₁ + (1 - s) * b₂₂) := by
      have := mul_le_mul_of_nonneg_left h₂₁ hs0
      have := mul_le_mul_of_nonneg_left h₂₂ hs1'
      linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ h * a₂ ^ 2 by positivity)
    linarith
  have p₃ : 2 * κ * c₁ ^ 2 ≤ K₁ * c₁ ^ 2 := mul_le_mul_of_nonneg_right hK₁ (sq_nonneg _)
  have p₄ : 2 * κ * c₂ ^ 2 ≤ K₂ * c₂ ^ 2 := mul_le_mul_of_nonneg_right hK₂ (sq_nonneg _)
  -- the terms with `m`
  have q₁ : ∀ l m a : ℝ, 0 ≤ l → l ≤ 1 → |m| ≤ M → -(M * (|G| + |v|) * |a|) ≤
      (G * w + v * l) * m * a := by
    intro l m a hl0 hl1 hm
    have e1 : |G * w + v * l| ≤ |G| + |v| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw1
      · rw [abs_mul, abs_of_nonneg hl0]; exact mul_le_of_le_one_right (abs_nonneg _) hl1
    have e2 : |(G * w + v * l) * m * a| ≤ M * (|G| + |v|) * |a| := by
      rw [abs_mul, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul e1 hm (abs_nonneg _) (by positivity)) (abs_nonneg _)
    exact (abs_le.1 e2).1
  have q₂ := q₁ l₁ (b₁₁ - b₁₂) a₁ hl₁0 hl₁1 hm₁
  have q₃ := q₁ l₂ (b₂₁ - b₂₂) a₂ hl₂0 hl₂1 hm₂
  -- `|a₁| + |a₂|` in terms of the other quantities
  have hSle : S ≤ |G| + 2 * |v| + |c₁| + |c₂| := by
    have e1 : |a₁| ≤ θ * |G| + |v| + |c₁| :=
      abs_combination hθ0 (by linarith : a₁ = θ * G - v - c₁)
    have e2 : |a₂| ≤ (1 - θ) * |G| + |-v| + |c₂| :=
      abs_combination (by linarith) (by linarith : a₂ = (1 - θ) * G - -v - c₂)
    rw [abs_neg] at e2
    rw [hS]; linarith
  have hprod : (|G| + |v|) * S ≤ 3 * G ^ 2 + 4 * v ^ 2 + 2 * (c₁ ^ 2 + c₂ ^ 2) :=
    (mul_le_mul_of_nonneg_left hSle (by positivity)).trans (abs_product_le G v c₁ c₂)
  have hv2 : v ^ 2 ≤ 3 * (h * a₁ ^ 2 + h * a₂ ^ 2) + 3 / 2 * (G ^ 2 + c₁ ^ 2 + c₂ ^ 2) :=
    sq_v_le hθ0 hθ1 hh hw1 hGdef hvdef hva hvb
  have key : Q θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ =
      A₁ * (h * (s * b₁₁ + (1 - s) * b₁₂)) * a₁ ^ 2 + A₂ * (h * (s * b₂₁ + (1 - s) * b₂₂)) * a₂ ^ 2
      + K₁ * c₁ ^ 2 + K₂ * c₂ ^ 2 + κ * G * (a₁ + a₂)
      + ((G * w + v * l₁) * (b₁₁ - b₁₂) * a₁ + (G * w + v * l₂) * (b₂₁ - b₂₂) * a₂) := by
    have e1 : κ * G * (a₁ + a₂) = G * ((1 - l₁) * I₁) * a₁ + G * ((1 - l₂) * I₂) * a₂ := by
      rw [hκ₁, hκ₂]; ring
    rw [e1, hI₁, hI₂, hvdef, hw, hGdef]
    unfold Q
    ring
  have hκG : κ / 2 * G ^ 2 - κ * (c₁ ^ 2 + c₂ ^ 2) ≤ κ * G * (a₁ + a₂) := by
    have : a₁ + a₂ = G - c₁ - c₂ := by linarith
    rw [this]
    have : 0 ≤ κ * ((G - c₁ - c₂) ^ 2 + (c₁ - c₂) ^ 2) := by positivity
    linarith
  have hbad := mul_le_mul_of_nonneg_left hprod hM
  have hbad2 := mul_le_mul_of_nonneg_left hv2 hM
  have hSM : M * (|G| + |v|) * |a₁| + M * (|G| + |v|) * |a₂| = M * ((|G| + |v|) * S) := by
    rw [hS]; ring
  -- what is left over
  have hlow : (κ / 2 - 9 * M) * G ^ 2 + (κ - 8 * M) * (c₁ ^ 2 + c₂ ^ 2)
      + (k₁ - 12 * M) * (h * a₁ ^ 2) + (k₂ - 12 * M) * (h * a₂ ^ 2) ≤
      Q θ A₁ A₂ K₁ K₂ l₁ l₂ b₁₁ b₁₂ b₂₁ b₂₂ I₁ I₂ h s a₁ a₂ c₁ c₂ := by
    rw [key]
    linarith
  refine lt_of_lt_of_le ?_ hlow
  have t1 : 0 ≤ (κ / 2 - 9 * M) * G ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have t2 : 0 < κ - 8 * M := by linarith
  have t3 : 0 < k₁ - 12 * M := by linarith
  have t4 : 0 < k₂ - 12 * M := by linarith
  by_cases h1 : a₁ = 0
  · by_cases h2 : a₂ = 0
    · have h3 : 0 < c₁ ^ 2 + c₂ ^ 2 := by
        by_contra hc
        have e1 := sq_nonneg c₁
        have e2 := sq_nonneg c₂
        exact hne ⟨h1, h2, pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
          pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
      have : 0 ≤ (k₁ - 12 * M) * (h * a₁ ^ 2) := by positivity
      have : 0 ≤ (k₂ - 12 * M) * (h * a₂ ^ 2) := by positivity
      have := mul_pos t2 h3
      linarith
    · have : 0 ≤ (k₁ - 12 * M) * (h * a₁ ^ 2) := by positivity
      have : 0 < (k₂ - 12 * M) * (h * a₂ ^ 2) := by positivity
      have : 0 ≤ (κ - 8 * M) * (c₁ ^ 2 + c₂ ^ 2) := by positivity
      linarith
  · have : 0 < (k₁ - 12 * M) * (h * a₁ ^ 2) := by positivity
    have : 0 ≤ (k₂ - 12 * M) * (h * a₂ ^ 2) := by positivity
    have : 0 ≤ (κ - 8 * M) * (c₁ ^ 2 + c₂ ^ 2) := by positivity
    linarith

end SIRS.TwoCity.Core
