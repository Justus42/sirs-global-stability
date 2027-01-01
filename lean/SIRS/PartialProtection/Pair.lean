module

public import SIRS.PartialProtection.Auxiliary

@[expose] public section

/-!
# Two points of a curve

Sections 2.3 and 2.4 (Satz A) of `verallgemeinerung/schutzverlauf-zwei-schritte-lean/BEWEIS.md`. The point with the smaller `b` has the
index `1`. Of the curve only `a₁ / a₂ ≤ b₁ / b₂` is used.
-/

namespace SIRS.PartialProtection

open Real

variable {η μ e a₁ b₁ w₁ X₁ a₂ b₂ w₂ X₂ β : ℝ}

namespace Pt

theorem X_le (H₁ : Pt η μ e a₁ b₁ w₁ X₁) (H₂ : Pt η μ e a₂ b₂ w₂ X₂) (C : Consts η μ e) (hc : a₁ * b₂ ≤ a₂ * b₁) :
    X₁ * b₂ ≤ X₂ * b₁ := by
  have h1 := H₁.X_eq
  have h2 := H₂.X_eq
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_left hc (sub_pos.2 C.η_lt).le]

theorem w_lt (H₁ : Pt η μ e a₁ b₁ w₁ X₁) (H₂ : Pt η μ e a₂ b₂ w₂ X₂) (C : Consts η μ e) (hc : a₁ * b₂ ≤ a₂ * b₁)
    (hb : b₁ < b₂) : w₂ < w₁ := by
  have h1 := H₁.X_le H₂ C hc
  have h2 := H₂.X_pos C
  have h3 : X₁ < X₂ := by
    by_contra! h
    nlinarith [H₁.b_pos, H₂.b_pos, mul_lt_mul_of_pos_left hb h2, mul_le_mul_of_nonneg_right h H₂.b_pos.le]
  rw [H₁.w_eq, H₂.w_eq]
  nlinarith [mul_pos C.μ_pos (sub_pos.2 h3), mul_pos C.μ_pos (mul_pos C.e_pos (sub_pos.2 hb))]

end Pt

/-- A1 and B1: the later point lies above. -/
theorem not_both_of_upper_lower (H₁ : Pt η μ e a₁ b₁ w₁ X₁) (H₂ : Pt η μ e a₂ b₂ w₂ X₂) (C : Consts η μ e)
    (hc : a₁ * b₂ ≤ a₂ * b₁) (hb : b₁ < b₂) (hn₁ : ¬(a₁ = 1 ∧ b₁ = 1)) (hn₂ : ¬(a₂ = 1 ∧ b₂ = 1))
    (hu : w₁ ≤ b₁ / a₁ * X₁) (hl : b₂ / a₂ * X₂ ≤ w₂)
    (h₁ : 0 ≤ phi a₁ b₁ w₁ X₁ β) (h₂ : 0 ≤ phi a₂ b₂ w₂ X₂ β) : False := by
  have hw := H₁.w_lt H₂ C hc hb
  have hX := H₁.X_le H₂ C hc
  have hX₁ := H₁.X_pos C
  have hX₂ := H₂.X_pos C
  have hb₁ := H₁.b_pos
  have hb₂ := H₂.b_pos
  have ha₂ := H₂.a_pos
  rcases le_total β 1 with hβ | hβ
  · obtain ⟨h3, h4, h5, h6⟩ := H₁.of_upper C hn₁ hu hβ h₁
    have hX₂1 : 1 < X₂ := by
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_left hb hX₂, mul_le_mul_of_nonneg_right h hb₂.le, mul_lt_mul_of_pos_right h5 hb₂]
    have h7 := one_sub_inv_lt_log hX₂ hX₂1.ne'
    have h8 := phi_le_of_lower hb₂ hl h3.le
    have h9 : phi a₂ b₂ w₂ X₂ b₁ ≤ 1 - 1 / X₂ - log X₂ := by
      have e1 : phi a₂ b₂ w₂ X₂ b₁ = w₂ * ((b₂ - b₁) / b₂) + b₂ / a₂ * X₂ * ((X₂ * b₁ - b₂) / (b₂ * X₂)) - log X₂ := by
        unfold phi; field_simp; ring
      have h10 : 0 ≤ (b₂ - b₁) / b₂ := div_nonneg (by linarith) hb₂.le
      have h11 : 0 ≤ (X₂ * b₁ - b₂) / (b₂ * X₂) := div_nonneg (by nlinarith) (by positivity)
      have h12 := mul_le_mul_of_nonneg_right (show w₂ ≤ 1 by linarith) h10
      have h13 := mul_le_mul_of_nonneg_right (show b₂ / a₂ * X₂ ≤ 1 by linarith) h11
      have e2 : (b₂ - b₁) / b₂ + (X₂ * b₁ - b₂) / (b₂ * X₂) = 1 - 1 / X₂ := by field_simp; ring
      rw [e1]; linarith
    linarith
  · obtain ⟨h3, h4, h5, h6⟩ := H₂.of_lower C hn₂ hl hβ h₂
    have hX₁1 : X₁ < 1 := by
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_left hb hX₂, mul_le_mul_of_nonneg_right h hb₂.le, mul_lt_mul_of_pos_right h5 hb₁]
    have h7 := H₁.phi_b_div C hX₁1.ne (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have h8 : β ≤ b₁ / X₁ := by
      rw [le_div_iff₀ hX₁]
      have h9 : b₂ * X₁ ≤ b₁ := by nlinarith
      nlinarith
    linarith [phi_le_of_upper hb₁ hu h8]

/-- (5) -/
theorem phi_eq_upper (H : Pt η μ e a₂ b₂ w₂ X₂) (C : Consts η μ e) (β : ℝ) : phi a₂ b₂ w₂ X₂ β =
    w₂ * (1 - β / b₂) + β - b₂ / X₂ - log X₂ - η * (1 - b₂ / a₂) * (β - b₂ / X₂) := by
  have := H.a_pos.ne'
  have := H.b_pos.ne'
  have := (H.X_pos C).ne'
  have h : X₂ / a₂ = 1 - η * (1 - b₂ / a₂) := by rw [H.X_eq]; field_simp; ring
  have h1 : b₂ / a₂ = b₂ / X₂ * (X₂ / a₂) := by field_simp
  have h2 : b₂ / a₂ * (1 - β * X₂ / b₂) = b₂ / X₂ * (X₂ / a₂) - β * (X₂ / a₂) := by field_simp
  unfold phi
  rw [h2, h]
  ring

/-- (7), as an equation -/
theorem phi_eq_lower (H : Pt η μ e a₁ b₁ w₁ X₁) (C : Consts η μ e) (W β : ℝ) : -phi a₁ b₁ w₁ X₁ β =
    (w₁ - W) * (β / b₁ - 1) + aux W β b₁ X₁ + (b₁ / a₁ - b₁ / X₁) * (1 - β * X₁ / b₁) := by
  have := H.a_pos.ne'
  have := H.b_pos.ne'
  have := (H.X_pos C).ne'
  unfold phi aux
  field_simp
  ring

/-- The last estimate in case A2. -/
theorem gap {Λ : ℝ} (hb₁ : 0 < b₁) (hbX : b₁ < X₁) (hX₁ : X₁ < 1) (hX₂ : 1 < X₂) (hΛ1 : 1 - 1 / X₂ < Λ) (hb₂ : 0 < b₂)
    (hb : b₁ < b₂) : b₁ / b₂ * (b₁ / X₁ - b₂ / X₂ - Λ) < Λ * (1 - X₁) / (X₂ - 1) := by
  have hX₁0 : 0 < X₁ := hb₁.trans hbX
  have hX₂0 : 0 < X₂ := one_pos.trans hX₂
  have hX₂1 : 0 < X₂ - 1 := by linarith
  have hi : 0 < 1 - 1 / X₂ := by rw [sub_pos, div_lt_one hX₂0]; exact hX₂
  have hΛ0 : 0 < Λ := hi.trans hΛ1
  have hpos : 0 < Λ * (1 - X₁) / (X₂ - 1) := div_pos (mul_pos hΛ0 (sub_pos.2 hX₁)) hX₂1
  have hr1 : b₁ / X₁ < 1 := (div_lt_one hX₁0).2 hbX
  have hr2 : 0 < b₁ / X₁ := by positivity
  have hy0 : 0 < b₁ / b₂ := by positivity
  have hy1 : b₁ / b₂ < 1 := (div_lt_one hb₂).2 hb
  have e2 : b₁ / b₂ * (b₁ / X₁ - b₂ / X₂ - Λ) = b₁ / X₁ * (b₁ / b₂ - X₁ / X₂) - b₁ / b₂ * Λ := by field_simp
  rw [e2]
  have h11 : 0 < X₁ / X₂ := by positivity
  have h13 : 0 < (1 - X₁) * (Λ * X₂ / (X₂ - 1) - 1) + X₁ * (Λ + 1 / X₂ - 1) := by
    refine add_pos (mul_pos (sub_pos.2 hX₁) ?_) (mul_pos hX₁0 (by linarith))
    rw [sub_pos, one_lt_div hX₂1]
    have := mul_lt_mul_of_pos_right hΛ1 hX₂0
    have e3 : (1 - 1 / X₂) * X₂ = X₂ - 1 := by field_simp
    linarith
  have e3 : (1 - X₁) * (Λ * X₂ / (X₂ - 1) - 1) + X₁ * (Λ + 1 / X₂ - 1) =
      Λ * (1 - X₁) / (X₂ - 1) - (1 - Λ - X₁ / X₂) := by field_simp; ring
  generalize b₁ / b₂ = y at *
  generalize b₁ / X₁ = r at *
  generalize X₁ / X₂ = q at *
  rcases le_or_gt y q with h9 | h9
  · have := mul_nonpos_of_nonneg_of_nonpos hr2.le (sub_nonpos.2 h9)
    linarith [mul_pos hy0 hΛ0]
  · have h10 : r * (y - q) ≤ y - q := mul_le_of_le_one_left (sub_pos.2 h9).le hr1.le
    rcases le_or_gt 1 Λ with h12 | h12
    · linarith [mul_le_mul_of_nonneg_left h12 hy0.le]
    · linarith [mul_le_mul_of_nonneg_right hy1.le (sub_pos.2 h12).le]

/-- (8), for `b₁ < a₁` -/
theorem loss_lt_gain {W βs Λ : ℝ} (H₁ : Pt η μ e a₁ b₁ w₁ X₁) (C : Consts η μ e) (hc : a₁ * b₂ ≤ a₂ * b₁) (hb : b₁ < b₂)
    (hba : b₂ < a₂) (hab : b₁ < a₁) (hX₁ : X₁ < 1) (hX₂ : 1 < X₂) (hΛ1 : 1 - 1 / X₂ < Λ) (hβX : β * X₁ < b₁)
    (hβ : b₂ / X₂ + Λ ≤ β) (hββ : 0 < β - βs) (hW : W = 1 + (1 - w₂) * (1 - X₁) / (X₂ - 1))
    (hD : η * (a₂ - b₂) * Λ ≤ (X₂ - w₂) * (β - βs)) :
    η * (a₁ - b₁) * (b₁ / a₁) * (b₁ / X₁ - β) < (W - b₁) * (β - βs) := by
  have hb₁ := H₁.b_pos
  have ha₁ := H₁.a_pos
  have hb₂ : 0 < b₂ := hb₁.trans hb
  have hX₁0 := H₁.X_pos C
  have hη := C.η_pos
  have hX₂1 : 0 < X₂ - 1 := by linarith
  have hbX : b₁ < X₁ := by have := H₁.X_eq; nlinarith [mul_lt_mul_of_pos_left hab (sub_pos.2 C.η_lt)]
  have hy0 : 0 < b₁ / b₂ := by positivity
  have hr0 : 0 < b₁ / X₁ - β := by rw [sub_pos, lt_div_iff₀ hX₁0]; exact hβX
  have hL : η * (a₂ - b₂) * (Λ * (1 - X₁) / (X₂ - 1)) ≤ (W - b₁) * (β - βs) := by
    have e2 : (1 - X₁) * (X₂ - w₂) / (X₂ - 1) = W - X₁ := by rw [hW]; field_simp; ring
    have h9 : (1 - X₁) * (X₂ - w₂) / (X₂ - 1) ≤ W - b₁ := by linarith
    have h10 := mul_le_mul_of_nonneg_right h9 hββ.le
    have h11 := mul_le_mul_of_nonneg_left hD (div_nonneg (sub_pos.2 hX₁).le hX₂1.le)
    have e2 : (1 - X₁) / (X₂ - 1) * ((X₂ - w₂) * (β - βs)) = (1 - X₁) * (X₂ - w₂) / (X₂ - 1) * (β - βs) := by ring
    have e3 : (1 - X₁) / (X₂ - 1) * (η * (a₂ - b₂) * Λ) = η * (a₂ - b₂) * (Λ * (1 - X₁) / (X₂ - 1)) := by ring
    linarith
  have hR : η * (a₁ - b₁) * (b₁ / a₁) * (b₁ / X₁ - β) ≤ η * (a₂ - b₂) * (b₁ / b₂ * (b₁ / X₁ - b₂ / X₂ - Λ)) := by
    have h9 : a₁ - b₁ ≤ b₁ / b₂ * (a₂ - b₂) := by
      have e2 : b₁ / b₂ * (a₂ - b₂) = a₂ * b₁ / b₂ - b₁ := by field_simp
      rw [e2]
      linarith [(le_div_iff₀ hb₂).2 hc]
    have h10 : b₁ / a₁ ≤ 1 := (div_le_one ha₁).2 hab.le
    have h11 : b₁ / X₁ - β ≤ b₁ / X₁ - b₂ / X₂ - Λ := by linarith
    calc η * (a₁ - b₁) * (b₁ / a₁) * (b₁ / X₁ - β) ≤ η * (a₁ - b₁) * 1 * (b₁ / X₁ - β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 (mul_nonneg hη.le (by linarith))) hr0.le
      _ ≤ η * (b₁ / b₂ * (a₂ - b₂)) * 1 * (b₁ / X₁ - b₂ / X₂ - Λ) := by
          refine mul_le_mul ?_ h11 hr0.le ?_
          · rw [mul_one, mul_one]; exact mul_le_mul_of_nonneg_left h9 hη.le
          · rw [mul_one]; exact mul_nonneg hη.le (mul_nonneg hy0.le (by linarith))
      _ = _ := by ring
  exact hR.trans_lt ((mul_lt_mul_of_pos_left (gap hb₁ hbX hX₁ hX₂ hΛ1 hb₂ hb)
    (mul_pos hη (by linarith))).trans_le hL)

/-- A2 -/
theorem not_both_of_lower_upper_of_le (H₁ : Pt η μ e a₁ b₁ w₁ X₁) (H₂ : Pt η μ e a₂ b₂ w₂ X₂) (C : Consts η μ e)
    (hc : a₁ * b₂ ≤ a₂ * b₁) (hb : b₁ < b₂) (hn₂ : ¬(a₂ = 1 ∧ b₂ = 1))
    (hl : b₁ / a₁ * X₁ ≤ w₁) (hu : w₂ ≤ b₂ / a₂ * X₂) (hβ : β ≤ 1)
    (h₁ : 0 ≤ phi a₁ b₁ w₁ X₁ β) (h₂ : 0 ≤ phi a₂ b₂ w₂ X₂ β) : False := by
  obtain ⟨hbβ, hω1, hX₂, ha₂⟩ := H₂.of_upper C hn₂ hu hβ h₂
  have hb₁ := H₁.b_pos
  have hb₂ := H₂.b_pos
  have ha₁ := H₁.a_pos
  have ha₂0 := H₂.a_pos
  have hX₁0 := H₁.X_pos C
  have hX₂0 := H₂.X_pos C
  have hη := C.η_pos
  set Λ := log X₂ with hΛ
  have hΛ1 : 1 - 1 / X₂ < Λ := one_sub_inv_lt_log hX₂0 hX₂.ne'
  have hi : 0 < 1 - 1 / X₂ := by rw [sub_pos, div_lt_one hX₂0]; exact hX₂
  have hΛ0 : 0 < Λ := hi.trans hΛ1
  have hX₂a := H₂.X_lt_a C (by linarith)
  have hω := H₂.w_nonneg
  have hωb : w₂ < b₂ := by
    refine hu.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ ha₂0]
    exact mul_lt_mul_of_pos_left hX₂a hb₂
  -- the later point
  have hX₁ : X₁ < 1 := by
    by_contra! h
    have ha := H₁.a_gt C h (by linarith)
    rcases h.lt_or_eq with h3 | h3
    · linarith [H₁.phi_b C (Or.inl ⟨h3, (H₁.tX_lt C (by linarith) ha).le⟩), phi_le_of_lower hb₁ hl (show b₁ ≤ β by linarith)]
    · have hw : 1 < w₁ := by
        rw [H₁.w_eq, ← h3]
        nlinarith [mul_pos C.μ_pos (mul_pos C.e_pos (show 0 < 1 - b₁ by linarith))]
      have ht : b₁ / a₁ < 1 := by rw [div_lt_one ha₁]; linarith
      have e1 : phi a₁ b₁ w₁ X₁ β = -((w₁ - b₁ / a₁) * ((β - b₁) / b₁)) := by
        unfold phi; rw [← h3, log_one]; field_simp; ring
      have := mul_pos (show 0 < w₁ - b₁ / a₁ by linarith) (div_pos (show 0 < β - b₁ by linarith) hb₁)
      linarith
  have hw₁ : 1 ≤ w₁ := by
    by_contra! h; linarith [H₁.one_lt_b C hX₁.le h]
  have hβX : β * X₁ < b₁ := by
    by_contra! h
    have h3 : b₁ / X₁ ≤ β := by rwa [div_le_iff₀ hX₁0]
    linarith [phi_le_of_lower hb₁ hl h3,
      H₁.phi_b_div C hX₁.ne (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  have hX₂1 : 0 < X₂ - 1 := by linarith
  set W := 1 + (1 - w₂) * (1 - X₁) / (X₂ - 1) with hW
  set βs := b₂ * (b₂ / X₂ + Λ - w₂) / (b₂ - w₂) with hβs
  have hbω : 0 < b₂ - w₂ := by linarith
  have A : Aux X₁ X₂ w₂ b₂ W βs := ⟨hX₁0, hX₁.le, hX₂, hω, hω1.le, hωb, hW, by rw [hβs, div_mul_cancel₀ _ hbω.ne']⟩
  have hWw : W ≤ w₁ := by
    have h3 : 1 - w₂ ≤ μ * (X₂ - 1) := by
      have := H₂.w_eq
      nlinarith [mul_pos C.μ_pos (mul_pos C.e_pos (show 0 < 1 - b₂ by linarith))]
    have h4 : μ * (1 - X₁) ≤ w₁ - 1 := by
      have := H₁.w_eq
      nlinarith [mul_pos C.μ_pos (mul_pos C.e_pos (show 0 < 1 - b₁ by linarith))]
    have h5 : (1 - w₂) * (1 - X₁) / (X₂ - 1) ≤ μ * (1 - X₁) := by
      rw [div_le_iff₀ hX₂1]
      nlinarith [mul_le_mul_of_nonneg_right h3 (sub_pos.2 hX₁).le]
    linarith
  -- the lower bound for `β`
  have hs : Λ ≤ βs - b₂ / X₂ := by
    have h3 := A.sub_eq
    rw [← hΛ] at h3
    have h4 : Λ * (b₂ - w₂) ≤ (βs - b₂ / X₂) * (b₂ - w₂) := by
      rw [h3]
      have : b₂ * (1 - 1 / X₂) ≤ Λ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hω]
    exact le_of_mul_le_mul_right h4 hbω
  have hD : η * (a₂ - b₂) * Λ ≤ (X₂ - w₂) * (β - βs) ∧ βs ≤ β := by
    have h3 := phi_eq_upper H₂ C βs
    have h4 := phi_sub (a := a₂) (b := b₂) (w := w₂) (X := X₂) β βs
    have h5 : w₂ * (1 - βs / b₂) + βs - b₂ / X₂ - Λ = 0 := by
      have h6 := A.β_eq
      rw [← hΛ] at h6
      field_simp at h6 ⊢
      linarith
    rw [← hΛ, h5] at h3
    have ht : b₂ / a₂ < 1 := by rw [div_lt_one ha₂0]; linarith
    have h7 : η * (1 - b₂ / a₂) * Λ ≤ η * (1 - b₂ / a₂) * (βs - b₂ / X₂) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hη.le (by linarith))
    have h7' : 0 < η * (1 - b₂ / a₂) * Λ := mul_pos (mul_pos hη (by linarith)) hΛ0
    have h8 : η * (1 - b₂ / a₂) * Λ ≤ (b₂ / a₂ * X₂ - w₂) * ((β - βs) / b₂) := by linarith
    have hββ : βs ≤ β := by
      by_contra! h9
      have := mul_nonneg (sub_nonneg.2 hu) (div_nonneg (sub_nonneg.2 h9.le) hb₂.le)
      have e1 : (β - βs) / b₂ = -((βs - β) / b₂) := by ring
      rw [e1] at h8
      linarith
    refine ⟨?_, hββ⟩
    have h9 : b₂ / a₂ * X₂ - w₂ ≤ b₂ / a₂ * (X₂ - w₂) := by nlinarith
    have h10 := h8.trans (mul_le_mul_of_nonneg_right h9 (div_nonneg (sub_nonneg.2 hββ) hb₂.le))
    have e1 : η * (1 - b₂ / a₂) * Λ = (η * (a₂ - b₂) * Λ) / a₂ := by field_simp
    have e2 : b₂ / a₂ * (X₂ - w₂) * ((β - βs) / b₂) = (X₂ - w₂) * (β - βs) / a₂ := by field_simp
    rw [e1, e2] at h10
    exact (div_le_div_iff_of_pos_right ha₂0).1 h10
  obtain ⟨hD, hββ⟩ := hD
  have hXω : 0 < X₂ - w₂ := by linarith
  have hab : 0 < η * (a₂ - b₂) := mul_pos hη (by linarith)
  have hββ' : 0 < β - βs := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hXω.le h
    linarith [mul_pos hab hΛ0]
  -- the later point, continued
  have hW1 := A.one_le_W
  have h3 := phi_eq_lower H₁ C W β
  have h4 : 0 ≤ (w₁ - W) * (β / b₁ - 1) :=
    mul_nonneg (by linarith) (by rw [sub_nonneg, one_le_div hb₁]; linarith)
  have h5 : aux W β b₁ X₁ = aux W βs b₁ X₁ + (W - b₁) * (β - βs) / b₁ := by unfold aux; field_simp; ring
  have h6 := A.aux_nonneg_of_le (by linarith) hb₁ hb.le
  have h7 : 0 < (W - b₁) * (β - βs) / b₁ := div_pos (mul_pos (by linarith) hββ') hb₁
  have h8 : 0 < 1 - β * X₁ / b₁ := by rw [sub_pos, div_lt_one hb₁]; exact hβX
  rcases le_or_gt a₁ b₁ with hab₁ | hab₁
  · have h9 : a₁ ≤ X₁ := by have := H₁.X_eq; nlinarith
    have h10 : b₁ / X₁ ≤ b₁ / a₁ := div_le_div_of_nonneg_left hb₁.le ha₁ h9
    linarith [mul_nonneg (sub_nonneg.2 h10) h8.le]
  · have e1 : (b₁ / a₁ - b₁ / X₁) * (1 - β * X₁ / b₁) = -(η * (a₁ - b₁) * (b₁ / a₁) * (b₁ / X₁ - β) / b₁) := by
      have h9 : a₁ - X₁ = η * (a₁ - b₁) := by rw [H₁.X_eq]; ring
      rw [← h9]; field_simp; ring
    have h9 := loss_lt_gain H₁ C hc hb (by linarith) hab₁ hX₁ hX₂ hΛ1 hβX (by linarith) hββ' hW hD
    have h10 := (div_lt_div_iff_of_pos_right hb₁).2 h9
    rw [e1] at h3
    linarith

end SIRS.PartialProtection
