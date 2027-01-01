module

public import SIRS.PartialProtection.Pair

@[expose] public section

/-!
# The inequality for the bounds on `β`

Case B2 and the end of Satz A in `verallgemeinerung/schutzverlauf-zwei-schritte-lean/BEWEIS.md`.
-/

namespace SIRS.PartialProtection

open Real

variable {η μ e a₁ b₁ w₁ X₁ a₂ b₂ w₂ X₂ β : ℝ}

/-- (10) -/
theorem shift_le {W βs Λ : ℝ} (H₁ : Pt η μ e a₁ b₁ w₁ X₁) (H₂ : Pt η μ e a₂ b₂ w₂ X₂) (C : Consts η μ e)
    (hc : a₁ * b₂ ≤ a₂ * b₁) (hb1 : 1 < b₁) (hba : a₂ < b₂) (hX₁ : X₁ < 1) (hX₂ : 1 < X₂)
    (hω1 : w₂ ≤ 1) (hβb : β < b₁) (hy : b₂ / X₂ < b₁) (hΛ : Λ ≤ X₂ - 1)
    (hW : W = 1 + (1 - w₂) * (1 - X₁) / (X₂ - 1)) (hWb : b₁ ≤ W)
    (hs : (βs - b₂ / X₂) * (b₂ - w₂) = b₂ * (Λ - w₂ * (1 - 1 / X₂)))
    (hD : (b₂ / a₂ * X₂ - w₂) * (βs - β) ≤ η * (b₂ / a₂) * (b₂ - a₂) * (βs - b₂ / X₂)) :
    (W - b₁) * (βs - β) ≤ (b₁ / a₁ - b₁ / X₁) * (b₁ - β * X₁) := by
  have hb₁ := H₁.b_pos
  have ha₁ := H₁.a_pos
  have hb₂ := H₂.b_pos
  have ha₂ := H₂.a_pos
  have hX₁0 := H₁.X_pos C
  have hX₂0 := H₂.X_pos C
  have hη := C.η_pos
  have hω := H₂.w_nonneg
  have hX₂1 : 0 < X₂ - 1 := by linarith
  have hbX₂ : X₂ < b₂ := H₂.X_lt_b C hba
  have ht₂ : 1 < b₂ / a₂ := (one_lt_div ha₂).2 hba
  have hab₁ : a₁ < b₁ := by
    have h1 : a₂ * b₁ < b₂ * b₁ := mul_lt_mul_of_pos_right hba hb₁
    nlinarith
  set K := η * (b₂ / a₂) * (b₂ - a₂) * (1 - X₁) / X₂ with hK
  have hK0 : 0 ≤ η * (b₂ / a₂) * (b₂ - a₂) := mul_nonneg (by positivity) (by linarith)
  -- the left side
  have hL : (W - b₁) * (βs - β) ≤ K := by
    have hWb0 : 0 ≤ W - b₁ := sub_nonneg.2 hWb
    have hslope : X₂ - w₂ ≤ b₂ / a₂ * X₂ - w₂ := by nlinarith
    have hXω : 0 < X₂ - w₂ := by linarith
    have hs1 : βs - b₂ / X₂ ≤ X₂ - 1 := by
      have h1 : b₂ * (Λ - w₂ * (1 - 1 / X₂)) ≤ (X₂ - 1) * (b₂ - w₂) := by
        have h2 : Λ - w₂ * (1 - 1 / X₂) ≤ (X₂ - 1) * (1 - w₂ / X₂) := by
          have e1 : (X₂ - 1) * (1 - w₂ / X₂) = X₂ - 1 - w₂ * (1 - 1 / X₂) := by field_simp
          linarith
        have h3 : w₂ / X₂ * b₂ ≥ w₂ := by
          rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hX₂0]
          exact mul_le_mul_of_nonneg_left hbX₂.le hω
        have h4 := mul_le_mul_of_nonneg_left h2 hb₂.le
        have h5 := mul_le_mul_of_nonneg_left h3 hX₂1.le
        linarith
      rw [← hs] at h1
      exact le_of_mul_le_mul_right h1 (by linarith)
    rcases le_or_gt βs β with h | h
    · refine (mul_nonpos_of_nonneg_of_nonpos hWb0 (by linarith)).trans ?_
      exact div_nonneg (mul_nonneg hK0 (by linarith)) hX₂0.le
    · have h1 : (X₂ - w₂) * (βs - β) ≤ η * (b₂ / a₂) * (b₂ - a₂) * (X₂ - 1) :=
        (mul_le_mul_of_nonneg_right hslope (by linarith)).trans (hD.trans (mul_le_mul_of_nonneg_left hs1 hK0))
      have h2 : W - b₁ ≤ (X₂ - w₂) * ((1 - X₁) / (X₂ * (X₂ - 1))) := by
        have h3 : (1 - w₂) * (1 - X₁) / (X₂ - 1) ≤ (X₂ - w₂) * ((1 - X₁) / (X₂ * (X₂ - 1))) := by
          have e1 : (X₂ - w₂) * ((1 - X₁) / (X₂ * (X₂ - 1))) - (1 - w₂) * (1 - X₁) / (X₂ - 1) =
              w₂ * (1 - X₁) / X₂ := by field_simp; ring
          have := div_nonneg (mul_nonneg hω (sub_pos.2 hX₁).le) hX₂0.le
          linarith
        linarith
      have hq : 0 ≤ (1 - X₁) / (X₂ * (X₂ - 1)) := div_nonneg (by linarith) (by positivity)
      calc (W - b₁) * (βs - β) ≤ (X₂ - w₂) * ((1 - X₁) / (X₂ * (X₂ - 1))) * (βs - β) :=
            mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = (1 - X₁) / (X₂ * (X₂ - 1)) * ((X₂ - w₂) * (βs - β)) := by ring
        _ ≤ (1 - X₁) / (X₂ * (X₂ - 1)) * (η * (b₂ / a₂) * (b₂ - a₂) * (X₂ - 1)) := mul_le_mul_of_nonneg_left h1 hq
        _ = K := by rw [hK]; field_simp
  -- the right side
  refine hL.trans ?_
  have e1 : b₁ / a₁ - b₁ / X₁ = η * (b₁ / a₁) * (b₁ - a₁) / X₁ := by
    have h1 : X₁ - a₁ = η * (b₁ - a₁) := by rw [H₁.X_eq]; ring
    have e2 : b₁ / a₁ - b₁ / X₁ = b₁ / a₁ * (X₁ - a₁) / X₁ := by field_simp
    rw [e2, h1]; ring
  have h1 : b₂ / a₂ ≤ b₁ / a₁ := by
    rw [div_le_div_iff₀ ha₂ ha₁]; linarith
  have h2 : (b₂ - a₂) / X₂ ≤ b₁ - a₁ := by
    have h3 : b₁ / b₂ * (b₂ - a₂) ≤ b₁ - a₁ := by
      have e2 : b₁ / b₂ * (b₂ - a₂) = b₁ - a₂ * b₁ / b₂ := by field_simp
      rw [e2]
      linarith [(le_div_iff₀ hb₂).2 hc]
    have h4 : 1 / X₂ ≤ b₁ / b₂ := by
      rw [div_le_div_iff₀ hX₂0 hb₂]
      rw [div_lt_iff₀ hX₂0] at hy; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ b₂ - a₂ by linarith)
    have e2 : 1 / X₂ * (b₂ - a₂) = (b₂ - a₂) / X₂ := by ring
    linarith
  have h3 : 1 - X₁ ≤ (b₁ - β * X₁) / X₁ := by
    rw [le_div_iff₀ hX₁0]
    nlinarith [mul_lt_mul_of_pos_right hβb hX₁0]
  calc K = η * (b₂ / a₂) * ((b₂ - a₂) / X₂) * (1 - X₁) := by rw [hK]; ring
    _ ≤ η * (b₁ / a₁) * (b₁ - a₁) * ((b₁ - β * X₁) / X₁) := by
        have hq : 0 ≤ (b₂ - a₂) / X₂ := div_nonneg (by linarith) hX₂0.le
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hη.le) h2 hq (by positivity)) h3 (by linarith) ?_
        exact mul_nonneg (by positivity) (by linarith)
    _ = _ := by rw [e1]; ring

/-- B2 -/
theorem not_both_of_lower_upper_of_ge (H₁ : Pt η μ e a₁ b₁ w₁ X₁) (H₂ : Pt η μ e a₂ b₂ w₂ X₂) (C : Consts η μ e)
    (hc : a₁ * b₂ ≤ a₂ * b₁) (hb : b₁ < b₂) (hn₁ : ¬(a₁ = 1 ∧ b₁ = 1))
    (hl : b₁ / a₁ * X₁ ≤ w₁) (hu : w₂ ≤ b₂ / a₂ * X₂) (hβ : 1 ≤ β)
    (h₁ : 0 ≤ phi a₁ b₁ w₁ X₁ β) (h₂ : 0 ≤ phi a₂ b₂ w₂ X₂ β) : False := by
  obtain ⟨hβb, hw₁, hX₁, ha₁1⟩ := H₁.of_lower C hn₁ hl hβ h₁
  have hb₁ := H₁.b_pos
  have hb₂ := H₂.b_pos
  have ha₁ := H₁.a_pos
  have ha₂0 := H₂.a_pos
  have hX₁0 := H₁.X_pos C
  have hX₂0 := H₂.X_pos C
  have hη := C.η_pos
  have hω := H₂.w_nonneg
  have hb1 : 1 < b₁ := by linarith
  -- the earlier point
  have hX₂ : 1 < X₂ := by
    by_contra! h
    have ha := H₂.a_lt C h (by linarith)
    have ht := H₂.lt_tX C (by linarith) ha
    rcases h.lt_or_eq with h3 | h3
    · linarith [H₂.phi_b C (Or.inr ⟨h3, ht.le⟩), phi_le_of_upper hb₂ hu (show β ≤ b₂ by linarith)]
    · have hw : w₂ < 1 := by
        rw [H₂.w_eq, h3]
        nlinarith [mul_pos C.μ_pos (mul_pos C.e_pos (show 0 < b₂ - 1 by linarith))]
      have e1 : phi a₂ b₂ w₂ X₂ β = -((b₂ / a₂ * X₂ - w₂) * ((b₂ - β) / b₂)) := by
        unfold phi; rw [h3, log_one]; field_simp; ring
      have := mul_pos (show 0 < b₂ / a₂ * X₂ - w₂ by linarith) (div_pos (show 0 < b₂ - β by linarith) hb₂)
      linarith
  set Λ := log X₂ with hΛ
  have hΛ1 : 1 - 1 / X₂ < Λ := one_sub_inv_lt_log hX₂0 hX₂.ne'
  have hΛ2 : Λ ≤ X₂ - 1 := log_le_sub_one_of_pos hX₂0
  have hi : 0 < 1 - 1 / X₂ := by rw [sub_pos, div_lt_one hX₂0]; exact hX₂
  have hX₂1 : 0 < X₂ - 1 := by linarith
  have hω2 : μ * (X₂ - 1) ≤ 1 - w₂ := by
    have := H₂.w_eq
    nlinarith [mul_pos C.μ_pos (mul_pos C.e_pos (show 0 < b₂ - 1 by linarith))]
  have hω1 : w₂ < 1 := by linarith [mul_pos C.μ_pos hX₂1]
  have ht₂ : Λ ≤ b₂ / a₂ * (X₂ - 1) := by
    have h3 : phi a₂ b₂ w₂ X₂ b₂ = b₂ / a₂ * (X₂ - 1) - log X₂ := by unfold phi; field_simp; ring
    have := phi_le_of_upper (a := a₂) (X := X₂) hb₂ hu (show β ≤ b₂ by linarith)
    linarith
  have htX : 1 < b₂ / a₂ * X₂ := by
    have h3 : (1 - 1 / X₂) * X₂ = X₂ - 1 := by field_simp
    have h4 : (1 - 1 / X₂) * 1 < (1 - 1 / X₂) * (b₂ / a₂ * X₂) := by nlinarith
    exact lt_of_mul_lt_mul_left h4 hi.le
  have hβX₂ : b₂ / X₂ < β := by
    by_contra! h
    linarith [phi_le_of_upper (a := a₂) hb₂ hu h,
      H₂.phi_b_div C hX₂.ne' (mul_nonpos_of_nonneg_of_nonpos hX₂1.le (by linarith))]
  have hM : X₂ * Λ ≤ b₂ * (X₂ - 1) := by
    rcases le_or_gt b₂ a₂ with h | h
    · have h3 : X₂ ≤ a₂ := by have := H₂.X_eq; nlinarith
      have h4 := mul_le_mul_of_nonneg_left ht₂ hX₂0.le
      have h5 : X₂ * (b₂ / a₂ * (X₂ - 1)) ≤ b₂ * (X₂ - 1) := by
        have e1 : X₂ * (b₂ / a₂ * (X₂ - 1)) = X₂ / a₂ * (b₂ * (X₂ - 1)) := by ring
        rw [e1]
        exact mul_le_of_le_one_left (mul_pos hb₂ hX₂1).le ((div_le_one ha₂0).2 h3)
      linarith
    · have h3 := H₂.X_lt_b C h
      nlinarith
  set W := 1 + (1 - w₂) * (1 - X₁) / (X₂ - 1) with hW
  set βs := b₂ * (b₂ / X₂ + Λ - w₂) / (b₂ - w₂) with hβs
  have hbω : 0 < b₂ - w₂ := by linarith
  have A : Aux X₁ X₂ w₂ b₂ W βs := ⟨hX₁0, hX₁.le, hX₂, hω, hω1.le, by linarith, hW, by
    rw [hβs, div_mul_cancel₀ _ hbω.ne']⟩
  -- the later point
  have hWw : w₁ < W := by
    have h3 : w₁ - 1 < μ * (1 - X₁) := by
      have := H₁.w_eq
      nlinarith [mul_pos C.μ_pos (mul_pos C.e_pos (show 0 < b₁ - 1 by linarith))]
    have h4 : μ * (1 - X₁) ≤ (1 - w₂) * (1 - X₁) / (X₂ - 1) := by
      rw [le_div_iff₀ hX₂1]
      nlinarith [mul_le_mul_of_nonneg_right hω2 (sub_pos.2 hX₁).le]
    linarith
  have haX : a₁ < X₁ := H₁.a_lt_X C (by linarith)
  have ht₁ : b₁ / X₁ < b₁ / a₁ := div_lt_div_of_pos_left hb₁ ha₁ haX
  have hWb : b₁ ≤ W := by
    have h3 := mul_lt_mul_of_pos_right ht₁ hX₁0
    have e1 : b₁ / X₁ * X₁ = b₁ := by field_simp
    linarith
  have hβX : β * X₁ < b₁ := by nlinarith
  have h3 := phi_eq_lower H₁ C W β
  have h4 : 0 < (w₁ - W) * (β / b₁ - 1) :=
    mul_pos_of_neg_of_neg (by linarith) (by rw [sub_neg, div_lt_one hb₁]; linarith)
  have h5 : aux W β b₁ X₁ = aux W βs b₁ X₁ - (W - b₁) * (βs - β) / b₁ := by unfold aux; field_simp; ring
  have h6 := A.aux_nonneg_of_one_lt hM hb1 hb.le hWb
  have hs := A.sub_eq
  rw [← hΛ] at hs
  have hs0 : 0 ≤ βs - b₂ / X₂ := by
    have h7 : 0 ≤ (βs - b₂ / X₂) * (b₂ - w₂) := by
      rw [hs]; exact mul_nonneg hb₂.le (by nlinarith)
    exact nonneg_of_mul_nonneg_left h7 hbω
  -- (5) at `βs`
  have hD : (b₂ / a₂ * X₂ - w₂) * ((βs - β) / b₂) ≤ -(η * (1 - b₂ / a₂) * (βs - b₂ / X₂)) := by
    have h7 := phi_eq_upper H₂ C βs
    have h8 := phi_sub (a := a₂) (b := b₂) (w := w₂) (X := X₂) βs β
    have h9 : w₂ * (1 - βs / b₂) + βs - b₂ / X₂ - Λ = 0 := by
      have h6 := A.β_eq
      rw [← hΛ] at h6
      field_simp at h6 ⊢
      linarith
    rw [← hΛ, h9] at h7
    linarith
  rcases le_or_gt b₂ a₂ with h | h
  · have hββ : βs ≤ β := by
      by_contra! h7
      have h8 := mul_pos (show 0 < b₂ / a₂ * X₂ - w₂ by linarith) (div_pos (sub_pos.2 h7) hb₂)
      have h9 := mul_nonneg (mul_nonneg hη.le (sub_nonneg.2 ((div_le_one ha₂0).2 h))) hs0
      linarith
    have h7 : (W - b₁) * (βs - β) / b₁ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hb₁.le
    have h8 : 0 < (b₁ / a₁ - b₁ / X₁) * (1 - β * X₁ / b₁) :=
      mul_pos (by linarith) (by rw [sub_pos, div_lt_one hb₁]; exact hβX)
    linarith
  · have h7 := shift_le (βs := βs) H₁ H₂ C hc hb1 h hX₁ hX₂ hω1.le hβb (by linarith) hΛ2 hW hWb hs (by
      have h8 := mul_le_mul_of_nonneg_right hD hb₂.le
      have e1 : (b₂ / a₂ * X₂ - w₂) * ((βs - β) / b₂) * b₂ = (b₂ / a₂ * X₂ - w₂) * (βs - β) := by field_simp
      have e2 : -(η * (1 - b₂ / a₂) * (βs - b₂ / X₂)) * b₂ = η * (b₂ / a₂) * (b₂ - a₂) * (βs - b₂ / X₂) := by
        field_simp; ring
      rwa [e1, e2] at h8)
    have h8 := div_le_div_of_nonneg_right h7 hb₁.le
    have e1 : (b₁ / a₁ - b₁ / X₁) * (b₁ - β * X₁) / b₁ = (b₁ / a₁ - b₁ / X₁) * (1 - β * X₁ / b₁) := by field_simp
    rw [e1] at h8
    linarith

/-- Satz A: no `β` is excluded at a lower and at an upper point of the same curve. -/
theorem not_both (H₁ : Pt η μ e a₁ b₁ w₁ X₁) (H₂ : Pt η μ e a₂ b₂ w₂ X₂) (C : Consts η μ e)
    (hc₁ : b₁ ≤ b₂ → a₁ * b₂ ≤ a₂ * b₁) (hc₂ : b₂ ≤ b₁ → a₂ * b₁ ≤ a₁ * b₂)
    (hn₁ : ¬(a₁ = 1 ∧ b₁ = 1)) (hn₂ : ¬(a₂ = 1 ∧ b₂ = 1))
    (hl : b₁ / a₁ * X₁ ≤ w₁) (hu : w₂ ≤ b₂ / a₂ * X₂)
    (h₁ : 0 ≤ phi a₁ b₁ w₁ X₁ β) (h₂ : 0 ≤ phi a₂ b₂ w₂ X₂ β) : False := by
  rcases lt_trichotomy b₁ b₂ with h | h | h
  · rcases le_total β 1 with hβ | hβ
    · exact not_both_of_lower_upper_of_le H₁ H₂ C (hc₁ h.le) h hn₂ hl hu hβ h₁ h₂
    · exact not_both_of_lower_upper_of_ge H₁ H₂ C (hc₁ h.le) h hn₁ hl hu hβ h₁ h₂
  · -- the same point
    subst h
    have ha : a₁ = a₂ := mul_right_cancel₀ H₁.b_pos.ne' (le_antisymm (hc₁ le_rfl) (hc₂ le_rfl))
    subst ha
    have hX : X₁ = X₂ := H₁.X_eq.trans H₂.X_eq.symm
    subst hX
    have hw : w₁ = w₂ := H₁.w_eq.trans H₂.w_eq.symm
    subst hw
    rcases le_total β 1 with hβ | hβ
    · have h3 := phi_le_of_upper H₁.b_pos hu hβ
      linarith [(H₁.of_lower C hn₁ hl le_rfl (h₁.trans h3)).1, (H₁.of_upper C hn₁ hu hβ h₁).1]
    · have h3 := phi_le_of_lower H₁.b_pos hl hβ
      linarith [(H₁.of_lower C hn₁ hl hβ h₁).1, (H₁.of_upper C hn₁ hu le_rfl (h₁.trans h3)).1]
  · exact not_both_of_upper_lower H₂ H₁ C (hc₂ h.le) h hn₂ hn₁ hu hl h₂ h₁

end SIRS.PartialProtection
