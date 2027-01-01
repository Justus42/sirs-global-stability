module

public import SIRS.PartialProtection.Inequality

@[expose] public section

/-!
# Three auxiliary inequalities

Lemmas 2 to 4 in `verallgemeinerung/schutzverlauf-zwei-schritte-lean/BEWEIS.md`. Of the logarithm only `1 - 1 / r ≤ log r ≤ r - 1` is
used.
-/

namespace SIRS.PartialProtection

open Real

/-- `W * (β / b - 1) + b / x - β + log x` -/
noncomputable def aux (W β b x : ℝ) : ℝ := W * (β / b - 1) + b / x - β + log x

/-- `x < 1 < ξ`, `W` and `β` are as in section 2.2 of the text, `b` is called `b₂` there. -/
structure Aux (x ξ ω b W β : ℝ) : Prop where
  x_pos : 0 < x
  x_le : x ≤ 1
  ξ_gt : 1 < ξ
  ω_nonneg : 0 ≤ ω
  ω_le : ω ≤ 1
  ω_lt : ω < b
  W_eq : W = 1 + (1 - ω) * (1 - x) / (ξ - 1)
  β_eq : β * (b - ω) = b * (b / ξ + log ξ - ω)

namespace Aux

variable {x ξ ω b W β : ℝ}

theorem b_pos (H : Aux x ξ ω b W β) : 0 < b := H.ω_nonneg.trans_lt H.ω_lt

theorem one_le_W (H : Aux x ξ ω b W β) : 1 ≤ W := by
  rw [H.W_eq]
  have := div_nonneg (mul_nonneg (sub_nonneg.2 H.ω_le) (sub_nonneg.2 H.x_le)) (sub_pos.2 H.ξ_gt).le
  linarith

theorem log_lower (H : Aux x ξ ω b W β) : 1 - 1 / ξ < log ξ :=
  one_sub_inv_lt_log (one_pos.trans H.ξ_gt) H.ξ_gt.ne'

/-- (4) -/
theorem sub_eq (H : Aux x ξ ω b W β) : (β - b / ξ) * (b - ω) = b * (log ξ - ω * (1 - 1 / ξ)) := by
  rw [sub_mul, H.β_eq]; ring

theorem v_eq (H : Aux x ξ ω b W β) : (b - ω) * (β / b - 1) = b * (1 / ξ + log ξ / b - 1) := by
  have := H.b_pos.ne'
  have h := H.β_eq
  have : 0 < ξ := one_pos.trans H.ξ_gt
  field_simp at h ⊢
  linarith

/-- The expression in the proofs of Lemmas 2 and 4, before the estimates. -/
theorem aux_eq (H : Aux x ξ ω b W β) : aux W β b x =
    (1 - b) * (1 + (1 - x) / (ξ - 1)) * (β / b - 1) + b * ((1 - x) / (ξ - 1)) * (1 / ξ + log ξ / b - 1) +
      b * (1 / x - 1) + log x := by
  have h1 := H.v_eq
  have hb := H.b_pos.ne'
  have e : β = b * (1 + (β / b - 1)) := by field_simp; ring
  have h2 : aux W β b x = W * (β / b - 1) + b / x - b * (1 + (β / b - 1)) + log x := by rw [← e]; rfl
  rw [h2, H.W_eq]
  linear_combination ((1 - x) / (ξ - 1)) * h1

theorem v₀_ge (H : Aux x ξ ω b W β) : (1 - 1 / ξ) * ((1 - b) / b) ≤ 1 / ξ + log ξ / b - 1 := by
  have h1 := div_le_div_of_nonneg_right H.log_lower.le H.b_pos.le
  have hb := H.b_pos.ne'
  have e : (1 - 1 / ξ) * ((1 - b) / b) = 1 / ξ + (1 - 1 / ξ) / b - 1 := by field_simp; ring
  linarith

theorem v_ge (H : Aux x ξ ω b W β) (hb : b ≤ 1) :
    0 ≤ 1 / ξ + log ξ / b - 1 ∧ 1 / ξ + log ξ / b - 1 ≤ β / b - 1 := by
  have h1 : 0 ≤ 1 / ξ + log ξ / b - 1 := by
    refine le_trans (mul_nonneg ?_ (div_nonneg (sub_nonneg.2 hb) H.b_pos.le)) H.v₀_ge
    rw [sub_nonneg, div_le_one (one_pos.trans H.ξ_gt)]; exact H.ξ_gt.le
  refine ⟨h1, ?_⟩
  have h2 := H.v_eq
  by_contra! h3
  have h4 := mul_lt_mul_of_pos_left h3 (sub_pos.2 H.ω_lt)
  nlinarith [mul_nonneg H.ω_nonneg h1]

theorem b_le_β (H : Aux x ξ ω b W β) (hb : b ≤ 1) : b ≤ β := by
  obtain ⟨h1, h2⟩ := H.v_ge hb
  have := (le_div_iff₀ H.b_pos).1 (show 1 ≤ β / b by linarith)
  linarith

/-- Lemma 2 -/
theorem aux_nonneg (H : Aux x ξ ω b W β) (hb : b ≤ 1) : 0 ≤ aux W β b x := by
  obtain ⟨h1, h2⟩ := H.v_ge hb
  have hb0 := H.b_pos
  have hx := H.x_pos
  have hξ : 0 < ξ := one_pos.trans H.ξ_gt
  have hξ1 := sub_pos.2 H.ξ_gt
  set v₀ := 1 / ξ + log ξ / b - 1 with hv₀
  have hE : 0 ≤ (1 - x) / (ξ - 1) := div_nonneg (sub_nonneg.2 H.x_le) hξ1.le
  have h3 : (1 - b) * (1 + (1 - x) / (ξ - 1)) * v₀ ≤ (1 - b) * (1 + (1 - x) / (ξ - 1)) * (β / b - 1) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.2 hb) (by linarith))
  have h4 : (1 - b + (1 - x) / (ξ - 1)) * ((1 - 1 / ξ) * ((1 - b) / b)) ≤ (1 - b + (1 - x) / (ξ - 1)) * v₀ :=
    mul_le_mul_of_nonneg_left H.v₀_ge (by linarith)
  have e1 : (1 - b + (1 - x) / (ξ - 1)) * ((1 - 1 / ξ) * ((1 - b) / b)) =
      (1 - b) / b * ((1 - b) * (1 - 1 / ξ) + (1 - x) * (1 / ξ)) := by field_simp
  rw [H.aux_eq, ← hv₀]
  have hq : 0 ≤ (1 - b) / b := div_nonneg (sub_nonneg.2 hb) hb0.le
  have hi : 0 < 1 / ξ := by positivity
  have hi1 : 1 / ξ < 1 := (div_lt_one hξ).2 H.ξ_gt
  rcases le_or_gt x b with hxb | hxb
  · have h5 : 1 - b ≤ (1 - b) * (1 - 1 / ξ) + (1 - x) * (1 / ξ) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hq
    have h7 : log x = log b + log (x / b) := by rw [log_div hx.ne' hb0.ne']; ring
    have h8 := one_sub_inv_le_log hb0
    have h9 := one_sub_inv_le_log (div_pos hx hb0)
    rw [one_div_div] at h9
    have e2 : (1 - b) / b * (1 - b) + b * (1 / x - 1) + (1 - 1 / b + (1 - b / x)) = 0 := by field_simp; ring
    linarith
  · have h5 : 1 - x ≤ (1 - b) * (1 - 1 / ξ) + (1 - x) * (1 / ξ) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hq
    set s := √x with hs
    have hs0 : 0 < s := sqrt_pos.2 hx
    have hsx : x = s ^ 2 := (sq_sqrt hx.le).symm
    have h7 : log x = 2 * log s := by rw [hsx, log_pow]; push_cast; ring
    have h8 := one_sub_inv_le_log hs0
    have h9 : 2 / s ≤ 1 / b + b / x := by
      have e2 : 1 / b + b / x - 2 / s = (s - b) ^ 2 / (b * s ^ 2) := by rw [hsx]; field_simp; ring
      have : 0 ≤ (s - b) ^ 2 / (b * s ^ 2) := by positivity
      linarith
    have h10 := mul_le_mul_of_nonneg_left h9 (sub_nonneg.2 H.x_le)
    have e2 : (1 - b) / b * (1 - x) + b * (1 / x - 1) = (1 - x) * (1 / b + b / x) - (1 - x) := by field_simp; ring
    have e3 : (1 - x) * (2 / s) - (1 - x) + 2 * (1 - 1 / s) = (1 - s) ^ 2 := by rw [hsx]; field_simp; ring
    nlinarith [sq_nonneg (1 - s)]

/-- Lemma 3 -/
theorem aux_nonneg_of_le (H : Aux x ξ ω b W β) (hb : b ≤ 1) {b₁ : ℝ} (h0 : 0 < b₁) (h1 : b₁ ≤ b) : 0 ≤ aux W β b₁ x := by
  have hx := H.x_pos
  have hbβ := H.b_le_β hb
  have hξ1 := sub_pos.2 H.ξ_gt
  -- comparison with the point `(r * x, r * b₁)`
  have key : ∀ r, 1 ≤ r → r * x ≤ 1 → r * b₁ ≤ b →
      aux (1 + (1 - ω) * (1 - r * x) / (ξ - 1)) β (r * b₁) (r * x) ≤ aux W β b₁ x := by
    intro r hr hrx hrb
    have hr0 : 0 < r := one_pos.trans_le hr
    set W' := 1 + (1 - ω) * (1 - r * x) / (ξ - 1) with hW'
    have h2 : 1 ≤ W' := by
      have := div_nonneg (mul_nonneg (sub_nonneg.2 H.ω_le) (sub_nonneg.2 hrx)) hξ1.le
      linarith
    have h3 : W' ≤ W := by
      rw [H.W_eq, hW']
      have : x ≤ r * x := le_mul_of_one_le_left hx.le hr
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show 1 - r * x ≤ 1 - x by linarith)
        (sub_nonneg.2 H.ω_le)) hξ1.le
      linarith
    have h4 : r ≤ β / b₁ := (le_div_iff₀ h0).2 (hrb.trans hbβ)
    have h5 := log_le_sub_one_of_pos hr0
    have h6 : log (r * x) = log r + log x := log_mul hr0.ne' hx.ne'
    have h7 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ β / b₁ - 1 by linarith)
    have h8 : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr0]; exact hr
    have h9 : r * (1 - 1 / r) ≤ W' * (β / b₁) * (1 - 1 / r) := mul_le_mul_of_nonneg_right (by nlinarith) h8
    have e1 : r * (1 - 1 / r) = r - 1 := by field_simp
    have e2 : β / (r * b₁) = β / b₁ * (1 / r) := by field_simp
    have e3 : r * b₁ / (r * x) = b₁ / x := by field_simp
    unfold aux
    rw [e2, e3, h6]
    linarith
  rcases le_or_gt (b / b₁) (1 / x) with h | h
  · have h2 : b / b₁ * b₁ = b := by field_simp
    have h3 : b / b₁ * x ≤ 1 := by rwa [le_div_iff₀ hx] at h
    have h4 := key (b / b₁) ((one_le_div h0).2 h1) h3 h2.le
    rw [h2] at h4
    refine le_trans (aux_nonneg (ξ := ξ) (ω := ω) ⟨by have := H.b_pos; positivity, h3, H.ξ_gt, H.ω_nonneg, H.ω_le, H.ω_lt,
      rfl, H.β_eq⟩ hb) h4
  · have h2 : 1 / x * x = 1 := by field_simp
    have h3 : 1 / x * b₁ ≤ b := by rw [lt_div_iff₀ h0] at h; exact h.le
    have h4 := key (1 / x) ((one_le_div hx).2 H.x_le) h2.le h3
    rw [h2] at h4
    refine le_trans ?_ h4
    set b' := 1 / x * b₁ with hb'
    have h5 : 0 < b' := by positivity
    have e1 : aux (1 + (1 - ω) * (1 - 1) / (ξ - 1)) β b' 1 = (β - b') * (1 - b') / b' := by
      unfold aux; rw [log_one]; field_simp; ring
    rw [e1]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h5.le

/-- Lemma 4 -/
theorem aux_nonneg_of_one_lt (H : Aux x ξ ω b W β) (hM : ξ * log ξ ≤ b * (ξ - 1)) {b₁ : ℝ} (h1 : 1 < b₁) (h2 : b₁ ≤ b)
    (hW : b₁ ≤ W) : 0 ≤ aux W β b₁ x := by
  have hx := H.x_pos
  have hb := H.b_pos
  have h0 : 0 < b₁ := one_pos.trans h1
  have hξ : 0 < ξ := one_pos.trans H.ξ_gt
  have hξ1 := sub_pos.2 H.ξ_gt
  have hlogx := one_sub_inv_le_log hx
  have hx1 : 0 ≤ (1 - x) / x := div_nonneg (sub_nonneg.2 H.x_le) hx.le
  have mono : ∀ {γ γ' : ℝ}, γ ≤ γ' → aux W γ b₁ x ≤ aux W γ' b₁ x := by
    intro γ γ' h
    have e : aux W γ' b₁ x - aux W γ b₁ x = (W - b₁) * (γ' - γ) / b₁ := by unfold aux; field_simp; ring
    have := div_nonneg (mul_nonneg (sub_nonneg.2 hW) (sub_nonneg.2 h)) h0.le
    linarith
  have e0 : b₁ * (1 / x - 1) + (1 - 1 / x) = (b₁ - 1) * ((1 - x) / x) := by field_simp; ring
  rcases le_or_gt b₁ β with h | hβ
  · refine le_trans ?_ (mono h)
    have e1 : aux W b₁ b₁ x = b₁ * (1 / x - 1) + log x := by unfold aux; field_simp; ring
    have := mul_nonneg (sub_pos.2 h1).le hx1
    rw [e1]; linarith
  rcases le_or_gt ω (b / ξ) with hω | hω
  · -- `M ≤ β < b₁`
    set M := ξ * log ξ / (ξ - 1) with hMd
    have hL : log ξ = M * (1 - 1 / ξ) := by rw [hMd]; field_simp
    have hMb : M ≤ b := (div_le_iff₀ hξ1).2 hM
    have hM1 : 1 ≤ M := by
      rw [hMd, le_div_iff₀ hξ1]
      have h3 := mul_le_mul_of_nonneg_left H.log_lower.le hξ.le
      have e1 : ξ * (1 - 1 / ξ) = ξ - 1 := by field_simp
      linarith
    have hMβ : M ≤ β := by
      have h3 := mul_nonneg (sub_nonneg.2 hMb) (sub_nonneg.2 hω)
      have e1 : (β - M) * (b - ω) = (b - M) * (b / ξ - ω) := by rw [sub_mul, H.β_eq, hL]; ring
      by_contra! h4
      have := mul_neg_of_neg_of_pos (sub_neg.2 h4) (sub_pos.2 H.ω_lt)
      linarith
    have hω1 : ω < b₁ := H.ω_le.trans_lt h1
    -- the zero `β'` that belongs to `b₁`
    set β' := b₁ * (b₁ / ξ + log ξ - ω) / (b₁ - ω) with hβ'
    have H' : Aux x ξ ω b₁ W β' := ⟨hx, H.x_le, H.ξ_gt, H.ω_nonneg, H.ω_le, hω1, H.W_eq, by
      rw [hβ', div_mul_cancel₀ _ (sub_pos.2 hω1).ne']⟩
    have hββ : β' ≤ β := by
      rw [hβ', div_le_iff₀ (sub_pos.2 hω1)]
      have e1 : b * (β * (b₁ - ω) - b₁ * (b₁ / ξ + log ξ - ω)) = (b - b₁) * (b * b₁ / ξ - ω * β) := by
        linear_combination b₁ * H.β_eq
      have h3 : ω * β ≤ b * b₁ / ξ := by
        have h4 := mul_le_mul hω hβ.le (by linarith) (by positivity)
        rwa [div_mul_eq_mul_div] at h4
      have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)
      rw [← e1] at h4
      linarith [nonneg_of_mul_nonneg_right h4 hb]
    refine le_trans ?_ (mono hββ)
    have hMb₁ : M ≤ b₁ := by linarith
    have hv₀ : 1 / ξ + log ξ / b₁ - 1 = -((1 - 1 / ξ) * ((b₁ - M) / b₁)) := by rw [hL]; field_simp; ring
    have hi1 : 0 < 1 - 1 / ξ := by rw [sub_pos, div_lt_one hξ]; exact H.ξ_gt
    have hv₀' : 1 / ξ + log ξ / b₁ - 1 ≤ 0 := by
      rw [hv₀]
      have := mul_nonneg hi1.le (div_nonneg (sub_nonneg.2 hMb₁) h0.le)
      linarith
    have hv : β' / b₁ - 1 ≤ 1 / ξ + log ξ / b₁ - 1 := by
      have h3 := H'.v_eq
      by_contra! h4
      have h5 := mul_lt_mul_of_pos_left h4 (sub_pos.2 hω1)
      nlinarith [mul_nonneg H.ω_nonneg (neg_nonneg.2 hv₀')]
    rw [H'.aux_eq]
    set E := (1 - x) / (ξ - 1) with hE
    have hE0 : 0 ≤ E := div_nonneg (sub_nonneg.2 H.x_le) hξ1.le
    have h3 : (1 - b₁) * (1 + E) * (1 / ξ + log ξ / b₁ - 1) ≤ (1 - b₁) * (1 + E) * (β' / b₁ - 1) :=
      mul_le_mul_of_nonpos_left hv (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have h4 : 0 ≤ (1 - b₁) * (1 / ξ + log ξ / b₁ - 1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) hv₀'
    have h5 : -((1 - x) * (b₁ - 1)) ≤ E * (1 / ξ + log ξ / b₁ - 1) := by
      rw [hv₀, hE]
      have e1 : (1 - x) / (ξ - 1) * -((1 - 1 / ξ) * ((b₁ - M) / b₁)) = -((1 - x) * ((b₁ - M) / (ξ * b₁))) := by
        field_simp
      rw [e1]
      have h6 : (b₁ - M) / (ξ * b₁) ≤ b₁ - 1 := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ ξ * b₁ := by nlinarith [H.ξ_gt]
        nlinarith
      linarith [mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 H.x_le)]
    have h6 : (1 - x) * (b₁ - 1) ≤ (b₁ - 1) * ((1 - x) / x) := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.2 h1).le
      rw [le_div_iff₀ hx]; nlinarith [H.x_le]
    linarith
  · have hb1 : 1 < b := h1.trans_le h2
    have hWle : W ≤ 2 - x := by
      have h3 : (1 - ω) / (ξ - 1) ≤ 1 := by
        rw [div_le_one hξ1]
        have h4 : 1 / ξ ≤ ω := (div_le_div_of_nonneg_right hb1.le hξ.le).trans hω.le
        have h5 : 1 - 1 / ξ ≤ ξ - 1 := H.log_lower.le.trans (log_le_sub_one_of_pos hξ)
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 H.x_le)
      have e1 : W = 1 + (1 - ω) / (ξ - 1) * (1 - x) := by rw [H.W_eq]; ring
      linarith
    have hβ1 : 1 ≤ β := by
      have h3 := one_sub_inv_le_log hb
      have h4 := one_sub_inv_le_log (div_pos hξ hb)
      rw [log_div hξ.ne' hb.ne', one_div_div] at h4
      have h5 : ω * (1 - 1 / b) ≤ 1 - 1 / b :=
        mul_le_of_le_one_left (by rw [sub_nonneg, div_le_one hb]; exact hb1.le) H.ω_le
      have e1 : (β - 1) * (b - ω) = b * (log ξ - ω * (1 - 1 / b) - (1 - b / ξ)) := by
        rw [sub_mul, H.β_eq]; field_simp; ring
      have h6 : 0 ≤ (β - 1) * (b - ω) := by rw [e1]; exact mul_nonneg hb.le (by linarith)
      linarith [nonneg_of_mul_nonneg_left h6 (sub_pos.2 H.ω_lt)]
    refine le_trans ?_ (mono hβ1)
    have hi : 0 ≤ 1 - 1 / b₁ := by rw [sub_nonneg, div_le_one h0]; exact h1.le
    have h3 := mul_le_mul_of_nonneg_right hWle hi
    have h4 : 1 - 1 / b₁ ≤ b₁ - 1 := (one_sub_inv_le_log h0).trans (log_le_sub_one_of_pos h0)
    have h5 : (2 - x) * (b₁ - 1) ≤ (b₁ - 1) / x := by
      rw [le_div_iff₀ hx]; nlinarith [mul_nonneg (sub_pos.2 h1).le (sq_nonneg (1 - x))]
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 - x by linarith [H.x_le])
    have e1 : aux W 1 b₁ x = -(W * (1 - 1 / b₁)) + b₁ / x - 1 + log x := by unfold aux; ring
    have e2 : (b₁ - 1) / x = b₁ / x - 1 / x := by ring
    rw [e1]; linarith

end Aux

end SIRS.PartialProtection
