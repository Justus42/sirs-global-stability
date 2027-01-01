module

public import Mathlib

@[expose] public section

/-!
# The inequality between two points of a curve

Section 2 of `verallgemeinerung/schutzverlauf-zwei-schritte-lean/BEWEIS.md`. `a`, `b`, `w` are the fully susceptible, the partially
protected and the fully protected fraction, each divided by its value at the equilibrium, and `X` is the mean
susceptibility, divided in the same way. `phi` is affine in `β`. `not_both` (Satz A) says: if one of two points of a curve
bounds `β` from below and the other from above, then the two bounds are compatible, and strictly so.
-/

namespace SIRS.PartialProtection

open Real

/-- `w * (1 - β / b) - (b / a) * (1 - β * X / b) - log X` -/
noncomputable def phi (a b w X β : ℝ) : ℝ := w * (1 - β / b) - b / a * (1 - β * X / b) - log X

/-- A state in the scaled variables. `η` is the share of the partially protected in the susceptibility at the equilibrium. -/
structure Pt (η μ e a b w X : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  w_nonneg : 0 ≤ w
  X_eq : X = (1 - η) * a + η * b
  w_eq : w = 1 - μ * ((X - 1) + e * (b - 1))

/-- The assumptions on the three constants. -/
structure Consts (η μ e : ℝ) : Prop where
  η_pos : 0 < η
  η_lt : η < 1
  μ_pos : 0 < μ
  e_pos : 0 < e

theorem one_sub_inv_lt_log {r : ℝ} (hr : 0 < r) (h : r ≠ 1) : 1 - 1 / r < log r := by
  have h1 := log_lt_sub_one_of_pos (inv_pos.2 hr) (by simpa using h)
  rw [log_inv] at h1
  rw [one_div]; linarith

theorem one_sub_inv_le_log {r : ℝ} (hr : 0 < r) : 1 - 1 / r ≤ log r := by
  rw [one_div]; exact one_sub_inv_le_log_of_pos hr

theorem phi_sub {a b w X : ℝ} (β γ : ℝ) :
    phi a b w X β - phi a b w X γ = (b / a * X - w) * ((β - γ) / b) := by
  unfold phi; ring

theorem phi_le_of_upper {a b w X β γ : ℝ} (hb : 0 < b) (h : w ≤ b / a * X) (hβ : γ ≤ β) :
    phi a b w X γ ≤ phi a b w X β := by
  have h1 := phi_sub (a := a) (w := w) (X := X) (b := b) β γ
  have h2 := mul_nonneg (sub_nonneg.2 h) (div_nonneg (sub_nonneg.2 hβ) hb.le)
  linarith

theorem phi_le_of_lower {a b w X β γ : ℝ} (hb : 0 < b) (h : b / a * X ≤ w) (hβ : γ ≤ β) :
    phi a b w X β ≤ phi a b w X γ := by
  have h1 := phi_sub (a := a) (w := w) (X := X) (b := b) β γ
  have h2 := mul_nonneg (sub_nonneg.2 h) (div_nonneg (sub_nonneg.2 hβ) hb.le)
  linarith

/-! ## One point -/

namespace Pt

variable {η μ e a b w X β : ℝ}

theorem X_pos (H : Pt η μ e a b w X) (C : Consts η μ e) : 0 < X := by
  rw [H.X_eq]
  exact add_pos (mul_pos (sub_pos.2 C.η_lt) H.a_pos) (mul_pos C.η_pos H.b_pos)

theorem ratio (H : Pt η μ e a b w X) : b / a * X / b = X / a := by
  have := H.a_pos.ne'; have := H.b_pos.ne'; field_simp

/-- `X = 1` at a point off the curve of the equilibrium or with `b ≠ 1`: then `a ≠ 1`. -/
theorem a_gt (H : Pt η μ e a b w X) (C : Consts η μ e) (hX : 1 ≤ X) (hb : b < 1) : 1 < a := by
  have h1 := H.X_eq
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h (sub_pos.2 C.η_lt).le, mul_lt_mul_of_pos_left hb C.η_pos]

theorem a_lt (H : Pt η μ e a b w X) (C : Consts η μ e) (hX : X ≤ 1) (hb : 1 < b) : a < 1 := by
  have h1 := H.X_eq
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h (sub_pos.2 C.η_lt).le, mul_lt_mul_of_pos_left hb C.η_pos]

theorem X_lt_a (H : Pt η μ e a b w X) (C : Consts η μ e) (h : b < a) : X < a := by
  have h1 := H.X_eq
  nlinarith [mul_lt_mul_of_pos_left h C.η_pos]

theorem a_lt_X (H : Pt η μ e a b w X) (C : Consts η μ e) (h : a < b) : a < X := by
  have h1 := H.X_eq
  nlinarith [mul_lt_mul_of_pos_left h C.η_pos]

theorem X_lt_b (H : Pt η μ e a b w X) (C : Consts η μ e) (h : a < b) : X < b := by
  have h1 := H.X_eq
  nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 C.η_lt)]

/-- (W1) -/
theorem b_lt_one (H : Pt η μ e a b w X) (C : Consts η μ e) (hX : 1 ≤ X) (hw : 1 < w) : b < 1 := by
  have h1 := H.w_eq
  by_contra! h
  have h2 := mul_nonneg C.μ_pos.le (add_nonneg (sub_nonneg.2 hX) (mul_nonneg C.e_pos.le (sub_nonneg.2 h)))
  linarith

/-- (W2) -/
theorem one_lt_b (H : Pt η μ e a b w X) (C : Consts η μ e) (hX : X ≤ 1) (hw : w < 1) : 1 < b := by
  have h1 := H.w_eq
  by_contra! h
  have h2 := mul_nonneg C.μ_pos.le (add_nonneg (sub_nonneg.2 hX) (mul_nonneg C.e_pos.le (sub_nonneg.2 h)))
  linarith

/-- (W3) -/
theorem tX_lt (H : Pt η μ e a b w X) (C : Consts η μ e) (hb : b < 1) (ha : 1 < a) : b / a * X < 1 := by
  have h1 := H.X_lt_a C (hb.trans ha)
  have h2 := H.X_pos C
  rw [div_mul_eq_mul_div, div_lt_one H.a_pos]
  nlinarith [H.b_pos]

theorem lt_tX (H : Pt η μ e a b w X) (C : Consts η μ e) (hb : 1 < b) (ha : a < 1) : 1 < b / a * X := by
  have h1 := H.a_lt_X C (ha.trans hb)
  rw [div_mul_eq_mul_div, one_lt_div H.a_pos]
  nlinarith [H.a_pos]

/-- (V1) -/
theorem phi_one (H : Pt η μ e a b w X) (C : Consts η μ e) (h : (b - 1) * (w - 1) ≤ 0) (hne : ¬(a = 1 ∧ b = 1)) :
    phi a b w X 1 < 0 := by
  have ha := H.a_pos
  have hb := H.b_pos
  have hX := H.X_pos C
  have h1 : w * (1 - 1 / b) ≤ 1 - 1 / b := by
    have e1 : (w - 1) * (1 - 1 / b) = (b - 1) * (w - 1) / b := by field_simp
    have := div_nonpos_of_nonpos_of_nonneg h hb.le
    linarith
  have h2 : log X = log b + log (X / b) := by rw [log_div hX.ne' hb.ne']; ring
  have h3 : (1 - η) * (1 - b / a) ≤ 1 - 1 / (X / b) := by
    have e1 : 1 - 1 / (X / b) - (1 - η) * (1 - b / a) = (1 - η) * η * (a - b) ^ 2 / (a * X) := by
      rw [one_div_div]
      have : X ≠ 0 := hX.ne'
      field_simp
      rw [H.X_eq]; ring
    have h4 : 0 ≤ (1 - η) * η * (a - b) ^ 2 / (a * X) :=
      div_nonneg (mul_nonneg (mul_nonneg (sub_pos.2 C.η_lt).le C.η_pos.le) (sq_nonneg _)) (mul_pos ha hX).le
    linarith
  have h5 : b / a * (1 - 1 * X / b) = b / a - X / a := by field_simp
  have h6 : X / a = (1 - η) + η * (b / a) := by rw [H.X_eq]; field_simp
  unfold phi
  rw [h5, h2, h6]
  by_cases hb1 : b = 1
  · have hab : X / b ≠ 1 := by
      intro h7
      rw [div_eq_one_iff_eq hb.ne'] at h7
      refine hne ⟨?_, hb1⟩
      have h8 := H.X_eq
      have h9 : (1 - η) * (a - b) = 0 := by linarith
      have := (mul_eq_zero.1 h9).resolve_left (sub_pos.2 C.η_lt).ne'
      linarith
    have h7 := one_sub_inv_lt_log (div_pos hX hb) hab
    have h8 := one_sub_inv_le_log hb
    linarith
  · have h7 := one_sub_inv_le_log (div_pos hX hb)
    have h8 := one_sub_inv_lt_log hb hb1
    linarith

/-- (V2) -/
theorem phi_b (H : Pt η μ e a b w X) (C : Consts η μ e)
    (h : (1 < X ∧ b / a * X ≤ 1) ∨ (X < 1 ∧ 1 ≤ b / a * X)) : phi a b w X b < 0 := by
  have hX := H.X_pos C
  have hb := H.b_pos
  have hne : X ≠ 1 := by rcases h with h | h; exacts [h.1.ne', h.1.ne]
  have h1 := one_sub_inv_lt_log hX hne
  have h2 : phi a b w X b = b / a * (X - 1) - log X := by
    unfold phi; field_simp; ring
  have h3 : b / a * (X - 1) ≤ 1 - 1 / X := by
    have e1 : 1 - 1 / X - b / a * (X - 1) = (X - 1) * (1 - b / a * X) / X := by field_simp
    have h4 : 0 ≤ (X - 1) * (1 - b / a * X) := by
      rcases h with h | h
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have := div_nonneg h4 hX.le
    linarith
  linarith

/-- (V3) -/
theorem phi_b_div (H : Pt η μ e a b w X) (C : Consts η μ e) (hne : X ≠ 1) (h : (X - 1) * (w - 1) ≤ 0) :
    phi a b w X (b / X) < 0 := by
  have hX := H.X_pos C
  have hb := H.b_pos
  have h1 := one_sub_inv_lt_log hX hne
  have h2 : phi a b w X (b / X) = w * (1 - 1 / X) - log X := by
    unfold phi; field_simp; ring
  have e1 : (w - 1) * (1 - 1 / X) = (X - 1) * (w - 1) / X := by field_simp
  have := div_nonpos_of_nonpos_of_nonneg h hX.le
  linarith

/-- Lemma 1 (i) -/
theorem of_lower (H : Pt η μ e a b w X) (C : Consts η μ e) (hne : ¬(a = 1 ∧ b = 1)) (hl : b / a * X ≤ w) (hβ : 1 ≤ β)
    (h : 0 ≤ phi a b w X β) : β < b ∧ 1 < w ∧ X < 1 ∧ a < 1 := by
  have h1 := phi_le_of_lower H.b_pos hl hβ
  have h2 : 0 < (b - 1) * (w - 1) := by
    by_contra! h3; linarith [H.phi_one C h3 hne]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hX : X < 1 := by
      by_contra! h5; linarith [H.b_lt_one C h5 (by linarith)]
    have ha := H.a_lt C hX.le (by linarith)
    refine ⟨?_, by linarith, hX, ha⟩
    by_contra! h5
    linarith [phi_le_of_lower H.b_pos hl h5, H.phi_b C (Or.inr ⟨hX, (H.lt_tX C (by linarith) ha).le⟩)]
  · exfalso
    have hX : 1 < X := by
      by_contra! h5; linarith [H.one_lt_b C h5 (by linarith)]
    have ha := H.a_gt C hX.le (by linarith)
    linarith [phi_le_of_lower H.b_pos hl (show b ≤ β by linarith),
      H.phi_b C (Or.inl ⟨hX, (H.tX_lt C (by linarith) ha).le⟩)]

/-- Lemma 1 (ii) -/
theorem of_upper (H : Pt η μ e a b w X) (C : Consts η μ e) (hne : ¬(a = 1 ∧ b = 1)) (hu : w ≤ b / a * X) (hβ : β ≤ 1)
    (h : 0 ≤ phi a b w X β) : b < β ∧ w < 1 ∧ 1 < X ∧ 1 < a := by
  have h1 := phi_le_of_upper H.b_pos hu hβ
  have h2 : 0 < (b - 1) * (w - 1) := by
    by_contra! h3; linarith [H.phi_one C h3 hne]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exfalso
    have hX : X < 1 := by
      by_contra! h5; linarith [H.b_lt_one C h5 (by linarith)]
    have h5 := H.phi_b_div C hX.ne (mul_nonpos_of_nonpos_of_nonneg (by linarith) h4.le)
    have h6 : β ≤ b / X := by
      rw [le_div_iff₀ (H.X_pos C)]; nlinarith [H.X_pos C]
    linarith [phi_le_of_upper H.b_pos hu h6]
  · have hX : 1 < X := by
      by_contra! h5; linarith [H.one_lt_b C h5 (by linarith)]
    have ha := H.a_gt C hX.le (by linarith)
    refine ⟨?_, by linarith, hX, ha⟩
    by_contra! h5
    linarith [phi_le_of_upper H.b_pos hu h5, H.phi_b C (Or.inl ⟨hX, (H.tX_lt C (by linarith) ha).le⟩)]

end Pt

end SIRS.PartialProtection
