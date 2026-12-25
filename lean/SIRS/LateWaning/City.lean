module

public import SIRS.ImmuneStages.OneCity
public import SIRS.Stages.LyapunovV

@[expose] public section

/-!
# Two states of protection: the inequalities for one city

A city with equilibrium `X, Y, Z₁, Z₂`, where `e` is the rate of direct loss, `c` the rate of the
transition and `d` the rate of loss from the second state (`ε`, `δ₁`, `δ₂` in the model).

* `mixedLoss_pos` is for `e < d`: a mixture of the inequality for two stages of immunity
  (`ImmuneStages.city_pos`) and an elementary one for a single stage (`singleLoss_nonneg`).
* `earlyRate_lt` is for `d ≤ e`. There a different function decreases, with
  `P = x + y - Y` and `R = X - (c + d) / c * (z₂ - Z₂)`:
  `earlyV = - X / (x + y) * (Y * log (y / Y) + P * log (x / P)) + G P + e / (c + d) * G R`,
  `G r = r - X - X * log (r / X)`. It is defined for `P > 0` and `R > 0` only.
-/

open Set Filter Topology

namespace SIRS.LateWaning

open ImmuneStages (cityLoss city_pos)
open Stages (goh)

/-! ### `e < d` -/

/-- The loss with a single state of protection; `r` is the protected fraction divided by `1 - X`. -/
noncomputable def singleLoss (N s y r : ℝ) : ℝ :=
  Real.log (1 + (s - 1) * (1 - y / N)) - (1 - 1 / s) * (r / N)

theorem singleLoss_nonneg {X N s y r : ℝ} (X0 : 0 < X) (N0 : 0 < N) (s0 : 0 < s) (y0 : 0 < y)
    (r0 : 0 < r) (hE : X + N = 1) (hS : X * s + y + r = 1)
    (hL : 0 < 1 + (s - 1) * (1 - y / N)) : 0 ≤ singleLoss N s y r := by
  obtain ⟨t, ht⟩ : ∃ t, t = y / N := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = r / N := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ div_pos y0 N0
  have g0 : 0 < g := hg ▸ div_pos r0 N0
  have h1 : N * (1 - t - g) = X * (s - 1) := by
    rw [ht, hg]; field_simp; linarith
  unfold singleLoss
  rw [← ht] at hL ⊢
  rw [← hg]
  have h2 := Real.one_sub_inv_le_log_of_pos hL
  refine sub_nonneg.2 (le_trans ?_ h2)
  have h3 : 1 - (1 + (s - 1) * (1 - t))⁻¹ - (1 - 1 / s) * g
      = (s - 1) * ((1 - t) * s - g * (1 + (s - 1) * (1 - t)))
        / (s * (1 + (s - 1) * (1 - t))) := by
    field_simp
    ring
  have h4 : 0 ≤ (s - 1) * ((1 - t) * s - g * (1 + (s - 1) * (1 - t))) := by
    rcases le_total 1 s with h | h
    · have h5 : 0 ≤ 1 - t - g := by
        have := mul_nonneg X0.le (sub_nonneg.2 h)
        rw [← h1] at this
        exact nonneg_of_mul_nonneg_right this N0
      refine mul_nonneg (sub_nonneg.2 h) ?_
      have h6 := mul_nonneg (mul_nonneg g0.le (sub_nonneg.2 h)) t0.le
      have h7 := mul_nonneg h5 s0.le
      nlinarith
    · have h5 : 1 - t - g ≤ 0 := by
        have := mul_nonneg X0.le (sub_nonneg.2 h)
        by_contra! h6
        have := mul_pos N0 h6
        linarith
      refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
      have h6 := mul_nonneg (mul_nonneg g0.le (sub_nonneg.2 h)) t0.le
      have h7 := mul_nonneg (neg_nonneg.2 h5) s0.le
      nlinarith
  have h5 : 0 ≤ 1 - (1 + (s - 1) * (1 - t))⁻¹ - (1 - 1 / s) * g := by
    rw [h3]; exact div_nonneg h4 (mul_pos s0 hL).le
  linarith

/-- The part of the loss of protection that acts as if all protected people were alike. -/
noncomputable def share (e c d : ℝ) : ℝ := e * (c + d) / (d * (c + e))

theorem share_nonneg {e c d : ℝ} (he : 0 ≤ e) (hc : 0 < c) (hd : 0 < d) : 0 ≤ share e c d := by
  unfold share; positivity

theorem one_sub_share {e c d : ℝ} (he : 0 ≤ e) (hc : 0 < c) (hd : 0 < d) :
    1 - share e c d = c * (d - e) / (d * (c + e)) := by
  have : c + e ≠ 0 := by positivity
  unfold share
  field_simp
  ring

theorem share_lt_one {e c d : ℝ} (he : 0 ≤ e) (hc : 0 < c) (hd : 0 < d) (h : e < d) :
    0 < 1 - share e c d := by
  rw [one_sub_share he hc hd]
  have := sub_pos.2 h
  positivity

/-- The loss for `e < d`. -/
noncomputable def mixedLoss (w Y Z₁ Z₂ s v u₁ u : ℝ) : ℝ :=
  (1 - w) * cityLoss Y Z₁ Z₂ s v u₁ u
    + w * singleLoss (Y + Z₁ + Z₂) s (Y * v) (Z₁ * u₁ + Z₂ * u)

theorem mixedLoss_pos {w X Y Z₁ Z₂ s v u₁ u : ℝ} (w0 : 0 ≤ w) (w1 : 0 < 1 - w)
    (X0 : 0 < X) (Y0 : 0 < Y) (Z₁0 : 0 < Z₁) (Z₂0 : 0 < Z₂)
    (s0 : 0 < s) (v0 : 0 < v) (u₁0 : 0 < u₁) (u0 : 0 < u) (hE : X + Y + Z₁ + Z₂ = 1)
    (hS : X * s + Y * v + Z₁ * u₁ + Z₂ * u = 1) :
    0 < 1 + (s - 1) * (1 - Y * v / (Y + Z₁ + Z₂)) ∧
      (¬(s = 1 ∧ v = 1 ∧ u₁ = 1 ∧ u = 1) → 0 < mixedLoss w Y Z₁ Z₂ s v u₁ u) := by
  obtain ⟨hL, h⟩ := city_pos X0 Y0 Z₁0 Z₂0 s0 v0 u₁0 u0 hE hS
  refine ⟨hL, fun hne => add_pos_of_pos_of_nonneg (mul_pos w1 (h hne)) (mul_nonneg w0 ?_)⟩
  exact singleLoss_nonneg X0 (by positivity) s0 (by positivity) (by positivity) (by linarith)
    (by linarith) hL

/-- The derivative of the function for `e < d`, in units of `γ * Y`; `T` stands for the infections
divided by `γ * Y * s`, and `N = Y + Z₁ + Z₂`. -/
theorem mixed_identity {e c d Y Z₁ Z₂ s v u₁ u T : ℝ} (he : 0 ≤ e) (hc : 0 < c) (hd : 0 < d)
    (Y0 : 0 < Y) (Z₁0 : 0 < Z₁) (Z₂0 : 0 < Z₂) (s0 : 0 < s) (v0 : 0 < v) (u₁0 : 0 < u₁)
    (u0 : 0 < u) (hZ : c * Z₁ = d * Z₂) :
    (Z₁ + Z₂) / (Y + Z₁ + Z₂) * ((1 - 1 / s) * ((e * u₁ + c * u) / (c + e) - s * T))
        + (1 - 1 / v) * (s * T - v)
        + (1 - share e c d) * (Y * Z₁ / (Z₁ + Z₂)) * ((1 - 1 / u₁) * (v - u₁))
        + Z₁ * ((d - e) / d) * ((1 - 1 / u) * (c / (c + e) * (u₁ - u)))
      = T * (1 - (1 + (s - 1) * (1 - Y * v / (Y + Z₁ + Z₂))) / v)
        + (1 - v + Real.log (1 + (s - 1) * (1 - Y * v / (Y + Z₁ + Z₂))))
        - mixedLoss (share e c d) Y Z₁ Z₂ s v u₁ u := by
  have h1 : Z₂ = c * Z₁ / d := by field_simp; linarith
  have h2 : 0 < c + e := by positivity
  unfold mixedLoss cityLoss singleLoss share
  generalize Real.log (1 + (s - 1) * (1 - Y * v / (Y + Z₁ + Z₂))) = L
  subst h1
  have h3 : 0 < d + c := by positivity
  have h4 : 0 < Y + Z₁ + c * Z₁ / d := by positivity
  have h5 : Z₁ + c * Z₁ / d = Z₁ * (d + c) / d := by field_simp
  have h6 : 0 < Y * d + Z₁ * (d + c) := by positivity
  have h7 : Y + Z₁ + c * Z₁ / d = (Y * d + Z₁ * (d + c)) / d := by field_simp; ring
  rw [h7, h5]
  field_simp
  ring

/-! ### `d ≤ e` -/

/-- Two bounds for the logarithm in the derivative of `earlyV`. -/
theorem log_bounds {Y y P x : ℝ} (Y0 : 0 < Y) (y0 : 0 < y) (P0 : 0 < P) (x0 : 0 < x)
    (hN : x + y = P + Y) :
    0 ≤ (y - Y) / ((x + y) * x) - Y / (x + y) ^ 2 * (Real.log (y / Y) - Real.log (x / P)) ∧
    (y - Y) / P - (y - Y) / x
        + y * ((y - Y) / ((x + y) * x)
          - Y / (x + y) ^ 2 * (Real.log (y / Y) - Real.log (x / P))) ≤ 0 ∧
    (y ≠ Y → (y - Y) / P - (y - Y) / x
        + y * ((y - Y) / ((x + y) * x)
          - Y / (x + y) ^ 2 * (Real.log (y / Y) - Real.log (x / P))) < 0) := by
  have h0 : Real.log (y / Y) - Real.log (x / P) = Real.log (y * P / (Y * x)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hr : 0 < y * P / (Y * x) := by positivity
  have hP : P = x + y - Y := by linarith
  rw [h0]
  have k1 : (y - Y) / ((x + y) * x) - Y / (x + y) ^ 2 * Real.log (y * P / (Y * x))
      = Y / (x + y) ^ 2 * (y * P / (Y * x) - 1 - Real.log (y * P / (Y * x))) := by
    have : (y - Y) / ((x + y) * x) = Y / (x + y) ^ 2 * (y * P / (Y * x) - 1) := by
      rw [hP]; field_simp; ring
    rw [this]; ring
  have k2 : (y - Y) / P - (y - Y) / x
        + y * ((y - Y) / ((x + y) * x) - Y / (x + y) ^ 2 * Real.log (y * P / (Y * x)))
      = -(y * Y / (x + y) ^ 2
          * (Real.log (y * P / (Y * x)) - (1 - (y * P / (Y * x))⁻¹))) := by
    have : (y - Y) / P - (y - Y) / x + y * ((y - Y) / ((x + y) * x))
        = y * Y / (x + y) ^ 2 * (1 - (y * P / (Y * x))⁻¹) := by
      have hx : x = P + Y - y := by linarith
      have hN' : x + y = P + Y := hN
      rw [hN']
      have : 0 < P + Y := by positivity
      field_simp
      rw [hx]
      ring
    linear_combination this
  refine ⟨?_, ?_, fun hne => ?_⟩
  · rw [k1]
    have := Real.log_le_sub_one_of_pos hr
    exact mul_nonneg (by positivity) (by linarith)
  · rw [k2]
    have := Real.one_sub_inv_le_log_of_pos hr
    exact neg_nonpos.2 (mul_nonneg (by positivity) (by linarith))
  · rw [k2]
    have h1 : (y * P / (Y * x))⁻¹ ≠ 1 := by
      rw [Ne, inv_eq_one, div_eq_one_iff_eq (by positivity)]
      intro h
      apply hne
      have h3 : (y - Y) * (x + y) = 0 := by rw [hP] at h; linarith
      linarith [(mul_eq_zero.1 h3).resolve_right (by positivity)]
    have h2 := Real.log_lt_sub_one_of_pos (inv_pos.2 hr) h1
    rw [Real.log_inv] at h2
    exact neg_neg_of_pos (mul_pos (by positivity) (by linarith))

/-- The quadratic part: `a` and `b` are `X - P` and `X - R`. -/
theorem early_quad {e c d X a b : ℝ} (hc : 0 < c) (hd : 0 < d) (hde : d ≤ e)
    (hX : 0 < X) (ha : a < X) (hb : b < X) :
    0 ≤ a / (X - a) * (e * a - (e - d) * (c / (c + d)) * b) - e * (b / (X - b)) * (a - b) ∧
    (0 = a / (X - a) * (e * a - (e - d) * (c / (c + d)) * b) - e * (b / (X - b)) * (a - b) →
      a = 0 ∧ b = 0) := by
  have e0 : 0 < e := hd.trans_le hde
  have P0 := sub_pos.2 ha
  have R0 := sub_pos.2 hb
  obtain ⟨g, hg⟩ : ∃ g, g = (e - d) * (c / (c + d)) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := hg ▸ mul_nonneg (sub_nonneg.2 hde) (by positivity)
  have g1 : g < e := by
    have h1 : c / (c + d) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hde)
    linarith
  rw [← hg]
  have key : a / (X - a) * (e * a - g * b) - e * (b / (X - b)) * (a - b)
      = e * (X * (a - b) ^ 2 / ((X - a) * (X - b))) + (e - g) * (a * b / (X - a)) := by
    field_simp
    ring
  have key2 : a / (X - a) * (e * a - g * b) - e * (b / (X - b)) * (a - b)
      = e * (a ^ 2 / (X - a)) + e * (b ^ 2 / (X - b)) + g * (-(a * b) / (X - a))
        + e * (-(a * b) / (X - b)) := by
    field_simp
    ring
  rcases le_total 0 (a * b) with h | h
  · have h1 : 0 ≤ e * (X * (a - b) ^ 2 / ((X - a) * (X - b))) := by positivity
    have h2 : 0 ≤ (e - g) * (a * b / (X - a)) :=
      mul_nonneg (sub_pos.2 g1).le (div_nonneg h P0.le)
    rw [key]
    refine ⟨add_nonneg h1 h2, fun h0 => ?_⟩
    have h3 : e * (X * (a - b) ^ 2 / ((X - a) * (X - b))) = 0 := by linarith
    have h4 : (e - g) * (a * b / (X - a)) = 0 := by linarith
    have h5 : a - b = 0 := by
      have h6 := (mul_eq_zero.1 h3).resolve_left e0.ne'
      have h7 := (div_eq_zero_iff.1 h6).resolve_right (mul_pos P0 R0).ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h7).resolve_left hX.ne')
    have h6 : a * b = 0 :=
      (div_eq_zero_iff.1 ((mul_eq_zero.1 h4).resolve_left (sub_pos.2 g1).ne')).resolve_right P0.ne'
    have h7 : a = b := by linarith
    rw [h7, mul_self_eq_zero] at h6
    exact ⟨h7.trans h6, h6⟩
  · have h1 : 0 ≤ e * (a ^ 2 / (X - a)) := by positivity
    have h2 : 0 ≤ e * (b ^ 2 / (X - b)) := by positivity
    have h3 : 0 ≤ g * (-(a * b) / (X - a)) := mul_nonneg g0 (div_nonneg (by linarith) P0.le)
    have h4 : 0 ≤ e * (-(a * b) / (X - b)) := mul_nonneg e0.le (div_nonneg (by linarith) R0.le)
    rw [key2]
    refine ⟨by positivity, fun h0 => ⟨?_, ?_⟩⟩
    · have h5 : e * (a ^ 2 / (X - a)) = 0 := by linarith
      have h6 := (div_eq_zero_iff.1 ((mul_eq_zero.1 h5).resolve_left e0.ne')).resolve_right P0.ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 h6
    · have h5 : e * (b ^ 2 / (X - b)) = 0 := by linarith
      have h6 := (div_eq_zero_iff.1 ((mul_eq_zero.1 h5).resolve_left e0.ne')).resolve_right R0.ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 h6

/-- The function for `d ≤ e`; `k` stands for `e / (c + d)`. -/
noncomputable def earlyV (k X Y x y R : ℝ) : ℝ :=
  -(X / (x + y) * (Y * Real.log (y / Y) + (x + y - Y) * Real.log (x / (x + y - Y))))
    + goh X (x + y - Y) + k * goh X R

/-- Its derivative, if `x' = a`, `y' = b`, `R' = r`. -/
noncomputable def earlyRate (k X Y x y R a b r : ℝ) : ℝ :=
  X * ((y - Y) / (x * y) * b - ((y - Y) / ((x + y) * x)
      - Y / (x + y) ^ 2 * (Real.log (y / Y) - Real.log (x / (x + y - Y)))) * (a + b))
    + (1 - X / (x + y - Y)) * (a + b) + k * ((1 - X / R) * r)

theorem hasDerivWithinAt_earlyV {k X Y a b r t : ℝ} {x y R : ℝ → ℝ} {S : Set ℝ}
    (hx : HasDerivWithinAt x a S t) (hy : HasDerivWithinAt y b S t) (hR : HasDerivWithinAt R r S t)
    (Y0 : 0 < Y) (x0 : 0 < x t) (y0 : 0 < y t) (P0 : 0 < x t + y t - Y) (R0 : 0 < R t) :
    HasDerivWithinAt (fun τ => earlyV k X Y (x τ) (y τ) (R τ))
      (earlyRate k X Y (x t) (y t) (R t) a b r) S t := by
  have hN := hx.add hy
  have hP := hN.sub_const Y
  have N0 : 0 < x t + y t := by linarith
  have h1 := (hy.div_const Y).log (div_pos y0 Y0).ne'
  have h2 := (hx.div hP P0.ne').log (div_pos x0 P0).ne'
  have h3 := (((hasDerivWithinAt_const t S X).div hN N0.ne').mul
    ((h1.const_mul Y).add (hP.mul h2))).neg
  have h4 := Stages.hasDerivWithinAt_goh (a := X) hP fun _ => P0.ne'
  have h5 := (Stages.hasDerivWithinAt_goh (a := X) hR fun _ => R0.ne').const_mul k
  refine ((h3.add h4).add h5).congr_deriv ?_
  unfold earlyRate
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply]
  congr 2
  generalize Real.log (y t / Y) = l₁
  generalize Real.log (x t / (x t + y t - Y)) = l₂
  field_simp
  ring

theorem mul_log_div_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : a * Real.log (r / a) ≤ r - a := by
  linarith [goh_nonneg ha hr]

theorem earlyV_self {k X Y : ℝ} (X0 : 0 < X) (Y0 : 0 < Y) : earlyV k X Y X Y X = 0 := by
  simp [earlyV, Stages.goh_self, div_self X0.ne', div_self Y0.ne']

/-- `earlyV` is nonnegative, and zero only at the equilibrium. -/
theorem earlyV_pos {k X Y x y R : ℝ} (hk : 0 < k) (X0 : 0 < X) (Y0 : 0 < Y) (x0 : 0 < x)
    (y0 : 0 < y) (P0 : 0 < x + y - Y) (R0 : 0 < R) :
    0 ≤ earlyV k X Y x y R ∧ (earlyV k X Y x y R = 0 → x = X ∧ y = Y ∧ R = X) := by
  have N0 : 0 < x + y := by linarith
  have h1 := goh_nonneg X0 P0
  have h2 := mul_nonneg hk.le (goh_nonneg X0 R0)
  have h3 := goh_nonneg Y0 y0
  have h4 := goh_nonneg P0 x0
  have h5 : 0 ≤ -(X / (x + y) * (Y * Real.log (y / Y)
      + (x + y - Y) * Real.log (x / (x + y - Y)))) := by
    rw [← mul_neg]
    exact mul_nonneg (div_pos X0 N0).le (by linarith)
  unfold earlyV goh
  refine ⟨by linarith, fun h => ?_⟩
  have hR : R = X := by
    by_contra hne
    linarith [mul_pos hk (goh_pos X0 R0 hne)]
  have hP : x + y - Y = X := by
    by_contra hne
    linarith [goh_pos X0 P0 hne]
  have hy : y = Y := by
    by_contra hne
    have h6 := goh_pos Y0 y0 hne
    have h7 : 0 < -(X / (x + y) * (Y * Real.log (y / Y)
        + (x + y - Y) * Real.log (x / (x + y - Y)))) := by
      rw [← mul_neg]
      exact mul_pos (div_pos X0 N0) (by linarith)
    linarith
  exact ⟨by linarith, hy, hR⟩

/-- A bound for `earlyV` keeps `x` and `y` away from zero as long as `x + y - Y ≥ p > 0`. -/
theorem earlyV_lower {k X Y x y R p C : ℝ} (hk : 0 < k) (X0 : 0 < X) (Y0 : 0 < Y) (x0 : 0 < x)
    (y0 : 0 < y) (hN : x + y ≤ 1) (p0 : 0 < p) (hP : p ≤ x + y - Y) (R0 : 0 < R) (C0 : 0 ≤ C)
    (h : earlyV k X Y x y R ≤ C) :
    Y * Real.exp (-((C / X + 1) / Y)) ≤ y ∧ p * Real.exp (-((C / X + 1) / p)) ≤ x := by
  have P0 : 0 < x + y - Y := p0.trans_le hP
  have N0 : 0 < x + y := by linarith
  have h1 := goh_nonneg X0 P0
  have h2 := mul_nonneg hk.le (goh_nonneg X0 R0)
  have h3 := mul_log_div_le Y0 y0
  have h4 := mul_log_div_le P0 x0
  have h5 : -(Y * Real.log (y / Y) + (x + y - Y) * Real.log (x / (x + y - Y))) ≤ C / X := by
    unfold earlyV goh at h
    have h6 : X / (x + y) * -(Y * Real.log (y / Y)
        + (x + y - Y) * Real.log (x / (x + y - Y))) ≤ C := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 N0.le
    have h8 : (x + y) * (X / (x + y) * -(Y * Real.log (y / Y)
        + (x + y - Y) * Real.log (x / (x + y - Y))))
        = X * -(Y * Real.log (y / Y) + (x + y - Y) * Real.log (x / (x + y - Y))) := by
      field_simp
    rw [h8] at h7
    rw [le_div_iff₀' X0]
    exact h7.trans (by nlinarith)
  have hD : 0 ≤ C / X + 1 := by positivity
  constructor
  · have h6 : -((C / X + 1) / Y) ≤ Real.log (y / Y) := by
      rw [← neg_div, div_le_iff₀ Y0]
      linarith
    have h7 := (Real.le_log_iff_exp_le (div_pos y0 Y0)).1 h6
    rw [le_div_iff₀ Y0] at h7
    linarith
  · have h6 : -((C / X + 1) / p) ≤ Real.log (x / (x + y - Y)) := by
      have h8 : -((C / X + 1) / (x + y - Y)) ≤ Real.log (x / (x + y - Y)) := by
        rw [← neg_div, div_le_iff₀ P0]
        linarith
      exact (neg_le_neg (div_le_div_of_nonneg_left hD p0 hP)).trans h8
    have h7 := (Real.le_log_iff_exp_le (div_pos x0 P0)).1 h6
    rw [le_div_iff₀ P0] at h7
    exact (mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le).trans (by linarith)

/-- **The inequality for `d ≤ e`.** The state is `x, y, z₁, z₂`, and `f` is the infection rate per
susceptible person. -/
theorem earlyRate_lt {g e c d X Y Z₁ Z₂ x y z₁ z₂ f : ℝ} (hg : 0 < g) (hc : 0 < c) (hd : 0 < d)
    (hde : d ≤ e) (X0 : 0 < X) (Y0 : 0 < Y) (x0 : 0 < x) (y0 : 0 < y) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (k1 : g * Y = (c + e) * Z₁) (k2 : c * Z₁ = d * Z₂) (hE : X + Y + Z₁ + Z₂ = 1)
    (hS : x + y + z₁ + z₂ = 1) (P0 : 0 < x + y - Y) (R0 : 0 < X - (c + d) / c * (z₂ - Z₂)) :
    earlyRate (e / (c + d)) X Y x y (X - (c + d) / c * (z₂ - Z₂))
        (e * z₁ + d * z₂ - x * f) (x * f - g * y) (-((c + d) / c * (c * z₁ - d * z₂)))
      ≤ X * f * (1 - 1 / (y / Y)) + g * Y * (1 - y / Y + Real.log 1) ∧
    (¬(x = X ∧ y = Y ∧ z₁ = Z₁ ∧ z₂ = Z₂) →
      earlyRate (e / (c + d)) X Y x y (X - (c + d) / c * (z₂ - Z₂))
        (e * z₁ + d * z₂ - x * f) (x * f - g * y) (-((c + d) / c * (c * z₁ - d * z₂)))
      < X * f * (1 - 1 / (y / Y)) + g * Y * (1 - y / Y + Real.log 1)) := by
  obtain ⟨b1, b2, b3⟩ := log_bounds Y0 y0 P0 x0 (by ring)
  obtain ⟨B, hB⟩ : ∃ B, B = (y - Y) / ((x + y) * x)
      - Y / (x + y) ^ 2 * (Real.log (y / Y) - Real.log (x / (x + y - Y))) := ⟨_, rfl⟩
  rw [← hB] at b1 b2 b3
  obtain ⟨a, ha⟩ : ∃ a, a = X - (x + y - Y) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (c + d) / c * (z₂ - Z₂) := ⟨_, rfl⟩
  have e0 : 0 < e := hd.trans_le hde
  have hP : x + y - Y = X - a := by linarith
  have hz2 : z₂ = Z₂ + c / (c + d) * b := by rw [hb]; field_simp; ring
  have hz1 : z₁ = Z₁ + a - c / (c + d) * b := by linarith
  obtain ⟨q1, q2⟩ := early_quad (a := a) (b := b) hc hd hde X0 (by linarith) (by linarith)
  have hρ : 0 ≤ e * z₁ + d * z₂ := by positivity
  have key : earlyRate (e / (c + d)) X Y x y (X - (c + d) / c * (z₂ - Z₂))
        (e * z₁ + d * z₂ - x * f) (x * f - g * y) (-((c + d) / c * (c * z₁ - d * z₂)))
      = X * f * (1 - 1 / (y / Y)) + g * Y * (1 - y / Y + Real.log 1)
        - X * (e * z₁ + d * z₂) * B
        + X * g * ((y - Y) / (x + y - Y) - (y - Y) / x + y * B)
        - (a / (X - a) * (e * a - (e - d) * (c / (c + d)) * b)
            - e * (b / (X - b)) * (a - b)) := by
    unfold earlyRate
    rw [← hB, ← hb, hP, Real.log_one]
    have m1 : (c + d) / c * (c * z₁ - d * z₂) = (c + d) * (a - b) := by
      rw [hz1, hz2]
      field_simp
      linear_combination (c + d) * k2
    have m2 : e * z₁ + d * z₂ = g * Y + (e * a - (e - d) * (c / (c + d)) * b) := by
      rw [hz1, hz2]
      linear_combination -k1 - k2
    have m3 : e * z₁ + d * z₂ - x * f + (x * f - g * y)
        = -(g * (y - Y)) + (e * a - (e - d) * (c / (c + d)) * b) := by linarith
    have Pa : X - a ≠ 0 := by rw [← hP]; exact P0.ne'
    have Rb : X - b ≠ 0 := by rw [hb]; exact R0.ne'
    rw [m1, m3, m2]
    generalize e * a - (e - d) * (c / (c + d)) * b = m
    field_simp
    ring
  have t1 := mul_nonneg (mul_nonneg X0.le hρ) b1
  have hXg := mul_pos X0 hg
  have t2 := mul_nonneg hXg.le (neg_nonneg.2 b2)
  refine ⟨by rw [key]; linarith, fun hne => ?_⟩
  rw [key]
  by_cases hy : y = Y
  · have h3 : ¬(a = 0 ∧ b = 0) := fun h => hne (by
      have h4 : z₂ = Z₂ := by rw [hz2, h.2]; ring
      have h5 : z₁ = Z₁ := by rw [hz1, h.1, h.2]; ring
      exact ⟨by linarith [h.1], hy, h5, h4⟩)
    have := q1.lt_of_ne fun h => h3 (q2 h)
    linarith
  · have := mul_pos hXg (neg_pos.2 (b3 hy))
    linarith

end SIRS.LateWaning
