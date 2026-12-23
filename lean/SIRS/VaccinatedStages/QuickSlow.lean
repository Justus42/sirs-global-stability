module

public import SIRS.VaccinatedStages.Quick
public import SIRS.VaccinatedStages.QuickSlowDisc

@[expose] public section

/-!
# Two infectious stages with vaccination: `κ < 1`, `ν < 1`

`Rates.good_of_quick_slow`: in convenient units `Rates.Good` holds if both direct recovery from the
first stage and vaccination are slower than the average recovery. With `P = R0 - 1` and
`T = (α + κ) (1 + δ) / (ν + δ)` there are these cases.

* `Rates.TiltBound 0`: the supply is a multiple of `D (D - θ)`, and the inequalities in `Quick.lean`
  for `P ≤ 1` and in `Disc.lean` for `1 ≤ P` apply.
* Otherwise, if `Small P T`: there is no function for the susceptible people (`QuickSlowSmall.lean`).
* Otherwise the supply is a multiple of `(D - θ) (D + d θ)` with `d = 7 / 18`, `4 / 9` or `1 / 2`
  (`QuickSlowDisc.lean`).
-/

namespace SIRS.VaccinatedStages.Rates

variable {R : Rates}

/-- `R0 - 1`. -/
noncomputable def excess (R : Rates) : ℝ := R.X₀ / R.X - 1

theorem excess_pos (h : R.Normal) : 0 < R.excess :=
  sub_pos.2 ((one_lt_div h.valid.X_pos).2 h.valid.X_lt)

theorem mul_excess (h : R.Normal) : (R.ν + R.δ) * R.X * R.excess = 1 + R.δ := by
  have hX := h.valid.X_pos
  have h1 : R.X * R.excess = R.X₀ - R.X := by unfold excess; field_simp
  rw [mul_assoc, h1, h.balance]

/-- **`Good` from `storesV_tilt`.** Here `D` and `θ` are written in terms of `s = g ^ 2` and `M`. -/
theorem good_of_tilt (h : R.Normal) (hν : R.ν < 1) {K d : ℝ} (hK : 0 < K) (hd : 0 ≤ d)
    (hb : R.TiltBound d) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψs : ∀ s, 0 ≤ s → 0 ≤ (s - 1) * ψ s)
    (hψ1 : ψ 1 = 0)
    (H : ∀ g e v M D, 0 ≤ g → g ≠ 1 → 0 < e → 0 < v → g ^ 2 ≤ 1 + R.excess →
      M = R.E * e + R.Y * v → D = (1 + R.δ) * (1 / R.excess * (g ^ 2 - 1)) + R.δ * (M - 1) →
      gain₀ (g ^ 2) e (ψ (g ^ 2)) D
          - K * ((D - 1 / R.excess * (g ^ 2 - 1)) * (D - -d / R.excess * (g ^ 2 - 1))) < 0 ∧
        gain₁ (g ^ 2) e v (ψ (g ^ 2)) D
          - K * ((D - 1 / R.excess * (g ^ 2 - 1)) * (D - -d / R.excess * (g ^ 2 - 1))) < 0) :
    R.Good := by
  have hS := storesV_tilt h hν hK hd hb
  have hsmooth : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => R.tiltSupply K d p.1 p.2.1 p.2.2 := by
    unfold tiltSupply inflow; fun_prop
  have hP := excess_pos h
  have hδ := h.δ_pos
  have hX := h.valid.X_pos
  refine good_of_gain h hψ hψs hsmooth hsmooth hS hS fun s e v x M hs he hv h2 hx hM => ?_
  obtain ⟨g, hg, rfl⟩ : ∃ g : ℝ, 0 ≤ g ∧ s = g ^ 2 := ⟨√s, Real.sqrt_nonneg _, (Real.sq_sqrt hs).symm⟩
  have hθ : (R.ν + R.δ) * x / (1 + R.δ) = 1 / R.excess * (g ^ 2 - 1) := by
    rw [hx, ← mul_excess h]; have := h.valid.A_pos; field_simp
  have hAx : (R.ν + R.δ) * x = (1 + R.δ) * (1 / R.excess * (g ^ 2 - 1)) := by
    rw [← hθ]; field_simp
  have hF : R.tiltSupply K d x (1 - M - x) (v - 1)
      = K * (((1 + R.δ) * (1 / R.excess * (g ^ 2 - 1)) + R.δ * (M - 1) - 1 / R.excess * (g ^ 2 - 1))
        * ((1 + R.δ) * (1 / R.excess * (g ^ 2 - 1)) + R.δ * (M - 1)
          - -d / R.excess * (g ^ 2 - 1))) := by
    unfold tiltSupply inflow
    rw [hθ, hAx]; ring
  rw [hF, hAx]
  rcases eq_or_ne g 1 with rfl | hg1
  · have h3 := second_le (g := 1) he hv
    have h4 : 0 ≤ K * (R.δ * (M - 1)) ^ 2 := by positivity
    unfold gain₀ gain₁
    norm_num [hψ1] at h3 ⊢
    constructor <;> linarith
  · have h3 : g ^ 2 ≤ 1 + R.excess := by
      have := (le_div_iff₀' hX).2 h2
      unfold excess; linarith
    obtain ⟨t0, t1⟩ := H g e v M _ hg hg1 he hv h3 hM rfl
    exact ⟨⟨t0.le, fun _ => t0⟩, t1.le, fun _ => t1⟩

theorem cap_one {Λ c : ℝ} (hΛ : 0 < Λ) : cap Λ c 1 = 0 := by
  unfold cap
  rw [sub_self, zero_div, mul_zero, zero_sub]
  exact max_eq_left (by linarith)

/-- `TiltBound 0` and `R0 ≤ 2`. -/
theorem good_of_tilt_low (h : R.Normal) (hν : R.ν < 1) (hb : R.TiltBound 0) (hP1 : R.excess ≤ 1) :
    R.Good := by
  have hP := excess_pos h
  have hδ := h.δ_pos
  have hE := h.valid.E_pos
  have hY := h.valid.Y_pos
  refine good_of_tilt h hν hP le_rfl hb (ψ := fun s => (s - 1) / max s 1) ?_ (fun s hs => ?_)
    (by norm_num) fun g e v M D hg hg1 he hv hgP hM hD => ?_
  · have : ∀ s : ℝ, max s 1 ≠ 0 := fun s => (lt_max_of_lt_right one_pos).ne'
    fun_prop (disch := assumption)
  · rw [mul_div_assoc']
    exact div_nonneg (mul_self_nonneg _) (hs.trans (le_max_left _ _))
  · obtain ⟨P, hPe⟩ : ∃ P, P = R.excess := ⟨_, rfl⟩
    rw [← hPe] at hP hP1 hgP hD ⊢
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / P * (g ^ 2 - 1) := ⟨_, rfl⟩
    have hθu : g ^ 2 - 1 = P * θ := by rw [hθ]; field_simp
    have hc1 : 1 ≤ 1 / P := (one_le_div hP).2 hP1
    rw [← hθ] at hD ⊢
    have hz : -0 / P * (g ^ 2 - 1) = 0 := by ring
    have hs : θ ≠ 0 → ∀ y : ℝ, (g ^ 2 - 1) * supply R.δ 0 1 θ (M - 1) y / ((1 + 0) * θ) = P * D ^ 2 :=
      fun h1 y => by
        unfold supply
        rw [← hD, hθu]; field_simp; ring
    have hF : P * ((D - θ) * (D - -0 / P * (g ^ 2 - 1))) = P * D ^ 2 - (g ^ 2 - 1) * D := by
      rw [hz, hθu]; ring
    rw [hF]
    rcases lt_or_gt_of_ne hg1 with h7 | h7
    · have h8 : g ^ 2 - 1 < 0 := by
        have := mul_pos (sub_pos.2 h7) (by linarith : 0 < 1 + g)
        linarith
      have hθ0 : θ < 0 := by rw [hθ]; exact mul_neg_of_pos_of_neg (by positivity) h8
      have l1 := quick_neg (a := 0) (w := 1) hδ le_rfl hδ.le zero_le_one le_rfl hE hY h.sum hg h7 he hv
        hθ0 (Or.inr (by
          have := mul_nonneg (sub_nonneg.2 hc1) (neg_nonneg.2 h8.le)
          rw [hθ]; linarith))
      rw [← hM, hs hθ0.ne] at l1
      simp only [max_eq_right (by linarith : g ^ 2 ≤ 1), div_one]
      have h9 : 0 < e * (g ^ 2 - 1) ^ 2 := by have := h8.ne; positivity
      have h10 : 0 ≤ P * D ^ 2 := by positivity
      unfold gain₀ gain₁
      constructor <;> linarith
    · have h8 : 0 < g ^ 2 - 1 := by
        have := mul_pos (sub_pos.2 h7) (by linarith : 0 < 1 + g)
        linarith
      have hg0 : 0 < g := by linarith
      have hθ0 : 0 < θ := by rw [hθ]; positivity
      have hθ1 : θ ≤ 1 := by
        rw [hθ, div_mul_eq_mul_div, one_mul, div_le_one hP]; linarith
      have l1 := quick_low (a := 0) (w := 1) (n := M - 1) (y := v - 1) hδ le_rfl hδ.le zero_le_one
        zero_le_one le_rfl h7 (by linarith) hθ0 hθ1 (by
          rw [hθ]; exact le_mul_of_one_le_left h8.le hc1)
      rw [hs hθ0.ne', ← hD] at l1
      simp only [max_eq_left (by linarith : 1 ≤ g ^ 2)]
      exact gain_arc he hv (by field_simp) l1

/-- `TiltBound 0` and `2 ≤ R0`. -/
theorem good_of_tilt_high (h : R.Normal) (hν : R.ν < 1) (hb : R.TiltBound 0) (hP1 : 1 ≤ R.excess) :
    R.Good := by
  have hP := excess_pos h
  have ha0 : 0 < 1 / R.excess := by positivity
  have ha1 : 1 / R.excess ≤ 1 := (div_le_one hP).2 hP1
  have hΛ : 0 < 2 / (1 + 1 / R.excess) := by positivity
  refine good_of_tilt h hν hΛ le_rfl hb (continuous_cap hΛ (1 / R.excess + 0))
    (fun s hs => cap_sign hΛ (by linarith) hs) (cap_one hΛ) fun g e v M D hg hg1 he hv hgP _ _ => ?_
  have h1 : 1 / R.excess * (g ^ 2 - 1) ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hP]; linarith
  have h2 : 1 / R.excess * (g - 1) ≤ 1 := by
    rcases le_total g 1 with h3 | h3
    · have := mul_nonneg ha0.le (sub_nonneg.2 h3)
      linarith
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ ha0.le) h1
      have := mul_nonneg hg (sub_nonneg.2 h3)
      linarith
  have h3 : 1 / R.excess * (g ^ 2 - 1) ≤ g + 1 / 2 := by
    rcases le_total g 1 with h4 | h4
    · have := mul_nonneg ha0.le (sub_nonneg.2 (pow_le_one₀ (n := 2) hg h4))
      linarith
    · linarith
  have := gain_disc ha0 (by linarith) le_rfl ha0.le hg hg1 he hv h2 (Or.inl h3) D
  rw [show -0 / R.excess = 0 by ring]
  exact this

/-- `7 / 18 ≤ d ≤ 1 / 2`. -/
theorem good_of_tilt_far (h : R.Normal) (hν : R.ν < 1) {d : ℝ} (hd : 7 / 18 ≤ d) (hd1 : d ≤ 1 / 2)
    (hP1 : 3 * d ≤ R.excess + 1 / 6) (hb : R.TiltBound d) : R.Good := by
  have hP := excess_pos h
  have hδ := h.δ_pos
  have hE := h.valid.E_pos
  have hY := h.valid.Y_pos
  have hPd : 0 < R.excess - d := by linarith
  have hΛ : 0 < R.excess ^ 2 / ((1 + R.excess) * (R.excess - d)) := by positivity
  have hc : 0 ≤ 1 / R.excess + -d / R.excess := by
    have h1 : 1 / R.excess + -d / R.excess = (1 - d) / R.excess := by ring
    have h2 : 0 ≤ 1 - d := by linarith
    rw [h1]; positivity
  refine good_of_tilt h hν hΛ (by linarith) hb (continuous_cap hΛ (1 / R.excess + -d / R.excess))
    (fun s hs => cap_sign hΛ hc hs) (cap_one hΛ) fun g e v M D hg hg1 he hv hgP hM hD => ?_
  refine gain_tilt (M := M) hd hd1 hP1 hg hg1 hgP he hv (by rw [hM]; positivity) ?_ fun h1 => ?_
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left e v) hE.le
    have h2 := mul_le_mul_of_nonneg_left (le_max_right e v) hY.le
    have h3 : R.E * max e v + R.Y * max e v = max e v := by rw [← add_mul, h.sum, one_mul]
    linarith
  · have h2 : 0 < R.δ * (1 / R.excess * (g ^ 2 - 1) + (M - 1)) := by
      rw [hD] at h1; linarith
    have := pos_of_mul_pos_right h2 hδ.le
    linarith

/-- No function for the susceptible people. -/
theorem good_of_small (h : R.Normal) (hν : R.ν < 1) (hb : ¬R.TiltBound 0)
    (hs : Small R.excess ((R.α + R.κ) * (1 + R.δ) / (R.ν + R.δ))) : R.Good := by
  have hP := excess_pos h
  have hX := h.valid.X_pos
  have hA := h.valid.A_pos
  have hγ := h.valid.γ_pos
  obtain ⟨T, hT⟩ : ∃ T, T = (R.α + R.κ) * (1 + R.δ) / (R.ν + R.δ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (R.α + R.κ - R.ν) / R.γ := ⟨_, rfl⟩
  have hyT := le_of_not_tiltBound h hν hb
  rw [← hT, ← hy] at hyT
  rw [← hT] at hs
  have hr := h.one_lt.1
  have hr0 : 0 < R.α + R.κ := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith) hγ.le
  obtain ⟨ε, hε, hS₀⟩ := exists_storesV_first h
  have hS₁ := storesV_second h hT hy (by linarith)
  have hrX : (R.α + R.κ) * R.X * R.excess = T - y + y := by
    rw [hT, sub_add_cancel, ← mul_excess h]; field_simp
  refine good_of_gain h (ψ := fun _ => 0) continuous_const (fun s _ => by simp) ?_ ?_ hS₀ hS₁
    fun s e v x M hs0 he hv h2 hx hM => ?_
  · unfold firstSupply; fun_prop
  · unfold secondSupply; fun_prop
  · have hu : x / R.X = s - 1 := by rw [hx]; field_simp
    have hrM : (R.α + R.κ) * M = e + (R.α + R.κ - 1) * v := by
      rw [hM]; linear_combination (e - v) * h.one + (R.α + R.κ) * v * h.sum
    constructor
    · have h1 : gain₀ s e 0 ((R.ν + R.δ) * x + R.δ * (M - 1)) - R.firstSupply ε x (1 - M - x) (v - 1)
          = -(ε * x ^ 2) := by
        unfold gain₀ firstSupply
        rw [hu]; linear_combination -(s - 1) * hrM
      rw [h1]
      refine ⟨neg_nonpos.2 (by positivity), fun hs1 => neg_neg_of_pos ?_⟩
      have : x ≠ 0 := by rw [hx]; exact mul_ne_zero hX.ne' (sub_ne_zero.2 hs1)
      positivity
    · have hU : v - 1 - (R.α + R.κ) * (1 - M - x + (v - 1))
          = (R.α + R.κ) * R.X * (s - 1) + (e - 1) := by
        linear_combination hrM + (R.α + R.κ) * hx
      have h1 := small_second (X := T - y) (by linarith) hy0 hP (by rwa [sub_add_cancel]) hrX hs0
        (by have := (le_div_iff₀' hX).2 h2; unfold excess; linarith) he hv
      have h3 : gain₁ s e v 0 ((R.ν + R.δ) * x + R.δ * (M - 1))
            - R.secondSupply T y x (1 - M - x) (v - 1)
          = (s - 1) + (2 - s * v / e - e / v) - (((R.α + R.κ) * R.X * (s - 1) + (e - 1)) ^ 2
              + (2 * y - 1) * (((R.α + R.κ) * R.X * (s - 1) + (e - 1)) * (v - 1))
              + (T - y + y + (T - y + y - 2) * y) * (v - 1) ^ 2)
                / ((R.α + R.κ) * R.X * (T - y)) := by
        unfold gain₁ secondSupply
        rw [hu, hU, sub_add_cancel]; ring
      rw [h3]
      exact h1

/-- **The case `κ < 1`, `ν < 1`.** -/
theorem good_of_quick_slow (h : R.Normal) (hν : R.ν < 1) : R.Good := by
  by_cases hb : R.TiltBound 0
  · rcases le_total R.excess 1 with h1 | h1
    · exact good_of_tilt_low h hν hb h1
    · exact good_of_tilt_high h hν hb h1
  by_cases hs : Small R.excess ((R.α + R.κ) * (1 + R.δ) / (R.ν + R.δ))
  · exact good_of_small h hν hb hs
  have hA := h.valid.A_pos
  unfold Small at hs
  push Not at hs
  obtain ⟨h1, h2, h3⟩ := hs
  rcases le_or_gt R.excess (4 / 3) with h4 | h4
  · have h5 := h3 h4
    rw [lt_div_iff₀ hA] at h5
    rcases le_or_gt R.excess (7 / 6) with h6 | h6
    · have h7 := h2 h6
      rw [lt_div_iff₀ hA] at h7
      exact good_of_tilt_far h hν (d := 7 / 18) le_rfl (by norm_num) (by linarith)
        (tiltBound_of_le h hν (T₀ := 12) (by norm_num) h7.le (by norm_num))
    · exact good_of_tilt_far h hν (d := 4 / 9) (by norm_num) (by norm_num) (by linarith)
        (tiltBound_of_le h hν (T₀ := 6) (by norm_num) h5.le (by norm_num))
  · exact good_of_tilt_far h hν (d := 1 / 2) (by norm_num) le_rfl (by linarith) (tiltBound_half h hν)

end SIRS.VaccinatedStages.Rates
