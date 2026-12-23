module

public import SIRS.Unordered.DoubleLoss

@[expose] public section

/-!
# The reduced inequality at two values of the parameters

`caseA`, `caseB`: the loss is nonnegative for `(ε, θ) = (1 / 4, 1)` and for `(ε, θ) = (1, 10)`, where
`ε = q₁ / q₂` and `θ = q₁ q₂ / (γ δ)`. The proof splits according to the signs of `q - 1`, `ω` and `Q`.
-/

open Set

namespace SIRS.Unified.Unordered.Double

variable {k g gx y κ ω M N Y α c ξ K q v t m Q : ℝ}

namespace Cell

variable (C : Cell k g gx y κ ω M N Y α c ξ K q v t m Q)
include C

theorem κH_nonneg : 0 ≤ κ * (v ^ 2 - 1 + 2 * t) := mul_nonneg C.κ_pos.le C.H_nonneg
theorem YH_nonneg : 0 ≤ Y * (v ^ 2 - 1 + 2 * t) :=
  mul_nonneg (by linarith [C.one_le_Y]) C.H_nonneg
theorem κH'_nonneg : 0 ≤ κ * (q ^ 2 - 1 - 2 * t) := mul_nonneg C.κ_pos.le C.H'_nonneg
theorem gxH'_ge : κ * (q ^ 2 - 1 - 2 * t) ≤ gx * (q ^ 2 - 1 - 2 * t) :=
  mul_le_mul_of_nonneg_right C.κ_le C.H'_nonneg

/-- The gain, written with `κ` and `gx` separately. -/
theorem gain_eq : gain k gx κ Y q v t = Y * (v ^ 2 - 1 + 2 * t) + κ * (v ^ 2 - 1 + 2 * t)
    + κ * (q ^ 2 - 1 - 2 * t) + gx * (q ^ 2 - 1 - 2 * t) := by
  unfold gain; rw [C.kgx]; ring

/-- `ω = s Y`, and `c ω ^ 2 ≥ Y s ^ 2`. -/
theorem exists_s : ∃ s, ω = s * Y ∧ Y * s ^ 2 ≤ c * ω ^ 2 := by
  have hY : 0 < Y := by linarith [C.one_le_Y]
  refine ⟨ω / Y, by field_simp, ?_⟩
  have h : c * ω ^ 2 = c * Y * (Y * (ω / Y) ^ 2) := by field_simp
  rw [h]
  exact le_mul_of_one_le_left (by positivity) C.one_le_cY

theorem ω2_le : ω ^ 2 * N⁻¹ ≤ c * ω ^ 2 := by
  rw [mul_comm c]; exact mul_le_mul_of_nonneg_left C.i_le (sq_nonneg ω)

theorem κi_le : κ * N⁻¹ ≤ 1 := by
  rw [← C.N_i]; exact mul_le_mul_of_nonneg_right C.κ_le_N C.i_pos.le

/-! ### `q ≤ 1` -/

theorem one_sub_sq_le (hq : q ≤ 1) : (1 - q ^ 2) ^ 2 ≤ 2 * (v ^ 2 - 1 + 2 * t) := by
  have f1 := H_ge_of_le C.q_pos hq C.eq_v C.eq_t
  have f2 : (1 - q ^ 2) ^ 2 = (v - 1) ^ 2 * (1 + q) * (q ^ 2 * (1 + q)) := by
    have : (1 - q) = (v - 1) * q := by linear_combination -C.eq_v
    calc (1 - q ^ 2) ^ 2 = (1 - q) ^ 2 * (1 + q) ^ 2 := by ring
      _ = _ := by rw [this]; ring
  have f3 : q ^ 2 * (1 + q) ≤ 2 := by nlinarith [C.q_pos, sq_nonneg q]
  rw [f2]
  have := mul_le_mul_of_nonneg_left f3
    (mul_nonneg (sq_nonneg (v - 1)) (by linarith [C.q_pos] : 0 ≤ 1 + q))
  linarith

theorem case1_pos {ε θ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ : ε + 32 / 27 * ε ^ 2 ≤ θ) (hq : q ≤ 1)
    (hω : 0 ≤ ω) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + θ * gain k gx κ Y q v t + lossL ξ K m Q ε q v t l := by
  have hF := C.F_of_nonneg_le hω hq
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ
  rcases le_total 0 Q with hQ | hQ
  · linarith [C.L_1a hε0 hε1 hq hQ l, mul_nonneg hθ0 C.gain_nonneg]
  · have hL := C.L_1b hε0 hε1 hq hQ l
    have ht : 0 ≤ -t := by rw [C.eq_t]; linarith [Real.log_nonpos C.q_pos.le hq]
    have hp : 0 ≤ 1 - q ^ 2 := by nlinarith [C.q_pos]
    have h1 : -Q ≤ κ * (1 - q ^ 2) := by linarith [C.eq_Q]
    have h2 : -Q * -t ≤ κ * (v ^ 2 - 1 + 2 * t) := by
      have e1 := mul_le_mul_of_nonneg_right h1 ht
      have e2 := mul_le_mul_of_nonneg_left (mul_log_le_H_of_le C.q_pos hq C.eq_v C.eq_t) C.κ_pos.le
      linarith
    have h3 : Q ^ 2 * N⁻¹ ≤ 2 * (κ * (v ^ 2 - 1 + 2 * t)) := by
      have e1 : Q ^ 2 ≤ (κ * (1 - q ^ 2)) ^ 2 := by
        rw [← neg_sq Q]; exact pow_le_pow_left₀ (by linarith) h1 2
      have e2 := mul_le_mul_of_nonneg_right e1 C.i_pos.le
      have e4 := mul_le_mul_of_nonneg_right C.κi_le (mul_nonneg C.κ_pos.le (sq_nonneg (1 - q ^ 2)))
      have e5 := C.one_sub_sq_le hq
      have e6 := mul_le_mul_of_nonneg_left e5 C.κ_pos.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 hε0
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 / 27 * ε ^ 2)
    have h6 := mul_le_mul_of_nonneg_right hθ C.κH_nonneg
    have h7 : κ * (v ^ 2 - 1 + 2 * t) ≤ gain k gx κ Y q v t := by
      rw [C.gain_eq]; linarith [C.YH_nonneg, C.κH'_nonneg, C.gxH'_ge]
    have h8 := mul_le_mul_of_nonneg_left h7 hθ0
    linarith [mul_nonneg C.c_pos.le (sq_nonneg ω)]

/-- Preparation for `q ≤ 1`, `ω = -ψ < 0`; `r` is a free weight. -/
theorem case1_neg {ε a b : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : q ≤ 1) (hω : ω ≤ 0)
    (ha : 1 < a) (hab : (a - 1) * (b - 1) = 1) (l : ℝ) :
    c * ω ^ 2 * (1 - 16 / 27 * ε ^ 2 * a) + (2 + ε) * (ω * (v - 1))
      - (ε + 32 / 27 * ε ^ 2 * b) * (κ * (v ^ 2 - 1 + 2 * t))
      ≤ lossF g gx ω α c K q v t + lossL ξ K m Q ε q v t l := by
  have hp : 0 ≤ 1 - q ^ 2 := by nlinarith [C.q_pos]
  have hz : 0 ≤ κ * (1 - q ^ 2) := mul_nonneg C.κ_pos.le hp
  have hQe : -Q = -ω + κ * (1 - q ^ 2) := by linarith [C.eq_Q]
  have hL := C.L_1b hε0 hε1 hq (by linarith) l
  have ht : 0 ≤ -t := by rw [C.eq_t]; linarith [Real.log_nonpos C.q_pos.le hq]
  have hF : 2 * ω * (v - 1) + c * ω ^ 2 ≤ lossF g gx ω α c K q v t := by
    have := C.F_ge
    have := mul_nonneg (mul_nonneg C.α_pos.le (neg_nonneg.2 hω)) hp
    linarith [C.h_nonneg]
  have h2 : -Q * -t ≤ κ * (v ^ 2 - 1 + 2 * t) + -ω * (v - 1) := by
    have e2 := mul_le_mul_of_nonneg_left (mul_log_le_H_of_le C.q_pos hq C.eq_v C.eq_t) C.κ_pos.le
    have e3 := mul_le_mul_of_nonneg_left
      (by linarith [one_sub_le_log C.q_pos C.eq_v C.eq_t] : -t ≤ v - 1) (neg_nonneg.2 hω)
    rw [hQe]; linarith
  have h3 : Q ^ 2 * N⁻¹ ≤ a * (c * ω ^ 2) + 2 * b * (κ * (v ^ 2 - 1 + 2 * t)) := by
    have hb : 0 < b - 1 := pos_of_mul_pos_right (by rw [hab]; exact one_pos) (by linarith)
    have e1 : Q ^ 2 ≤ a * ω ^ 2 + b * (κ * (1 - q ^ 2)) ^ 2 := by
      rw [← neg_sq Q, hQe]
      have : 0 ≤ (a - 1) * (-ω - (b - 1) * (κ * (1 - q ^ 2))) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have e : (a - 1) * (-ω - (b - 1) * (κ * (1 - q ^ 2))) ^ 2
          = (a - 1) * ω ^ 2 + 2 * ω * (κ * (1 - q ^ 2)) + (b - 1) * (κ * (1 - q ^ 2)) ^ 2 := by
        linear_combination (2 * ω * (κ * (1 - q ^ 2)) + (b - 1) * (κ * (1 - q ^ 2)) ^ 2) * hab
      linarith
    have e2 := mul_le_mul_of_nonneg_right e1 C.i_pos.le
    have e4 := mul_le_mul_of_nonneg_right C.κi_le (mul_nonneg C.κ_pos.le (sq_nonneg (1 - q ^ 2)))
    have e5 := C.one_sub_sq_le hq
    have e6 := mul_le_mul_of_nonneg_left e5 C.κ_pos.le
    have e7 := mul_le_mul_of_nonneg_left (show κ * N⁻¹ * (κ * (1 - q ^ 2) ^ 2)
      ≤ 2 * (κ * (v ^ 2 - 1 + 2 * t)) by linarith) (by linarith : 0 ≤ b)
    have e8 := mul_le_mul_of_nonneg_left C.ω2_le (by linarith : 0 ≤ a)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2 hε0
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 / 27 * ε ^ 2)
  linarith

theorem case1A (hq : q ≤ 1) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + 1 * gain k gx κ Y q v t + lossL ξ K m Q (1 / 4) q v t l := by
  rcases le_total 0 ω with hω | hω
  · exact C.case1_pos (by norm_num) (by norm_num) (by norm_num) hq hω l
  have h1 := C.case1_neg (ε := 1 / 4) (a := 2) (b := 2) (by norm_num) (by norm_num) hq hω
    (by norm_num) (by norm_num) l
  obtain ⟨s, hs, hs2⟩ := C.exists_s
  have hY : 0 < Y := by linarith [C.one_le_Y]
  have hv := one_le_v C.q_pos hq C.eq_v
  have hs0 : s ≤ 0 := by
    by_contra h
    linarith [mul_pos (not_le.1 h) hY]
  have hs1 : -(1 / 2) ≤ s := by
    have : -(1 / 2) * Y ≤ s * Y := by linarith [C.two_ω, C.y_le, C.one_le_Y]
    exact le_of_mul_le_mul_right this hY
  have key : 0 ≤ (v ^ 2 - 1 + 2 * t) + 9 / 10 * s ^ 2 + 9 / 4 * (s * (v - 1)) := by
    have hH := H_ge_of_le C.q_pos hq C.eq_v C.eq_t
    rcases le_total (1 / 2) q with h | h
    · have := mul_le_mul_of_nonneg_left h (sq_nonneg (v - 1))
      nlinarith [sq_nonneg (s + 5 / 4 * (v - 1))]
    · have h2 : 2 ≤ v := by nlinarith [C.eq_v]
      have h3 := mul_nonneg C.q_pos.le (sq_nonneg (v - 1))
      have h4 := mul_nonneg (by linarith : 0 ≤ s + 1 / 2) (by linarith : 0 ≤ v - 1)
      nlinarith [sq_nonneg s]
  have h2 := mul_nonneg hY.le key
  have h3 : ω * (v - 1) = Y * (s * (v - 1)) := by rw [hs]; ring
  rw [C.gain_eq]
  linarith [C.κH_nonneg, C.κH'_nonneg, C.gxH'_ge, mul_nonneg C.c_pos.le (sq_nonneg ω)]

theorem case1B (hq : q ≤ 1) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + 10 * gain k gx κ Y q v t + lossL ξ K m Q 1 q v t l := by
  rcases le_total 0 ω with hω | hω
  · exact C.case1_pos (by norm_num) (by norm_num) (by norm_num) hq hω l
  have h1 := C.case1_neg (ε := 1) (a := 7 / 5) (b := 7 / 2) (by norm_num) (by norm_num) hq hω
    (by norm_num) (by norm_num) l
  obtain ⟨s, hs, hs2⟩ := C.exists_s
  have hY : 0 < Y := by linarith [C.one_le_Y]
  have hv := one_le_v C.q_pos hq C.eq_v
  have hs0 : s ≤ 0 := by
    by_contra h
    linarith [mul_pos (not_le.1 h) hY]
  have hs1 : -(1 / 2) ≤ s := by
    have : -(1 / 2) * Y ≤ s * Y := by linarith [C.two_ω, C.y_le, C.one_le_Y]
    exact le_of_mul_le_mul_right this hY
  have key : 0 ≤ 10 * (v ^ 2 - 1 + 2 * t) + 4 / 25 * s ^ 2 + 3 * (s * (v - 1)) := by
    have hH := H_ge_of_le C.q_pos hq C.eq_v C.eq_t
    rcases le_total (1 / 2) q with h | h
    · have := mul_le_mul_of_nonneg_left h (sq_nonneg (v - 1))
      nlinarith [sq_nonneg (2 / 5 * s + 15 / 4 * (v - 1))]
    · have h2 : 2 ≤ v := by nlinarith [C.eq_v]
      have h3 := mul_nonneg C.q_pos.le (sq_nonneg (v - 1))
      have h4 := mul_nonneg (by linarith : 0 ≤ s + 1 / 2) (by linarith : 0 ≤ v - 1)
      nlinarith [sq_nonneg s]
  have h2 := mul_nonneg hY.le key
  have h3 : ω * (v - 1) = Y * (s * (v - 1)) := by rw [hs]; ring
  rw [C.gain_eq]
  linarith [C.κH_nonneg, C.κH'_nonneg, C.gxH'_ge, mul_nonneg C.c_pos.le (sq_nonneg ω)]

/-! ### `q ≥ 1` -/

theorem t_nonneg (hq : 1 ≤ q) : 0 ≤ t := by rw [C.eq_t]; exact Real.log_nonneg hq
omit C in
theorem z_nonneg (hq : 1 ≤ q) : 0 ≤ q ^ 2 - 1 := by nlinarith
theorem W_nonneg (hq : 1 ≤ q) : 0 ≤ 1 - v ^ 2 := by nlinarith [v_le_one hq C.eq_v, C.v_pos]

/-- `a ^ 2 (p - 1) ^ 2 / N ≤ 2 a h p`. -/
theorem sq_i_le (hq : 1 ≤ q) {a : ℝ} (ha : 0 ≤ a) (h : a * q ^ 2 ≤ N) :
    (a * (q ^ 2 - 1)) ^ 2 * N⁻¹ ≤ 2 * (a * (q ^ 2 - 1 - 2 * t)) := by
  have h1 := mul_le_mul_of_nonneg_right (C.sq_le_NH hq ha h) (mul_nonneg ha C.i_pos.le)
  have h2 : 2 * N * (q ^ 2 - 1 - 2 * t) * (a * N⁻¹) = 2 * (a * (q ^ 2 - 1 - 2 * t)) := by
    linear_combination 2 * a * (q ^ 2 - 1 - 2 * t) * C.N_i
  linarith

/-- If `m` is small then `K (p - 1)` is bounded by `h p`. -/
theorem Kz_le (hq : 1 ≤ q) {β : ℝ} (h : m ≤ β * M) :
    (1 - β) * (K * (q ^ 2 - 1)) ≤ 2 * (q ^ 2 - 1 - 2 * t) := by
  have h1 := mul_le_mul_of_nonneg_right (C.g_ge h) (mul_nonneg C.i_pos.le (z_nonneg hq))
  have h2 := mul_le_mul_of_nonneg_right (C.sq_le_NH hq C.g_nonneg C.g_mul_le) C.i_pos.le
  have h3 : 2 * N * (q ^ 2 - 1 - 2 * t) * N⁻¹ = 2 * (q ^ 2 - 1 - 2 * t) := by
    linear_combination 2 * (q ^ 2 - 1 - 2 * t) * C.N_i
  rw [C.K_i]
  linarith

/-- If `m` is small then `M ^ 2 / N` is bounded by `h p`. -/
theorem M2_le (hq : 1 ≤ q) {β : ℝ} (hβ : β ≤ 1) (h : m ≤ β * M) :
    (1 - β) ^ 2 * (M ^ 2 * N⁻¹) ≤ 2 * (g * (q ^ 2 - 1 - 2 * t)) := by
  have h1 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hβ) C.M_pos.le) (C.g_ge h) 2
  have h2 := mul_le_mul_of_nonneg_right h1 C.i_pos.le
  linarith [C.sq_i_le hq C.g_nonneg C.g_mul_le]

theorem K_le_gx (hq : 1 ≤ q) {β : ℝ} (h : m ≤ β * M) :
    (1 - β) * K ≤ gx * N⁻¹ * (q ^ 2 - 1) := by
  have h1 := mul_le_mul_of_nonneg_right (C.g_ge h) C.i_pos.le
  have h2 := mul_le_mul_of_nonneg_right C.g_le_gx (mul_nonneg C.i_pos.le (z_nonneg hq))
  rw [C.K_i]
  linarith

theorem gxi_le_α (hω : 0 ≤ ω) : gx * N⁻¹ ≤ α := by
  have h1 := mul_le_mul_of_nonneg_right C.gx_le_α C.i_pos.le
  have h2 : Y * N⁻¹ ≤ 1 := by
    rw [← C.N_i]
    exact mul_le_mul_of_nonneg_right (by linarith [C.eq_N]) C.i_pos.le
  have h3 := mul_le_mul_of_nonneg_left h2 C.α_pos.le
  linarith

theorem log_one_add_le (hq : 2 ≤ q) : Real.log (1 + q) ≤ 8 / 5 * t := by
  have h0 : 0 < q := by linarith
  have h1 : (1 + q) ^ 5 ≤ q ^ 8 := by
    calc (1 + q) ^ 5 ≤ (3 / 2 * q) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      _ = (3 / 2) ^ 5 * q ^ 5 := by ring
      _ ≤ 2 ^ 3 * q ^ 5 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ q ^ 3 * q ^ 5 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq 3) (by positivity)
      _ = q ^ 8 := by ring
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow, ← C.eq_t] at h2
  push_cast at h2
  linarith

/-! ### `q ≥ 1`, `Q ≥ 0`, `ω ≤ 0` -/

theorem case2_neg {ε θ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ : 4 * ε ≤ θ) (hq : 1 ≤ q)
    (hω : ω ≤ 0) (hQ : 0 ≤ Q) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + θ * gain k gx κ Y q v t + lossL ξ K m Q ε q v t l := by
  have hF := (mul_nonneg C.c_pos.le (sq_nonneg ω)).trans (C.F_of_nonpos_ge hω hq)
  have ht := C.t_nonneg hq
  have hz := z_nonneg hq
  have hQ1 : Q ≤ κ * (q ^ 2 - 1) := by linarith [C.eq_Q]
  have hKQ : K * Q ≤ Y * (1 - v ^ 2) := by
    have e1 := mul_le_mul_of_nonneg_left hQ1 C.K_pos.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith [C.eq_M, C.one_le_Y] : M ≤ Y) (C.W_nonneg hq)
    linarith [C.Kκ_le hq]
  have hKQt : K * Q * t ≤ Y * (v ^ 2 - 1 + 2 * t) := by
    have e1 := mul_le_mul_of_nonneg_right hKQ ht
    have e2 := mul_le_mul_of_nonneg_left (mul_log_le_H hq C.eq_v C.eq_t)
      (by linarith [C.one_le_Y] : 0 ≤ Y)
    linarith
  have a1 := mul_le_mul_of_nonneg_left hKQt hε0
  have a2 := mul_le_mul_of_nonneg_right hθ C.YH_nonneg
  have a3 := mul_le_mul_of_nonneg_right hθ C.κH'_nonneg
  have a4 := mul_nonneg hε0 C.YH_nonneg
  have a5 := mul_nonneg hε0 C.κH'_nonneg
  have hθ0 : 0 ≤ θ := by linarith
  have hG : θ * (Y * (v ^ 2 - 1 + 2 * t)) + θ * (κ * (q ^ 2 - 1 - 2 * t))
      ≤ θ * gain k gx κ Y q v t := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hθ0
    rw [C.gain_eq]; linarith [C.κH_nonneg, C.κH'_nonneg, C.gxH'_ge]
  rcases le_total 2 q with h2 | h2
  · have hL := (C.L_2 hε0 hε1 hq hQ l).2
    have e1 := mul_le_mul_of_nonneg_left (C.log_one_add_le h2)
      (mul_nonneg hε0 (mul_nonneg C.K_pos.le hQ))
    linarith
  · rcases le_total (1 / 2 * M) m with hm | hm
    · have hL := C.L_2i hε0 (by norm_num) hq hQ hm l
      have e1 : Q ^ 2 * N⁻¹ ≤ 2 * (κ * (q ^ 2 - 1 - 2 * t)) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ hQ1 2) C.i_pos.le).trans
          (C.sq_i_le hq C.κ_pos.le C.κ_mul_le)
      have e2 : ε ^ 2 * Q ^ 2 * q * N⁻¹ / (4 * (1 / 2)) ≤ ε * (2 * (κ * (q ^ 2 - 1 - 2 * t))) := by
        have f1 : ε ^ 2 * (q / 2) ≤ ε * 1 := by nlinarith
        have f2 := mul_le_mul_of_nonneg_right f1 (mul_nonneg (sq_nonneg Q) C.i_pos.le)
        have f3 := mul_le_mul_of_nonneg_left e1 hε0
        linarith
      linarith
    · have hL := (C.L_2 hε0 hε1 hq hQ l).1
      have e1 := mul_le_mul_of_nonneg_left (C.Kz_le hq hm) C.κ_pos.le
      have e2 := mul_le_mul_of_nonneg_left hQ1 C.K_pos.le
      have e3 : K * Q * (q / 2) ≤ K * Q :=
        mul_le_of_le_one_right (mul_nonneg C.K_pos.le hQ) (by linarith)
      have e4 := mul_le_mul_of_nonneg_left (show K * Q * (q / 2) ≤ 4 * (κ * (q ^ 2 - 1 - 2 * t))
        by linarith) hε0
      linarith

/-! ### `q ≥ 1`, `Q ≥ 0`, `ω ≥ 0` -/

theorem KQ_le (hq : 1 ≤ q) (hω : 0 ≤ ω) : K * Q ≤ ω + (Y + κ) * (1 - v ^ 2) := by
  have e1 := C.Kκ_le hq
  have e2 := mul_le_mul_of_nonneg_right
    (by linarith [C.eq_M, C.one_le_Y, C.upper] : M ≤ Y + κ) (C.W_nonneg hq)
  have e3 := mul_le_mul_of_nonneg_right C.K_le hω
  have e4 : K * Q = K * ω + K * (κ * (q ^ 2 - 1)) := by rw [C.eq_Q]; ring
  linarith

theorem KQt_le (hq : 1 ≤ q) (hω : 0 ≤ ω) :
    K * Q * t ≤ ω * t + (Y + κ) * (v ^ 2 - 1 + 2 * t) := by
  have e1 := mul_le_mul_of_nonneg_right (C.KQ_le hq hω) (C.t_nonneg hq)
  have e2 := mul_le_mul_of_nonneg_left (mul_log_le_H hq C.eq_v C.eq_t)
    (by linarith [C.one_le_Y, C.κ_pos] : 0 ≤ Y + κ)
  linarith

theorem ωH'_le : ω * (q ^ 2 - 1 - 2 * t) ≤ κ * (q ^ 2 - 1 - 2 * t) :=
  mul_le_mul_of_nonneg_right C.upper C.H'_nonneg

theorem case2_pos_large {ε θ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ : 13 / 5 * ε ≤ θ) (hθ1 : 1 ≤ θ)
    (hq : 2 ≤ q) (h : 2 + 13 / 5 * ε * t ≤ 2 * θ * (q ^ 2 - 1 - 2 * t))
    (hω : 0 ≤ ω) (hQ : 0 ≤ Q) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + θ * gain k gx κ Y q v t + lossL ξ K m Q ε q v t l := by
  have hq1 : 1 ≤ q := by linarith
  have hF := C.F_ge
  have h1 := mul_nonneg (mul_nonneg C.α_pos.le hω) (z_nonneg hq1)
  have h2 := mul_nonneg C.c_pos.le (sq_nonneg ω)
  have h3 := mul_nonneg hω C.v_pos.le
  have hL := (C.L_2 hε0 hε1 hq1 hQ l).2
  have e1 := mul_le_mul_of_nonneg_left (C.log_one_add_le hq)
    (mul_nonneg hε0 (mul_nonneg C.K_pos.le hQ))
  have e2 := mul_le_mul_of_nonneg_left (C.KQt_le hq1 hω) (by linarith : 0 ≤ 13 / 5 * ε)
  have e3 := mul_le_mul_of_nonneg_left h hω
  have e4 : 0 ≤ (Y + κ) * (v ^ 2 - 1 + 2 * t) :=
    mul_nonneg (by linarith [C.one_le_Y, C.κ_pos]) C.H_nonneg
  have e5 := mul_le_mul_of_nonneg_right hθ e4
  have hG : θ * ((Y + κ) * (v ^ 2 - 1 + 2 * t)) + θ * (2 * (ω * (q ^ 2 - 1 - 2 * t)))
      ≤ θ * gain k gx κ Y q v t := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [C.gain_eq]; linarith [C.gxH'_ge, C.ωH'_le]
  linarith [C.h_nonneg]

theorem t_le_of_two_le : t ≤ q / 2 - 153 / 500 := by
  have e1 := Real.log_le_sub_one_of_pos (by linarith [C.q_pos] : 0 < q / 2)
  rw [Real.log_div C.q_pos.ne' two_ne_zero, ← C.eq_t] at e1
  linarith [Real.log_two_lt_d9]

theorem case2A_pos (hq : 1 ≤ q) (hω : 0 ≤ ω) (hQ : 0 ≤ Q) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + 1 * gain k gx κ Y q v t + lossL ξ K m Q (1 / 4) q v t l := by
  have ht2 := C.t_le_of_two_le
  rcases le_total 2 q with h2 | h2
  · refine C.case2_pos_large (by norm_num) (by norm_num) (by norm_num) le_rfl h2 ?_ hω hQ l
    nlinarith
  have ht := C.t_nonneg hq
  have hz := z_nonneg hq
  have hF := C.F_ge
  have hv := mul_le_mul_of_nonneg_left (one_sub_le_log C.q_pos C.eq_v C.eq_t) hω
  have hKQt := C.KQt_le hq hω
  have hαz := mul_nonneg (mul_nonneg C.α_pos.le hω) hz
  obtain ⟨s, hs, hs2⟩ := C.exists_s
  have hY : 0 < Y := by linarith [C.one_le_Y]
  have hs0 : 0 ≤ s := by
    by_contra h
    linarith [mul_neg_of_neg_of_pos (not_le.1 h) hY]
  have key : 0 ≤ 7 / 8 * s ^ 2 + 3 / 4 * (v ^ 2 - 1 + 2 * t) + s * (q ^ 2 - 1 - 2 * t)
      - 9 / 4 * (s * t) := by
    have e1 := H_ge_cubic hq C.eq_v C.eq_t
    have e2 := mul_le_mul_of_nonneg_left (H'_ge_sq hq C.eq_t) hs0
    have e3 : 0 ≤ t ^ 2 * (3 / 56 + 2 / 7 * (t * (11 / 2 - 4 * t))) :=
      mul_nonneg (sq_nonneg t) (by nlinarith [mul_nonneg ht (by linarith : 0 ≤ 11 / 2 - 4 * t)])
    nlinarith [sq_nonneg (s + t * (2 * t - 9 / 4) * (4 / 7))]
  have h5 := mul_nonneg hY.le key
  have h6 : ω * t = Y * (s * t) := by rw [hs]; ring
  have h7 : ω * (q ^ 2 - 1 - 2 * t) = Y * (s * (q ^ 2 - 1 - 2 * t)) := by rw [hs]; ring
  have h8 := C.ωH'_le
  rw [C.gain_eq]
  have hκH := C.κH_nonneg
  have hκH' := C.κH'_nonneg
  have hh := C.h_nonneg
  rcases le_total (1 / 2 * M) m with hm | hm
  · have hL := C.L_2i (ε := 1 / 4) (by norm_num) (by norm_num) hq hQ hm l
    have e1 := C.sq_i_le hq C.κ_pos.le C.κ_mul_le
    have e2 : Q ^ 2 * N⁻¹ ≤ 2 * (ω ^ 2 * N⁻¹) + 2 * ((κ * (q ^ 2 - 1)) ^ 2 * N⁻¹) := by
      have : Q ^ 2 ≤ 2 * ω ^ 2 + 2 * (κ * (q ^ 2 - 1)) ^ 2 := by
        rw [C.eq_Q]; linarith [sq_nonneg (ω - κ * (q ^ 2 - 1))]
      have := mul_le_mul_of_nonneg_right this C.i_pos.le
      linarith
    have e3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg Q) C.i_pos.le)
    linarith [C.ω2_le, C.gxH'_ge]
  · have hL := (C.L_2 (ε := 1 / 4) (by norm_num) (by norm_num) hq hQ l).1
    have e1 := mul_le_mul_of_nonneg_left (C.Kz_le hq hm) C.κ_pos.le
    have e2 : K * Q * (q / 2) ≤ K * Q :=
      mul_le_of_le_one_right (mul_nonneg C.K_pos.le hQ) (by linarith)
    have e3 : K * Q = K * ω + K * (κ * (q ^ 2 - 1)) := by rw [C.eq_Q]; ring
    have e4 := mul_le_mul_of_nonneg_right (C.K_le_gx hq hm) hω
    have e5 := mul_le_mul_of_nonneg_right (C.gxi_le_α hω) (mul_nonneg hz hω)
    linarith [C.gxH'_ge, mul_nonneg C.c_pos.le (sq_nonneg ω)]

theorem case2B_pos (hq : 1 ≤ q) (hω : 0 ≤ ω) (hQ : 0 ≤ Q) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + 10 * gain k gx κ Y q v t + lossL ξ K m Q 1 q v t l := by
  have ht2 := C.t_le_of_two_le
  rcases le_total 2 q with h2 | h2
  · refine C.case2_pos_large (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 ?_ hω hQ l
    nlinarith
  have ht := C.t_nonneg hq
  have hz := z_nonneg hq
  have hF := C.F_ge
  have hv := mul_le_mul_of_nonneg_left (one_sub_le_log C.q_pos C.eq_v C.eq_t) hω
  have hKQt := C.KQt_le hq hω
  have hαz := mul_nonneg (mul_nonneg C.α_pos.le hω) hz
  have hκH := C.κH_nonneg
  have hκH' := C.κH'_nonneg
  have hh := C.h_nonneg
  have hcω := mul_nonneg C.c_pos.le (sq_nonneg ω)
  have hKQ := C.KQ_le hq hω
  have hgH := C.gxH'_ge
  have hωH := C.ωH'_le
  rw [C.gain_eq]
  rcases le_total (3 / 2) q with h3 | h3
  · have hL := (C.L_2 (ε := 1) (by norm_num) le_rfl hq hQ l).1
    have e2 : K * Q * (q / 2) ≤ K * Q :=
      mul_le_of_le_one_right (mul_nonneg C.K_pos.le hQ) (by linarith)
    have hv3 : v ≤ 2 / 3 := by nlinarith [C.eq_v, C.v_pos]
    have e3 : 1 - v ^ 2 ≤ 9 * (v ^ 2 - 1 + 2 * t) := by
      have := H_ge hq C.eq_v C.eq_t
      nlinarith [C.v_pos]
    have e4 := mul_le_mul_of_nonneg_left e3 (by linarith [C.one_le_Y, C.κ_pos] : 0 ≤ Y + κ)
    have e5 : 3 * t + 1 ≤ 20 * (q ^ 2 - 1 - 2 * t) := by
      have := sq_le_H' C.q_pos C.eq_t
      nlinarith
    have e6 := mul_le_mul_of_nonneg_left e5 hω
    linarith
  · obtain ⟨s, hs, hs2⟩ := C.exists_s
    have hY : 0 < Y := by linarith [C.one_le_Y]
    have key : 0 ≤ 1 / 4 * s ^ 2 + 9 * (v ^ 2 - 1 + 2 * t) - 3 * (s * t) := by
      have e1 := H_ge_cubic hq C.eq_v C.eq_t
      have e2 := mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 - 4 / 3 * t)
      nlinarith [sq_nonneg (s / 2 - 3 * t)]
    have h5 := mul_nonneg hY.le key
    have h6 : ω * t = Y * (s * t) := by rw [hs]; ring
    rcases le_total (3 / 4 * M) m with hm | hm
    · have hL := C.L_2i (ε := 1) (by norm_num) (by norm_num) hq hQ hm l
      have e1 := C.sq_i_le hq C.κ_pos.le C.κ_mul_le
      have e2 : Q ^ 2 * N⁻¹ ≤ 3 / 2 * (ω ^ 2 * N⁻¹) + 3 * ((κ * (q ^ 2 - 1)) ^ 2 * N⁻¹) := by
        have : Q ^ 2 ≤ 3 / 2 * ω ^ 2 + 3 * (κ * (q ^ 2 - 1)) ^ 2 := by
          rw [C.eq_Q]; linarith [sq_nonneg (ω - 2 * (κ * (q ^ 2 - 1)))]
        have := mul_le_mul_of_nonneg_right this C.i_pos.le
        linarith
      have e3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg Q) C.i_pos.le)
      linarith [C.ω2_le]
    · have hL := (C.L_2 (ε := 1) (by norm_num) le_rfl hq hQ l).1
      have e1 := mul_le_mul_of_nonneg_left (C.Kz_le hq hm) C.κ_pos.le
      have e2 : K * Q * (q / 2) ≤ K * Q * (3 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg C.K_pos.le hQ)
      have e3 : K * Q = K * ω + K * (κ * (q ^ 2 - 1)) := by rw [C.eq_Q]; ring
      have e4 := mul_le_mul_of_nonneg_right (C.K_le_gx hq hm) hω
      have e5 := mul_le_mul_of_nonneg_right (C.gxi_le_α hω) (mul_nonneg hz hω)
      -- `2 gx (p - 1) ω / N ≤ 10 gx h p + ω ^ 2 / (2 N)`
      have e6 : 2 * (gx * N⁻¹ * (q ^ 2 - 1) * ω)
          ≤ 10 * (gx * (q ^ 2 - 1 - 2 * t)) + 1 / 2 * (ω ^ 2 * N⁻¹) := by
        have f1 : 2 * (q ^ 2 - 1) ^ 2 ≤ 10 * (q ^ 2 - 1 - 2 * t) := by
          have g1 := H'_ge hq C.eq_t
          have g2 := mul_le_mul_of_nonneg_right (by nlinarith : q ^ 2 ≤ 9 / 4) C.H'_nonneg
          linarith [C.H'_nonneg]
        have f2 := mul_le_mul_of_nonneg_left f1 C.gx_pos.le
        have f3 : gx * N⁻¹ ≤ 1 := by
          rw [← C.N_i]; exact mul_le_mul_of_nonneg_right C.N_ge C.i_pos.le
        have f4 := mul_le_mul_of_nonneg_right f3 (mul_nonneg (sq_nonneg ω) C.i_pos.le)
        have f5 := mul_nonneg C.gx_pos.le (sq_nonneg (2 * (q ^ 2 - 1) - ω * N⁻¹))
        linarith
      linarith [C.ω2_le]

/-! ### `q ≥ 1`, `Q ≤ 0` -/

theorem ω_nonpos_of_Q (hq : 1 ≤ q) (hQ : Q ≤ 0) : ω ≤ 0 ∧ -Q ≤ -ω := by
  have := mul_nonneg C.κ_pos.le (z_nonneg hq)
  constructor <;> linarith [C.eq_Q]

theorem one_le_log_of_four (hq : 4 ≤ q) : 1 ≤ t := by
  have h1 := Real.log_le_log (by norm_num) hq
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, ← C.eq_t] at h1
  push_cast at h1
  linarith [Real.log_two_gt_d9]

theorem case3_zero {ε θ : ℝ} (hθ : 0 ≤ θ) (hq : 1 ≤ q) (hQ : Q ≤ 0) (hm : 0 = m) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + θ * gain k gx κ Y q v t + lossL ξ K m Q ε q v t l := by
  have hQ0 : Q = 0 := by linarith [C.neg_Q_le]
  have h1 : lossL ξ K m Q ε q v t l = 0 := by unfold lossL; rw [hQ0, ← hm]; ring
  have h2 := C.F_of_nonpos_ge (C.ω_nonpos_of_Q hq hQ).1 hq
  linarith [mul_nonneg hθ C.gain_nonneg, mul_nonneg C.c_pos.le (sq_nonneg ω)]

/-- What the case `q ≥ 4` needs. -/
theorem case3_large {ε θ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεq : 1 ≤ 2 * (ε * q)) (hθ : 1 ≤ θ)
    (hq : 4 ≤ q) (h : ε * Real.log (1 + 2 * (ε * q)) ≤ 2 * t) (hQ : Q ≤ 0) (hm : 0 < m) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + θ * gain k gx κ Y q v t + lossL ξ K m Q ε q v t l := by
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨hω, hw⟩ := C.ω_nonpos_of_Q hq1 hQ
  have hL := (C.L_3 hε0 hε1 hq1 hQ hm l).2 hεq
  have hF := C.F_of_nonpos_ge hω hq1
  have h1 : K * -Q ≤ 1 / 2 := by
    have e1 := mul_le_mul_of_nonneg_right C.K_le (neg_nonneg.2 hQ)
    linarith [C.two_ω, C.y_le]
  have h2 : 0 ≤ ε * Real.log (1 + 2 * (ε * q)) :=
    mul_nonneg hε0 (Real.log_nonneg (by linarith))
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have ht := C.one_le_log_of_four hq
  have h4 : t ≤ gain k gx κ Y q v t := by
    have e1 := mul_le_mul_of_nonneg_right C.one_le_Y C.H_nonneg
    rw [C.gain_eq]
    linarith [C.κH_nonneg, C.κH'_nonneg, C.gxH'_ge, sq_nonneg v]
  have h5 := mul_le_mul_of_nonneg_right hθ C.gain_nonneg
  linarith [mul_nonneg C.c_pos.le (sq_nonneg ω)]

/-- `Q ^ 2 / m ≤ -Q`. -/
theorem Q2_div_le (hQ : Q ≤ 0) (hm : 0 < m) : Q ^ 2 / m ≤ -Q := by
  rw [div_le_iff₀ hm]
  have := mul_le_mul_of_nonneg_left C.neg_Q_le (neg_nonneg.2 hQ)
  linarith

theorem KQ2_le (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (h : β * M ≤ m) :
    β * (K * (Q ^ 2 / m)) ≤ Q ^ 2 * N⁻¹ := by
  have h1 : β * (K * (Q ^ 2 / m)) = Q ^ 2 * N⁻¹ * (β * M / m) := by rw [C.K_i]; field_simp
  rw [h1]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg Q) C.i_pos.le) ((div_le_one hm).2 h)

theorem case3A (hq : 1 ≤ q) (hQ : Q ≤ 0) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + 1 * gain k gx κ Y q v t + lossL ξ K m Q (1 / 4) q v t l := by
  rcases C.m_nonneg.eq_or_lt with hm | hm
  · exact C.case3_zero (by norm_num) hq hQ hm l
  rcases le_total 4 q with h4 | h4
  · refine C.case3_large (by norm_num) (by norm_num) (by linarith) le_rfl h4 ?_ hQ hm l
    have h1 := Real.log_le_log (by linarith) (by linarith : 1 + 2 * (1 / 4 * q) ≤ q)
    rw [← C.eq_t] at h1
    linarith [C.t_nonneg hq]
  obtain ⟨hω, hw⟩ := C.ω_nonpos_of_Q hq hQ
  have hF := C.F_of_nonpos_ge hω hq
  have hL := (C.L_3 (ε := 1 / 4) (by norm_num) (by norm_num) hq hQ hm l).1
  have hK2 : 0 ≤ K * (Q ^ 2 / m) := mul_nonneg C.K_pos.le (div_nonneg (sq_nonneg Q) hm.le)
  have h1 : K * ((1 / 4) ^ 2 * Q ^ 2 * q / (2 * (2 - 1 / 4) * m)) ≤ 1 / 14 * (K * (Q ^ 2 / m)) := by
    have e1 : K * ((1 / 4) ^ 2 * Q ^ 2 * q / (2 * (2 - 1 / 4) * m))
        = K * (Q ^ 2 / m) * (q / 56) := by field_simp; ring
    rw [e1]
    have := mul_le_mul_of_nonneg_left (by linarith : q / 56 ≤ 1 / 14) hK2
    linarith
  have hω2 : Q ^ 2 * N⁻¹ ≤ c * ω ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ C.i_pos.le) C.ω2_le
    rw [← neg_sq Q, ← neg_sq ω]; exact pow_le_pow_left₀ (by linarith) hw 2
  rcases le_total (1 / 2 * M) m with hm2 | hm2
  · have h2 := C.KQ2_le hm (by norm_num) hm2
    linarith [C.gain_nonneg, mul_nonneg C.c_pos.le (sq_nonneg ω)]
  · have h2 := mul_le_mul_of_nonneg_left (C.Q2_div_le hQ hm) C.K_pos.le
    have h3 : K * -Q ≤ M ^ 2 * N⁻¹ := by
      have : K * -Q ≤ K * M := mul_le_mul_of_nonneg_left
        (by linarith [C.two_ω, C.y_le, C.half_le_M]) C.K_pos.le
      rw [show M ^ 2 * N⁻¹ = K * M by rw [C.K_i]; ring]; exact this
    have h4 := C.M2_le hq (by norm_num) hm2
    have h5 := mul_le_mul_of_nonneg_right C.g_le_gx C.H'_nonneg
    rw [C.gain_eq]
    linarith [C.κH_nonneg, C.κH'_nonneg, C.YH_nonneg, C.gxH'_ge,
      mul_nonneg C.c_pos.le (sq_nonneg ω)]

theorem case3B (hq : 1 ≤ q) (hQ : Q ≤ 0) (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + 10 * gain k gx κ Y q v t + lossL ξ K m Q 1 q v t l := by
  rcases C.m_nonneg.eq_or_lt with hm | hm
  · exact C.case3_zero (by norm_num) hq hQ hm l
  rcases le_total 4 q with h4 | h4
  · refine C.case3_large (by norm_num) le_rfl (by linarith) (by norm_num) h4 ?_ hQ hm l
    have h1 := Real.log_le_log (by linarith) (by nlinarith : 1 + 2 * (1 * q) ≤ q ^ 2)
    rw [Real.log_pow, ← C.eq_t] at h1
    push_cast at h1
    linarith
  obtain ⟨hω, hw⟩ := C.ω_nonpos_of_Q hq hQ
  have hF := C.F_of_nonpos_ge hω hq
  have hL := (C.L_3 (ε := 1) (by norm_num) le_rfl hq hQ hm l).1
  have hK2 : 0 ≤ K * (Q ^ 2 / m) := mul_nonneg C.K_pos.le (div_nonneg (sq_nonneg Q) hm.le)
  have h1 : K * (1 ^ 2 * Q ^ 2 * q / (2 * (2 - 1) * m)) = K * (Q ^ 2 / m) * (q / 2) := by
    field_simp; ring
  rw [h1] at hL
  have h2 := mul_le_mul_of_nonneg_left (C.Q2_div_le hQ hm) C.K_pos.le
  have hcω := mul_nonneg C.c_pos.le (sq_nonneg ω)
  rcases le_total (3 / 2) q with h3 | h3
  · have e1 : K * -Q ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right C.K_le (neg_nonneg.2 hQ)
      linarith [C.two_ω, C.y_le]
    have e2 : K * (Q ^ 2 / m) * (q / 2) ≤ 1 / 2 * 2 :=
      mul_le_mul (h2.trans e1) (by linarith) (by linarith) (by norm_num)
    have hv3 : v ≤ 2 / 3 := by nlinarith [C.eq_v, C.v_pos]
    have e3 : 1 / 10 ≤ v ^ 2 - 1 + 2 * t := by
      have := H_ge hq C.eq_v C.eq_t
      nlinarith
    have e4 := mul_le_mul_of_nonneg_right C.one_le_Y C.H_nonneg
    rw [C.gain_eq]
    linarith [C.κH_nonneg, C.κH'_nonneg, C.gxH'_ge]
  · have e1 := mul_le_mul_of_nonneg_left (by linarith : q / 2 ≤ 3 / 4) hK2
    rcases le_total (3 / 4 * M) m with hm2 | hm2
    · have h5 := C.KQ2_le hm (by norm_num) hm2
      have hω2 : Q ^ 2 * N⁻¹ ≤ c * ω ^ 2 := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ C.i_pos.le) C.ω2_le
        rw [← neg_sq Q, ← neg_sq ω]; exact pow_le_pow_left₀ (by linarith) hw 2
      linarith [C.gain_nonneg]
    · have h3 : 3 / 4 * (K * -Q) ≤ ω ^ 2 * N⁻¹ + 9 / 64 * (M ^ 2 * N⁻¹) := by
        have f1 : K * -Q ≤ K * -ω := mul_le_mul_of_nonneg_left hw C.K_pos.le
        have f2 : K * -ω = M * -ω * N⁻¹ := by rw [C.K_i]; ring
        have f3 := mul_nonneg (sq_nonneg (ω + 3 / 8 * M)) C.i_pos.le
        linarith
      have h4 := C.M2_le hq (by norm_num) hm2
      have h5 := mul_le_mul_of_nonneg_right C.g_le_gx C.H'_nonneg
      rw [C.gain_eq]
      linarith [C.κH_nonneg, C.κH'_nonneg, C.YH_nonneg, C.gxH'_ge, C.ω2_le]

/-! ### Both values -/

theorem caseA (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + 1 * gain k gx κ Y q v t + lossL ξ K m Q (1 / 4) q v t l := by
  rcases le_total q 1 with hq | hq
  · exact C.case1A hq l
  rcases le_total Q 0 with hQ | hQ
  · exact C.case3A hq hQ l
  rcases le_total 0 ω with hω | hω
  · exact C.case2A_pos hq hω hQ l
  · exact C.case2_neg (by norm_num) (by norm_num) (by norm_num) hq hω hQ l

theorem caseB (l : ℝ) :
    0 ≤ lossF g gx ω α c K q v t + 10 * gain k gx κ Y q v t + lossL ξ K m Q 1 q v t l := by
  rcases le_total q 1 with hq | hq
  · exact C.case1B hq l
  rcases le_total Q 0 with hQ | hQ
  · exact C.case3B hq hQ l
  rcases le_total 0 ω with hω | hω
  · exact C.case2B_pos hq hω hQ l
  · exact C.case2_neg (by norm_num) (by norm_num) (by norm_num) hq hω hQ l

/-! ### All values -/

omit C in
theorem lossL_affine (ε l : ℝ) : lossL ξ K m Q ε q v t l
    = lossL ξ K m Q 0 q v t l + ε * (lossL ξ K m Q 1 q v t l - lossL ξ K m Q 0 q v t l) := by
  unfold lossL; ring

/-- At `x = x*`. -/
theorem at_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hq : q = 1) (l : ℝ) :
    0 < lossF g gx ω α c K q v t + lossL ξ K m Q ε q v t l ∨ (ω = 0 ∧ l = 0) := by
  subst hq
  have hv : v = 1 := by linarith [C.eq_v]
  have ht : t = 0 := by rw [C.eq_t, Real.log_one]
  have hm : m = M := by linarith [C.eq_m, C.N_eq]
  have hQ : Q = ω := by linarith [C.eq_Q]
  subst hv ht hm hQ
  have hM := C.M_pos
  have hF : lossF g gx Q α c K 1 1 0 = c * Q ^ 2 := by unfold lossF; ring
  rw [hF]
  by_cases h0 : Q = 0
  · by_cases hl : l = 0
    · exact Or.inr ⟨h0, hl⟩
    · refine Or.inl ?_
      have h1 : 0 < l ^ 2 := by positivity
      have h2 := mul_pos (mul_pos C.K_pos hM) (h1.trans_le (sq_le_exp l))
      have h3 : lossL ξ K m Q ε 1 1 0 l = K * m * (Real.exp l + Real.exp (-l) - 2) := by
        unfold lossL; rw [h0]; ring
      rw [h3, h0]
      linarith
  · refine Or.inl ?_
    have h1 : 0 < c * Q ^ 2 := mul_pos C.c_pos (by positivity)
    have hε2 : ε ^ 2 < 1 := by nlinarith
    have hKc : K / m ≤ c := by rw [div_le_iff₀ hM]; exact C.KM_le
    have h4 := mul_le_mul_of_nonneg_right hKc (sq_nonneg Q)
    have h5 := mul_lt_mul_of_pos_right hε2 h1
    rcases le_total 0 Q with hQ0 | hQ0
    · have h2 := C.L_2i hε0.le one_pos le_rfl hQ0 (by linarith) l
      have h3 : ε ^ 2 * Q ^ 2 * 1 * N⁻¹ / (4 * 1) = ε ^ 2 * (Q ^ 2 * N⁻¹) / 4 := by ring
      have h6 := mul_le_mul_of_nonneg_left C.ω2_le (sq_nonneg ε)
      rw [h3] at h2
      linarith
    · have h2 := (C.L_3 hε0.le hε1.le le_rfl hQ0 hM l).1
      have h3 : K * (ε ^ 2 * Q ^ 2 * 1 / (2 * (2 - ε) * m))
          = K / m * Q ^ 2 * ε ^ 2 * (1 / (2 * (2 - ε))) := by
        have : 2 - ε ≠ 0 := by linarith
        field_simp
      have h6 : 1 / (2 * (2 - ε)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h7 : 0 ≤ K / m * Q ^ 2 * ε ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg C.K_pos.le hM.le) (sq_nonneg Q)) (sq_nonneg ε)
      have h8 := mul_le_mul_of_nonneg_left h6 h7
      have h9 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ε)
      rw [h3] at h2
      linarith

/-- **The reduced inequality.** The loss is positive except at the equilibrium. -/
theorem loss_pos {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 4 * ε ≤ θ * (1 - ε) ^ 2) (l : ℝ) :
    0 < lossF g gx ω α c K q v t + θ * gain k gx κ Y q v t + lossL ξ K m Q ε q v t l
      ∨ (q = 1 ∧ ω = 0 ∧ l = 0) := by
  have hG := C.gain_nonneg
  have h1ε : 0 < (1 - ε) ^ 2 := pow_pos (by linarith) 2
  have hθ0 : 0 < θ := pos_of_mul_pos_left (by linarith) h1ε.le
  by_cases hq : q = 1
  · rcases C.at_one hε0 hε1 hq l with h | h
    · exact Or.inl (by linarith [mul_nonneg hθ0.le hG])
    · exact Or.inr ⟨hq, h⟩
  refine Or.inl ?_
  have hG' : 0 < gain k gx κ Y q v t := by
    have h1 : 0 < (q - 1) ^ 2 := by
      have : q - 1 ≠ 0 := sub_ne_zero.2 hq
      positivity
    have h2 := mul_pos C.gx_pos (h1.trans_le (sq_le_H' C.q_pos C.eq_t))
    rw [C.gain_eq]
    linarith [C.κH_nonneg, C.κH'_nonneg, C.YH_nonneg]
  have hA := C.caseA l
  have hB := C.caseB l
  have h0 : 0 ≤ lossF g gx ω α c K q v t + lossL ξ K m Q 0 q v t l := by
    have hF : 0 ≤ lossF g gx ω α c K q v t := by
      have hcω := mul_nonneg C.c_pos.le (sq_nonneg ω)
      rcases le_total 0 ω with hω | hω <;> rcases le_total q 1 with hq1 | hq1
      · exact hcω.trans (C.F_of_nonneg_le hω hq1)
      · exact C.F_of_nonneg_ge hω hq1
      · exact C.F_of_nonpos_le hω hq1
      · exact hcω.trans (C.F_of_nonpos_ge hω hq1)
    have hL : 0 ≤ lossL ξ K m Q 0 q v t l := by
      have := mul_nonneg C.K_pos.le (mul_nonneg (mul_nonneg C.m_nonneg C.v_pos.le)
        ((sq_nonneg l).trans (sq_le_exp l)))
      unfold lossL; linarith
    linarith
  rw [lossL_affine (1 / 4)] at hA
  rw [lossL_affine ε]
  rcases le_total ε (1 / 4) with hε | hε
  · have h1 := mul_nonneg (by linarith : 0 ≤ 1 - 4 * ε) h0
    have h2 := mul_nonneg (by linarith : 0 ≤ 4 * ε) hA
    have h3 : 4 * ε < θ :=
      hθ.trans_lt (mul_lt_of_lt_one_right hθ0 (by nlinarith : (1 - ε) ^ 2 < 1))
    have h4 := mul_pos (sub_pos.2 h3) hG'
    linarith
  · have h1 := mul_nonneg (by linarith : 0 ≤ 4 / 3 * (1 - ε)) hA
    have h2 := mul_nonneg (by linarith : 0 ≤ 1 / 3 * (4 * ε - 1)) hB
    have h3 : 12 * ε - 2 < θ := by
      refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ hθ) h1ε.le
      nlinarith [mul_nonneg (sub_nonneg.2 hε) (sq_nonneg (ε - 1 / 2)),
        mul_nonneg (sub_nonneg.2 hε) (sq_nonneg (ε - 1 / 4)), sq_nonneg (ε - 3 / 10)]
    have h4 := mul_pos (sub_pos.2 h3) hG'
    linarith

end Cell

end SIRS.Unified.Unordered.Double
