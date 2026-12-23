module

public import SIRS.Unordered.DoubleCell

@[expose] public section

/-!
# The part of the loss that depends on `z`, under condition (Z)

`lossL` is the part of the loss that depends on `l = log (u / (M q))`, where `u = z / z*`. It can be negative.
The lemmas give lower bounds for it, one for each kind of point. `i` stands for `1 / N`.
-/

open Set

namespace SIRS.Unified.Unordered.Double

/-- The terms with `z`. Here `ε = q₁ / q₂`. -/
noncomputable def lossL (ξ K m Q ε q v t l : ℝ) : ℝ :=
  K * (m * v * (Real.exp l + Real.exp (-l) - 2)
    + ε * Q * (ξ * (q - 1) - (1 + ξ) * t + ξ * q * (Real.exp l - 1 - l) - (1 + ξ - ξ * q) * l))

/-- What is gained from the infections and from the deaths of susceptible people. -/
noncomputable def gain (k gx κ Y q v t : ℝ) : ℝ :=
  (Y + κ) * (v ^ 2 - 1 + 2 * t) + k * gx * (q ^ 2 - 1 - 2 * t)

variable {k g gx y κ ω M N Y α c ξ K q v t m Q : ℝ}

namespace Cell

variable (C : Cell k g gx y κ ω M N Y α c ξ K q v t m Q)
include C

theorem gain_nonneg : 0 ≤ gain k gx κ Y q v t := by
  have h1 := mul_nonneg (by linarith [C.one_le_Y, C.κ_pos] : 0 ≤ Y + κ) C.H_nonneg
  have h2 := mul_nonneg (by linarith [C.kgx, C.κ_pos, C.gx_pos] : 0 ≤ k * gx) C.H'_nonneg
  unfold gain; linarith

theorem i_pos : 0 < N⁻¹ := inv_pos.2 C.N_pos
theorem N_i : N * N⁻¹ = 1 := mul_inv_cancel₀ C.N_pos.ne'
theorem K_i : K = M * N⁻¹ := by rw [← C.eq_K, mul_assoc, C.N_i, mul_one]
theorem i_le : N⁻¹ ≤ c := by
  rw [inv_le_iff_one_le_mul₀ C.N_pos]; exact C.one_le_cN
theorem c1_nonneg_of_ge (hq : 1 ≤ q) : 0 ≤ 1 + ξ - ξ * q := by
  linarith [C.ξq_le, v_le_one hq C.eq_v, C.ξ_nonneg]
theorem c1_le_of_ge (hq : 1 ≤ q) : 1 + ξ - ξ * q ≤ 1 := by
  linarith [mul_le_mul_of_nonneg_left hq C.ξ_nonneg]
theorem mv_mul (β : ℝ) : m * v * q * β = m * β := by linear_combination m * β * C.eq_v

theorem K_div_le {β X : ℝ} (hβ : 0 < β) (hX : 0 ≤ X) (h : β * M ≤ m) :
    K * (X / (m * v)) ≤ X * q * N⁻¹ / β := by
  have hm : 0 < m := (mul_pos hβ C.M_pos).trans_le h
  have h1 : K * (X / (m * v)) = X * q * N⁻¹ * (M / m) := by
    have hv := C.v_pos.ne'
    rw [C.K_i, eq_inv_of_mul_eq_one_left C.eq_v]
    field_simp
  have h2 : M / m ≤ 1 / β := by rw [div_le_div_iff₀ hm hβ]; linarith
  rw [h1, div_eq_mul_one_div _ β]
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hX C.q_pos.le) C.i_pos.le)

/-! ### `x ≤ x*` -/

theorem L_1a {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : q ≤ 1) (hQ : 0 ≤ Q) (l : ℝ) :
    -(c * ω ^ 2) ≤ lossL ξ K m Q ε q v t l := by
  have hv := one_le_v C.q_pos hq C.eq_v
  have ht : 0 ≤ -t := by rw [C.eq_t]; linarith [Real.log_nonpos C.q_pos.le hq]
  have hM : M ≤ m := by
    have := mul_le_mul_of_nonneg_left (by nlinarith [C.q_pos] : q ^ 2 ≤ 1) C.g_nonneg
    linarith [C.eq_m, C.N_eq]
  have hm : 0 < m := C.M_pos.trans_le hM
  have hQω : Q ≤ ω := by
    have := mul_nonneg C.κ_pos.le (by nlinarith [C.q_pos] : 0 ≤ 1 - q ^ 2)
    linarith [C.eq_Q]
  have h1 := loss_square (r := m * v) (a := ξ * q) (c := 1 + ξ - ξ * q) (C := ε * Q)
    (mul_pos hm C.v_pos) (mul_nonneg C.ξ_nonneg C.q_pos.le) (mul_nonneg hε0 hQ) l
  have h2 : 0 ≤ ε * Q * (ξ * (q - 1) - (1 + ξ) * t) := by
    refine mul_nonneg (mul_nonneg hε0 hQ) ?_
    have e1 := one_sub_le_log C.q_pos C.eq_v C.eq_t
    have e2 := log_le C.q_pos C.eq_t
    have := mul_nonneg C.ξ_nonneg (by linarith : 0 ≤ q - 1 - t)
    linarith
  have hc0 : 0 ≤ 1 + ξ - ξ * q := by
    linarith [mul_le_mul_of_nonneg_left hq C.ξ_nonneg]
  have hc2 : 1 + ξ - ξ * q ≤ 2 := by linarith [C.ξ_le, mul_nonneg C.ξ_nonneg C.q_pos.le]
  have h3 : K * ((ε * Q) ^ 2 * (1 + ξ - ξ * q) ^ 2 / (4 * (m * v))) ≤ c * ω ^ 2 := by
    have e1 : (ε * Q) ^ 2 ≤ ω ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hε0 hQ) ((mul_le_of_le_one_left hQ hε1).trans hQω) 2
    have e2 : (1 + ξ - ξ * q) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hc0 hc2 2
    have e3 : (ε * Q) ^ 2 * (1 + ξ - ξ * q) ^ 2 / (4 * (m * v)) ≤ ω ^ 2 / (m * v) := by
      rw [div_le_div_iff₀ (by have := mul_pos hm C.v_pos; linarith) (mul_pos hm C.v_pos)]
      have := mul_le_mul e1 e2 (sq_nonneg _) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right this (mul_pos hm C.v_pos).le
      linarith
    have e4 := C.K_div_le one_pos (sq_nonneg ω) (by linarith)
    have e5 := mul_le_mul_of_nonneg_left e3 C.K_pos.le
    have e6 : ω ^ 2 * q * N⁻¹ ≤ ω ^ 2 * c := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ω)
      exact (mul_le_of_le_one_left C.i_pos.le hq).trans C.i_le
    linarith
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) C.K_pos.le
  unfold lossL
  linarith

theorem L_1b {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : q ≤ 1) (hQ : Q ≤ 0) (l : ℝ) :
    -(ε * -Q * -t) - 16 / 27 * ε ^ 2 * Q ^ 2 * N⁻¹ ≤ lossL ξ K m Q ε q v t l := by
  obtain ⟨w, rfl⟩ : ∃ w, Q = -w := ⟨-Q, by ring⟩
  have hw : 0 ≤ w := by linarith
  have ht : 0 ≤ -t := by rw [C.eq_t]; linarith [Real.log_nonpos C.q_pos.le hq]
  have hM : M ≤ m := by
    have := mul_le_mul_of_nonneg_left (by nlinarith [C.q_pos] : q ^ 2 ≤ 1) C.g_nonneg
    linarith [C.eq_m, C.N_eq]
  have hm : 0 < m := C.M_pos.trans_le hM
  have hwm : w ≤ m := by linarith [C.neg_Q_le]
  have hc0 : 0 ≤ 1 + ξ - ξ * q := by
    linarith [mul_le_mul_of_nonneg_left hq C.ξ_nonneg]
  have hc2 : 1 + ξ - ξ * q ≤ 2 - q := by
    linarith [mul_nonneg (sub_nonneg.2 C.ξ_le) (sub_nonneg.2 hq)]
  have h1 := loss_neg (r := m * v) (a := ξ * q) (c := 1 + ξ - ξ * q) (C := ε * w)
    (mul_pos hm C.v_pos) hc0 (mul_nonneg hε0 hw)
    (mul_le_mul ((mul_le_of_le_one_left hw hε1).trans hwm) C.ξq_le
      (mul_nonneg C.ξ_nonneg C.q_pos.le) hm.le) l
  have h2 : K * (ε * w * (ξ * (q - 1) - (1 + ξ) * t)) ≤ ε * w * -t := by
    have e1 : K * (ξ * (q - 1) - (1 + ξ) * t) ≤ -t := by
      have e2 : K * (1 + ξ) ≤ 1 := by rw [C.K_eq]; nlinarith [sq_nonneg ξ]
      have e3 := mul_le_mul_of_nonneg_right e2 ht
      have e4 := mul_nonneg C.K_pos.le (mul_nonneg C.ξ_nonneg (sub_nonneg.2 hq))
      linarith
    have := mul_le_mul_of_nonneg_left e1 (mul_nonneg hε0 hw)
    linarith
  have h3 : K * ((ε * w) ^ 2 * (1 + ξ - ξ * q) ^ 2 / (2 * (m * v)))
      ≤ 16 / 27 * ε ^ 2 * w ^ 2 * N⁻¹ := by
    have e2 : (1 + ξ - ξ * q) ^ 2 ≤ (2 - q) ^ 2 := pow_le_pow_left₀ hc0 hc2 2
    have e3 : (2 - q) ^ 2 * q ≤ 32 / 27 := by
      nlinarith [mul_nonneg (sq_nonneg (q - 2 / 3)) (by linarith : 0 ≤ 8 / 3 - q)]
    have e4 := C.K_div_le (X := (ε * w) ^ 2 * (1 + ξ - ξ * q) ^ 2 / 2) one_pos (by positivity)
      (by linarith)
    have e5 : (ε * w) ^ 2 * (1 + ξ - ξ * q) ^ 2 / (2 * (m * v))
        = (ε * w) ^ 2 * (1 + ξ - ξ * q) ^ 2 / 2 / (m * v) := by rw [div_div]
    have e6 : (1 + ξ - ξ * q) ^ 2 * q ≤ 32 / 27 :=
      (mul_le_mul_of_nonneg_right e2 C.q_pos.le).trans e3
    have e7 := mul_le_mul_of_nonneg_left e6
      (mul_nonneg (sq_nonneg (ε * w)) C.i_pos.le)
    rw [e5]
    linarith
  have h4 := mul_le_mul_of_nonneg_left h1 C.K_pos.le
  unfold lossL
  linarith

/-! ### `x ≥ x*` and `Q ≥ 0` -/

theorem B0_ge : -t ≤ ξ * (q - 1) - (1 + ξ) * t := by
  linarith [mul_nonneg C.ξ_nonneg (by linarith [log_le C.q_pos C.eq_t] : 0 ≤ q - 1 - t)]

theorem L_2i {ε β : ℝ} (hε0 : 0 ≤ ε) (hβ : 0 < β) (hq : 1 ≤ q) (hQ : 0 ≤ Q) (hm : β * M ≤ m)
    (l : ℝ) :
    -(ε * (K * Q) * t) - ε ^ 2 * Q ^ 2 * q * N⁻¹ / (4 * β) ≤ lossL ξ K m Q ε q v t l := by
  have hm0 : 0 < m := (mul_pos hβ C.M_pos).trans_le hm
  have hC := mul_nonneg hε0 hQ
  have h1 := loss_square (r := m * v) (a := ξ * q) (c := 1 + ξ - ξ * q) (C := ε * Q)
    (mul_pos hm0 C.v_pos) (mul_nonneg C.ξ_nonneg C.q_pos.le) hC l
  have h2 := mul_le_mul_of_nonneg_left (C.B0_ge) hC
  have h3 : K * ((ε * Q) ^ 2 * (1 + ξ - ξ * q) ^ 2 / (4 * (m * v)))
      ≤ ε ^ 2 * Q ^ 2 * q * N⁻¹ / (4 * β) := by
    have e1 : (1 + ξ - ξ * q) ^ 2 ≤ 1 :=
      pow_le_one₀ (C.c1_nonneg_of_ge hq) (C.c1_le_of_ge hq)
    have e2 := C.K_div_le (X := (ε * Q) ^ 2 / 4) hβ (by positivity) hm
    have e3 : (ε * Q) ^ 2 * (1 + ξ - ξ * q) ^ 2 / (4 * (m * v)) ≤ (ε * Q) ^ 2 / 4 / (m * v) := by
      rw [div_div]
      refine div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) e1) ?_
      have := mul_pos hm0 C.v_pos; linarith
    have e4 := mul_le_mul_of_nonneg_left e3 C.K_pos.le
    have e5 : (ε * Q) ^ 2 / 4 * q * N⁻¹ / β = ε ^ 2 * Q ^ 2 * q * N⁻¹ / (4 * β) := by
      field_simp
    linarith
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) C.K_pos.le
  unfold lossL
  linarith

theorem L_2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : 1 ≤ q) (hQ : 0 ≤ Q) (l : ℝ) :
    -(ε * (K * Q) * t) - ε * (K * Q) * (q / 2) ≤ lossL ξ K m Q ε q v t l ∧
    -(ε * (K * Q) * t) - ε * (K * Q) * Real.log (1 + q) ≤ lossL ξ K m Q ε q v t l := by
  have hC := mul_nonneg hε0 hQ
  have hh : ε * Q ≤ (m * v + ε * Q * (ξ * q)) * q := by
    have e1 : (m * v + ε * Q * (ξ * q)) * q = m + ε * Q * (ξ * q ^ 2) := by
      linear_combination m * C.eq_v
    have e2 := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hQ hε1).trans C.Q_le)
      (sub_nonneg.2 C.ξ_mul_le)
    rw [e1, C.m_eq]; linarith
  have h1 := loss_linear (r := m * v) (a := ξ * q) (c := 1 + ξ - ξ * q) (C := ε * Q)
    (mul_nonneg C.m_nonneg C.v_pos.le) (mul_nonneg C.ξ_nonneg C.q_pos.le) (C.c1_nonneg_of_ge hq)
    (C.c1_le_of_ge hq) hC C.q_pos hh l
  have h2 := mul_le_mul_of_nonneg_left (C.B0_ge) hC
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1.1 h2) C.K_pos.le
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1.2 h2) C.K_pos.le
  unfold lossL
  constructor <;> linarith

/-! ### `x ≥ x*` and `Q ≤ 0` -/

theorem L_3 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : 1 ≤ q) (hQ : Q ≤ 0) (hm : 0 < m) (l : ℝ) :
    -(K * (ε ^ 2 * Q ^ 2 * q / (2 * (2 - ε) * m))) ≤ lossL ξ K m Q ε q v t l ∧
    (1 ≤ 2 * (ε * q) → -(ε * (K * -Q) * Real.log (1 + 2 * (ε * q))) ≤ lossL ξ K m Q ε q v t l) := by
  obtain ⟨w, rfl⟩ : ∃ w, Q = -w := ⟨-Q, by ring⟩
  have hw : 0 ≤ w := by linarith
  have hwm : w ≤ m := by linarith [C.neg_Q_le]
  have h1 := loss_neg_sharp (r := m * v) (a := ξ * q) (c := 1 + ξ - ξ * q) (w := w)
    (mul_pos hm C.v_pos) (mul_nonneg C.ξ_nonneg C.q_pos.le) (C.c1_nonneg_of_ge hq)
    (C.c1_le_of_ge hq) hw hε0 hε1
    (mul_le_mul hwm C.ξq_le (mul_nonneg C.ξ_nonneg C.q_pos.le) hm.le) l
  -- the first contribution has the right sign
  have h2 : 0 ≤ ε * w * -(ξ * (q - 1) - (1 + ξ) * t) := by
    refine mul_nonneg (mul_nonneg hε0 hw) ?_
    have e1 := one_sub_le_log C.q_pos C.eq_v C.eq_t
    have e2 := mul_le_mul_of_nonneg_right C.ξq_le (by linarith [v_le_one hq C.eq_v] : 0 ≤ 1 - v)
    have e3 : ξ * q * (1 - v) = ξ * (q - 1) := by linear_combination -ξ * C.eq_v
    have e4 := mul_nonneg C.ξ_nonneg (by linarith [v_le_one hq C.eq_v] : 0 ≤ t)
    have e5 := mul_le_mul_of_nonneg_right (v_le_one hq C.eq_v)
      (by linarith [v_le_one hq C.eq_v] : 0 ≤ 1 - v)
    linarith
  have h3 := mul_nonneg C.K_pos.le h2
  have h4 := mul_le_mul_of_nonneg_left h1.1 C.K_pos.le
  have e1 : (ε * w) ^ 2 / (2 * (2 - ε) * (m * v)) = ε ^ 2 * (-w) ^ 2 * q / (2 * (2 - ε) * m) := by
    have : 0 < 2 - ε := by linarith
    have hv := C.v_pos
    rw [eq_inv_of_mul_eq_one_left C.eq_v]
    field_simp
  rw [e1] at h4
  unfold lossL
  refine ⟨by linarith, fun hεq => ?_⟩
  have h5 := h1.2 q C.q_pos (by rw [mul_assoc, mul_comm v q, C.eq_v, mul_one]; exact hwm) hεq
  have h6 := mul_le_mul_of_nonneg_left h5 C.K_pos.le
  linarith

end Cell

end SIRS.Unified.Unordered.Double
