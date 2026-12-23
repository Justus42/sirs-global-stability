module

public import SIRS.Unordered.DoubleScalar

@[expose] public section

/-!
# The numbers of one city under condition (Z), and the part of the loss without `z`

`Cell` collects the rescaled numbers of a city in which `μS + ν - τ ν = k q₁` with `1 < k ≤ 2`, at a point
of the region that the solution does not leave. `F` is the part of the loss that stays when the ratio
`q₁ / q₂` and `q₁ q₂ / (γ δ)` are replaced by zero.
-/

open Set

namespace SIRS.Unified.Unordered.Double

structure Cell (k g gx y κ ω M N Y α c ξ K q v t m Q : ℝ) : Prop where
  k_gt : 1 < k
  k_le : k ≤ 2
  g_nonneg : 0 ≤ g
  gx_pos : 0 < gx
  y_pos : 0 < y
  y_le : y ≤ 1
  eq_Y : Y = 1 + g
  eq_y : Y = y + gx
  eq_κ : κ = (k - 1) * gx
  eq_M : M = 1 + ω
  eq_N : N = Y + ω
  eq_α : α * (y + k * gx) = k * gx
  eq_c : c * κ = α
  eq_ξ : ξ * N = g
  eq_K : K * N = M
  q_pos : 0 < q
  eq_v : q * v = 1
  eq_t : t = Real.log q
  eq_m : m = N - g * q ^ 2
  eq_Q : Q = ω + κ * (q ^ 2 - 1)
  lower : -((k - 1) * y) ≤ k * ω
  upper : ω ≤ κ
  x_le : gx * q ^ 2 ≤ N

variable {k g gx y κ ω M N Y α c ξ K q v t m Q : ℝ}

namespace Cell

variable (C : Cell k g gx y κ ω M N Y α c ξ K q v t m Q)
include C

theorem κ_pos : 0 < κ := by rw [C.eq_κ]; exact mul_pos (by linarith [C.k_gt]) C.gx_pos
theorem κ_le : κ ≤ gx := by rw [C.eq_κ]; nlinarith [C.k_le, C.gx_pos]
theorem two_κ_le : 2 * κ ≤ k * gx := by rw [C.eq_κ]; nlinarith [C.k_le, C.gx_pos]
theorem kgx : k * gx = κ + gx := by rw [C.eq_κ]; ring
theorem one_le_Y : 1 ≤ Y := by linarith [C.eq_Y, C.g_nonneg]
theorem gx_le_Y : gx ≤ Y := by linarith [C.eq_y, C.y_pos]
theorem g_le_gx : g ≤ gx := by linarith [C.eq_y, C.eq_Y, C.y_le]
theorem b_pos : 0 < y + k * gx := by nlinarith [C.y_pos, C.k_gt, C.gx_pos]
theorem b_le : y + k * gx ≤ k * N := by
  rw [C.eq_N, C.eq_y]; linarith [C.lower]
theorem N_ge : gx ≤ N := by
  have := C.b_le
  have h : k * gx ≤ k * N := by linarith [C.y_pos]
  exact le_of_mul_le_mul_left h (by linarith [C.k_gt])
theorem N_pos : 0 < N := C.gx_pos.trans_le C.N_ge
theorem κ_le_N : κ ≤ N := C.κ_le.trans C.N_ge
theorem two_ω : -y ≤ 2 * ω := by
  have h1 := C.lower
  have h2 : 0 ≤ (2 - k) * y := mul_nonneg (by linarith [C.k_le]) C.y_pos.le
  have h3 : k * -y ≤ k * (2 * ω) := by linarith
  exact le_of_mul_le_mul_left h3 (by linarith [C.k_gt])
theorem half_le_M : 1 / 2 ≤ M := by linarith [C.two_ω, C.y_le, C.eq_M]
theorem M_pos : 0 < M := by linarith [C.half_le_M]
theorem M_le_N : M ≤ N := by linarith [C.eq_M, C.eq_N, C.one_le_Y]
theorem N_eq : N = M + g := by linarith [C.eq_M, C.eq_N, C.eq_Y]
theorem K_pos : 0 < K := pos_of_mul_pos_left (by rw [C.eq_K]; exact C.M_pos) C.N_pos.le
theorem K_le : K ≤ 1 := by
  have := C.eq_K; have := C.M_le_N
  exact le_of_mul_le_mul_right (by linarith) C.N_pos
theorem ξ_nonneg : 0 ≤ ξ := by
  by_contra h
  have := mul_neg_of_neg_of_pos (not_le.1 h) C.N_pos
  linarith [C.eq_ξ, C.g_nonneg]
theorem K_eq : K = 1 - ξ := by
  have h : K * N = (1 - ξ) * N := by linarith [C.eq_K, C.eq_ξ, C.N_eq]
  exact mul_right_cancel₀ C.N_pos.ne' h
theorem ξ_le : ξ ≤ 1 := by linarith [C.K_eq, C.K_pos]
theorem v_pos : 0 < v := Double.v_pos C.q_pos C.eq_v
theorem v2 : v ^ 2 * q ^ 2 = 1 := by linear_combination (q * v + 1) * C.eq_v
theorem c_pos : 0 < c := by
  refine pos_of_mul_pos_left (b := κ) ?_ C.κ_pos.le
  rw [C.eq_c]
  refine pos_of_mul_pos_left (b := y + k * gx) ?_ C.b_pos.le
  rw [C.eq_α]
  exact mul_pos (by linarith [C.k_gt]) C.gx_pos
theorem c_eq : c * ((k - 1) * (y + k * gx)) = k := by
  have h : c * ((k - 1) * (y + k * gx)) * gx = k * gx := by
    linear_combination C.eq_α + (y + k * gx) * C.eq_c - c * (y + k * gx) * C.eq_κ
  exact mul_right_cancel₀ C.gx_pos.ne' h
theorem two_le_cb : 2 ≤ c * (y + k * gx) := by
  have h1 := C.c_eq
  have h2 : (k - 1) * 2 ≤ (k - 1) * (c * (y + k * gx)) := by linarith [C.k_le]
  exact le_of_mul_le_mul_left h2 (by linarith [C.k_gt])
theorem one_le_cN : 1 ≤ c * N := by
  have h1 := mul_le_mul_of_nonneg_left C.b_le C.c_pos.le
  have h2 := C.two_le_cb
  have h3 : k * (c * N) ≤ 2 * (c * N) :=
    mul_le_mul_of_nonneg_right C.k_le (mul_pos C.c_pos C.N_pos).le
  linarith
theorem one_le_cY : 1 ≤ c * Y := by
  have h1 : y + k * gx ≤ 2 * Y := by
    rw [C.eq_y]; nlinarith [C.y_pos, C.gx_pos, C.k_le]
  have h2 := mul_le_mul_of_nonneg_left h1 C.c_pos.le
  linarith [C.two_le_cb]
theorem α_pos : 0 < α := by rw [← C.eq_c]; exact mul_pos C.c_pos C.κ_pos
theorem one_sub_α : (1 - α) * (y + k * gx) = y := by linarith [C.eq_α]
theorem α_le : α ≤ 1 := by
  have h : 0 < (1 - α) * (y + k * gx) := by rw [C.one_sub_α]; exact C.y_pos
  linarith [pos_of_mul_pos_left h C.b_pos.le]
theorem gx_le_α : gx ≤ α * Y := by
  have h1 : gx * (y + k * gx) ≤ α * Y * (y + k * gx) := by
    rw [mul_right_comm, C.eq_α, C.eq_y]
    nlinarith [mul_pos C.gx_pos C.y_pos, C.k_gt]
  exact le_of_mul_le_mul_right h1 C.b_pos
theorem g_mul_le : g * q ^ 2 ≤ N :=
  (mul_le_mul_of_nonneg_right C.g_le_gx (sq_nonneg q)).trans C.x_le
theorem κ_mul_le : κ * q ^ 2 ≤ N :=
  (mul_le_mul_of_nonneg_right C.κ_le (sq_nonneg q)).trans C.x_le
theorem m_nonneg : 0 ≤ m := by linarith [C.eq_m, C.g_mul_le]
theorem m_eq : m = N * (1 - ξ * q ^ 2) := by rw [C.eq_m, ← C.eq_ξ]; ring
theorem ξ_mul_le : ξ * q ^ 2 ≤ 1 := by
  have h := C.m_nonneg
  rw [C.m_eq] at h
  linarith [nonneg_of_mul_nonneg_right h C.N_pos]
theorem ξq_le : ξ * q ≤ v := by
  have h := mul_le_mul_of_nonneg_right C.ξ_mul_le C.v_pos.le
  have h2 : ξ * q ^ 2 * v = ξ * q := by linear_combination ξ * q * C.eq_v
  linarith
theorem Q_le : Q ≤ N := by
  have h1 : (k - 1) * (gx * q ^ 2) ≤ (k - 1) * N :=
    mul_le_mul_of_nonneg_left C.x_le (by linarith [C.k_gt])
  have h2 : (k - 1) * N ≤ 1 * N := mul_le_mul_of_nonneg_right (by linarith [C.k_le]) C.N_pos.le
  have h3 : κ * q ^ 2 = (k - 1) * (gx * q ^ 2) := by rw [C.eq_κ]; ring
  linarith [C.eq_Q, C.upper]
theorem neg_Q_le : -Q ≤ m := by
  have h1 : 0 ≤ (2 - k) * (N - gx * q ^ 2) :=
    mul_nonneg (by linarith [C.k_le]) (by linarith [C.x_le])
  have h2 : (gx - g) * q ^ 2 ≥ 0 := mul_nonneg (by linarith [C.g_le_gx]) (sq_nonneg q)
  have h3 : Q + (k - 1) * (N - gx * q ^ 2) = (k - 1) * y + k * ω := by
    rw [C.eq_Q, C.eq_κ, C.eq_N, C.eq_y]; ring
  linarith [C.lower, C.eq_m]
theorem KM_le : K ≤ c * M := by
  have h := mul_le_mul_of_nonneg_left C.one_le_cN C.K_pos.le
  have h2 : K * (c * N) = c * M := by rw [← C.eq_K]; ring
  linarith
/-- `K κ (p - 1) ≤ M (1 - 1 / p)` for `q ≥ 1`. -/
theorem Kκ_le (hq : 1 ≤ q) : K * (κ * (q ^ 2 - 1)) ≤ M * (1 - v ^ 2) := by
  have h1 : 0 ≤ 1 - v ^ 2 := by
    nlinarith [v_le_one hq C.eq_v, C.v_pos]
  have h2 := mul_le_mul_of_nonneg_right C.κ_mul_le (mul_nonneg C.K_pos.le h1)
  have h3 : κ * q ^ 2 * (K * (1 - v ^ 2)) = K * (κ * (q ^ 2 - 1)) := by
    linear_combination -(K * κ) * C.v2
  have h4 : N * (K * (1 - v ^ 2)) = M * (1 - v ^ 2) := by rw [← C.eq_K]; ring
  linarith

/-- For large ratios `p` the value `m` is small only if `g (p - 1)` is large. -/
theorem g_ge {β : ℝ} (h : m ≤ β * M) : (1 - β) * M ≤ g * (q ^ 2 - 1) := by
  linarith [C.eq_m, C.N_eq]

/-- `a κ (p - 1) ^ 2 ≤ 2 N κ h p` and the same with `gx`. -/
theorem sq_le_NH (hq : 1 ≤ q) {a : ℝ} (ha : 0 ≤ a) (h : a * q ^ 2 ≤ N) :
    a * (q ^ 2 - 1) ^ 2 ≤ 2 * N * (q ^ 2 - 1 - 2 * t) := by
  have h0 : 0 ≤ q ^ 2 - 1 - 2 * t := (sq_nonneg _).trans (sq_le_H' C.q_pos C.eq_t)
  have h1 := mul_le_mul_of_nonneg_left (H'_ge hq C.eq_t) ha
  have h2 := mul_le_mul_of_nonneg_right h h0
  linarith

end Cell

/-! ### The part without `z` -/

/-- The loss for `q₁ / q₂ = 0`, without the term in `z`. -/
noncomputable def lossF (g gx ω α c K q v t : ℝ) : ℝ :=
  2 * (v - 1 + t) + 2 * ω * (v - 1) + K * g * (q - 1) ^ 2 + (gx - g) * (q ^ 2 - 1 - 2 * t)
    + α * ω * (q ^ 2 - 1) + c * ω ^ 2

namespace Cell

variable (C : Cell k g gx y κ ω M N Y α c ξ K q v t m Q)
include C

theorem h_nonneg : 0 ≤ v - 1 + t := by linarith [one_sub_le_log C.q_pos C.eq_v C.eq_t]
theorem H'_nonneg : 0 ≤ q ^ 2 - 1 - 2 * t := (sq_nonneg _).trans (sq_le_H' C.q_pos C.eq_t)
theorem H_nonneg : 0 ≤ v ^ 2 - 1 + 2 * t := by linarith [C.h_nonneg, sq_nonneg (v - 1)]

theorem F_ge : 2 * (v - 1 + t) + 2 * ω * (v - 1) + α * ω * (q ^ 2 - 1) + c * ω ^ 2
    ≤ lossF g gx ω α c K q v t := by
  have h1 : 0 ≤ K * g * (q - 1) ^ 2 := mul_nonneg (mul_nonneg C.K_pos.le C.g_nonneg) (sq_nonneg _)
  have h2 : 0 ≤ (gx - g) * (q ^ 2 - 1 - 2 * t) :=
    mul_nonneg (by linarith [C.g_le_gx]) C.H'_nonneg
  unfold lossF
  linarith

theorem F_of_nonneg_le (hω : 0 ≤ ω) (hq : q ≤ 1) : c * ω ^ 2 ≤ lossF g gx ω α c K q v t := by
  have h1 := C.F_ge
  have h2 := C.h_nonneg
  have hv := one_le_v C.q_pos hq C.eq_v
  have h3 : 1 - q ^ 2 ≤ 2 * (v - 1) := by nlinarith [sq_nonneg (v - 1), C.eq_v, sq_nonneg (q - 1)]
  have h4 : α * (1 - q ^ 2) ≤ 2 * (v - 1) :=
    (mul_le_of_le_one_left (by nlinarith [C.q_pos]) C.α_le).trans h3
  have h5 := mul_le_mul_of_nonneg_left h4 hω
  linarith

theorem F_of_nonneg_ge (hω : 0 ≤ ω) (hq : 1 ≤ q) : 0 ≤ lossF g gx ω α c K q v t := by
  have h1 := C.F_ge
  have hv := v_le_one hq C.eq_v
  have hv0 := C.v_pos
  have h2 := one_sub_le_log C.q_pos C.eq_v C.eq_t
  -- `h v ≥ (1 - v) ^ 2 / 2`
  have h3 : (1 - v) ^ 2 / 2 ≤ v - 1 + t := by
    have := log_lower_two hq C.eq_v
    rw [← C.eq_t] at this; linarith
  have h4 : 2 * (1 - v) ≤ q ^ 2 - 1 := by nlinarith [C.eq_v, sq_nonneg (q - 1)]
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg C.α_pos.le hω)
  have hα : 0 ≤ 1 - α := by linarith [C.α_le]
  have h6 : (1 - α) ^ 2 ≤ c / 2 := by
    have e1 : (1 - α) * ((1 - α) * (y + k * gx)) ≤ 1 := by
      rw [C.one_sub_α]; nlinarith [C.y_pos, C.y_le, C.α_pos]
    have e2 := C.two_le_cb
    exact le_of_mul_le_mul_right (by linarith) C.b_pos
  have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ω)
  nlinarith [sq_nonneg ((1 - α) * ω - (1 - v)), sq_nonneg (1 - v)]

theorem F_of_nonpos_ge (hω : ω ≤ 0) (hq : 1 ≤ q) : c * ω ^ 2 ≤ lossF g gx ω α c K q v t := by
  have h1 := C.F_ge
  have hv := v_le_one hq C.eq_v
  have hv0 := C.v_pos
  have h2 : (1 - v) ^ 2 ≤ 2 * (v - 1 + t) := by
    have := log_lower_two hq C.eq_v
    rw [← C.eq_t] at this; linarith
  have h3 : α * (q ^ 2 + 1) ≤ 2 := by
    have e1 : gx * (q ^ 2 - 1) ≤ y := by
      have := C.x_le; rw [C.eq_N, C.eq_y] at this; linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [C.k_gt] : 0 ≤ k)
    have e3 : k * y ≤ 2 * y := mul_le_mul_of_nonneg_right C.k_le C.y_pos.le
    have e4 : α * (q ^ 2 + 1) * (y + k * gx) ≤ 2 * (y + k * gx) := by
      rw [mul_right_comm, C.eq_α]; linarith
    exact le_of_mul_le_mul_right e4 C.b_pos
  -- `α (p - 1) ≤ 2 (p - 1) / (p + 1) ≤ 2 (1 - v) + (1 - v) ^ 2`
  have h4 : α * (q ^ 2 - 1) ≤ 2 * (1 - v) + (1 - v) ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_right h3 (by nlinarith : 0 ≤ q ^ 2 - 1)
    have e2 : 2 * (q ^ 2 - 1) ≤ (2 * (1 - v) + (1 - v) ^ 2) * (q ^ 2 + 1) := by
      have e3 : (2 * (1 - v) + (1 - v) ^ 2) * (q ^ 2 + 1) - 2 * (q ^ 2 - 1)
          = (1 - v) ^ 2 * ((q - 1) ^ 2) := by
        linear_combination (2 * v - 2 * q - 4) * C.eq_v
      nlinarith [mul_nonneg (sq_nonneg (1 - v)) (sq_nonneg (q - 1))]
    have e4 : 0 < q ^ 2 + 1 := by positivity
    exact le_of_mul_le_mul_right (by linarith) e4
  have h5 := mul_le_mul_of_nonneg_left h4 (neg_nonneg.2 hω)
  have h6 : -ω ≤ 1 := by linarith [C.half_le_M, C.eq_M]
  have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (1 - v))
  linarith

theorem F_of_nonpos_le (hω : ω ≤ 0) (hq : q ≤ 1) : 0 ≤ lossF g gx ω α c K q v t := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, ω = -ψ := ⟨-ω, by ring⟩
  have hψ : 0 ≤ ψ := by linarith
  have hv := one_le_v C.q_pos hq C.eq_v
  have hα : 0 ≤ 1 - α := by linarith [C.α_le]
  have hψy : 2 * ψ ≤ y := by linarith [C.two_ω]
  have hψ1 : 2 * ψ ≤ 1 := hψy.trans C.y_le
  -- the auxiliary bound `α ψ ≤ K g + (1 - y)`
  have h1 : α * ψ ≤ K * g + (gx - g) := by
    have e1 : k * ψ ≤ y := by
      have := C.lower
      have e : (k - 1) * y ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith [C.k_le]) C.y_pos.le
      linarith
    have e2 : α * (ψ + gx) ≤ gx := by
      have e3 : k * (α * (ψ + gx)) ≤ k * gx := by
        have := mul_le_mul_of_nonneg_left (by linarith : k * ψ + k * gx ≤ y + k * gx) C.α_pos.le
        linarith [C.eq_α]
      exact le_of_mul_le_mul_left e3 (by linarith [C.k_gt])
    have e3 : ψ * g ≤ K * g * (ψ + g) := by
      have e4 : K * (M + g) = M := by rw [← C.N_eq, C.eq_K]
      have e5 : ψ ≤ M := by linarith [C.half_le_M]
      have e6 : ψ ≤ K * (ψ + g) := by
        have : K * (M - ψ) ≤ 1 * (M - ψ) := mul_le_mul_of_nonneg_right C.K_le (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right e6 C.g_nonneg
      linarith
    have hd : 0 ≤ gx - g := by linarith [C.g_le_gx]
    have hKg : 0 ≤ K * g := mul_nonneg C.K_pos.le C.g_nonneg
    have e7 := mul_le_mul_of_nonneg_right e2 hψ
    have e8 : gx * ψ ≤ (K * g + (gx - g)) * (ψ + gx) := by
      have := mul_nonneg hKg hd
      nlinarith [mul_nonneg hd hd, mul_nonneg hd C.g_nonneg]
    exact le_of_mul_le_mul_right (by linarith) (by linarith [C.gx_pos] : 0 < ψ + gx)
  have h2 : (K * g + (gx - g)) * (1 - q) ^ 2
      ≤ K * g * (q - 1) ^ 2 + (gx - g) * (q ^ 2 - 1 - 2 * t) := by
    have := mul_le_mul_of_nonneg_left (sq_le_H' C.q_pos C.eq_t) (by linarith [C.g_le_gx] : 0 ≤ gx - g)
    linarith
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (1 - q))
  -- it remains to show `0 ≤ 2 h v - 2 ψ (v - 1) + 2 α ψ (1 - q) + c ψ ^ 2`
  have h4 : 2 * (1 - α) ≤ c := by
    have := C.two_le_cb; have := C.one_sub_α
    exact le_of_mul_le_mul_right (by linarith [C.y_le]) C.b_pos
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ψ)
  have hh := h_ge_of_le C.q_pos hq C.eq_v C.eq_t
  have h6 : 0 ≤ α * ((v - 1 + t) - ψ * ((v - 1) ^ 2 * q)) := by
    refine mul_nonneg C.α_pos.le ?_
    have := mul_le_mul_of_nonneg_right hψ1 (mul_nonneg (sq_nonneg (v - 1)) C.q_pos.le)
    linarith
  have h7 : 0 ≤ (1 - α) * ((v - 1 + t) + ψ ^ 2 - ψ * (v - 1)) := by
    refine mul_nonneg hα ?_
    rcases le_total v 2 with h | h
    · have e1 : 1 / 2 ≤ q := by nlinarith [C.eq_v, C.q_pos]
      nlinarith [sq_nonneg ((v - 1) / 2 - ψ), mul_le_mul_of_nonneg_left e1 (sq_nonneg (v - 1))]
    · have e1 : -t ≤ Real.log 2 + (v / 2 - 1) := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < v / 2)
        rw [Real.log_div (by linarith) two_ne_zero, eq_inv_of_mul_eq_one_right C.eq_v, Real.log_inv,
          ← C.eq_t, ← eq_inv_of_mul_eq_one_right C.eq_v] at this
        linarith
      have e2 := Real.log_two_lt_d9
      have e3 : 0 ≤ (1 / 2 - ψ) * (v - 1 - (1 / 2 + ψ)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
  have h8 : 1 - q = (v - 1) * q := by linear_combination -C.eq_v
  have h9 : (v - 1) - (1 - q) = (v - 1) ^ 2 * q := by linear_combination (2 - v) * C.eq_v
  have h10 : α * ψ * ((v - 1) - (1 - q)) = α * ψ * ((v - 1) ^ 2 * q) := by rw [h9]
  unfold lossF
  linarith

end Cell

end SIRS.Unified.Unordered.Double
