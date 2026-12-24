module

public import SIRS.FatalNetwork.Counterexample.FastSlow
public import SIRS.Unordered.Counterexample.Difference

/-!
# Two solutions: the difference of the fast variables

If the slow variables of two solutions differ by at most `Δ`, the fast ones (multiplied by `K`) differ by at
most a constant times `Q * Δ`, where `Q s = S * (1 - s) + 1` and `S = √K`. At the start the bound is of size
`S * Δ`, at the end it is of size `Δ`. This gain of a factor `S` makes the fast part of the return map a
contraction.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (m c small mul_bd first_exit K_ge small_diff close_up wall_aux wall
  hasDerivWithinAt_wall)

/-- Size of the box for the differences, in units of `Q * Δ`. -/
def diffSize : Fin 3 → ℝ := ![2000, 2500, 2]

/-- Two states are close: slow variables up to `Δ`, fast ones up to a constant times `Q * Δ`. -/
structure Close {ι : Type*} (Q Δ : ℝ) (x y : Pt ι) : Prop where
  v : ∀ i, |x.v i - y.v i| ≤ Δ
  P : ∀ i, |x.P i - y.P i| ≤ Δ
  Y : ∀ i, |x.Y i - y.Y i| ≤ 2000 * (Q * Δ)
  G : ∀ i, |x.G i - y.G i| ≤ 2500 * (Q * Δ)
  Z : ∀ i, |x.Z i - y.Z i| ≤ 2 * (Q * Δ)

variable {ι : Type*} {K S Q Δ : ℝ} {pr : ι → ι} {x y : Pt ι}

/-- `Q * Δ / (K - 1)` is negligible. -/
theorem small_diff' (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (hΔ : 0 ≤ Δ) (hQ' : Q ≤ 2 * S) {a : ℝ}
    (ha : |a| ≤ 10 ^ 7 * (Q * Δ)) : |a / (K - 1)| ≤ Δ / 10 ^ 6 := by
  have h1 : 2 ≤ K := by linarith [K_ge hS hK, show (2 : ℝ) < 10 ^ 32 by norm_num]
  have h2 := small_diff hS hK hΔ hQ' (a := a * 2) (by
    have := (abs_nonneg a).trans ha
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  refine le_trans ?_ h2
  rw [abs_div, abs_div, abs_mul, abs_of_pos (a := K - 1) (by linarith), abs_of_pos (a := K) (by linarith),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [abs_nonneg a]

/-- `Q * Δ / (K * (K - 1))` is negligible. -/
theorem small_diff'' (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (hΔ : 0 ≤ Δ) (hQ' : Q ≤ 2 * S) {a : ℝ}
    (ha : |a| ≤ 10 ^ 7 * (Q * Δ)) : |a / (K * (K - 1))| ≤ Δ / 10 ^ 6 := by
  have h : (1 : ℝ) ≤ K := by linarith [K_ge hS hK, show (1 : ℝ) < 10 ^ 32 by norm_num]
  rw [mul_comm, ← div_div, abs_div, abs_of_pos (a := K) (by linarith)]
  exact (div_le_self (abs_nonneg _) h).trans (small_diff' hS hK hΔ hQ' ha)

/-- Everything that is assumed when two states are compared. -/
structure Compare (K S Q Δ : ℝ) (pr : ι → ι) (x y : Pt ι) : Prop extends Close Q Δ x y where
  hS : 10 ^ 16 ≤ S
  hK : K = S ^ 2
  hΔ : 0 < Δ
  hQ : 1 ≤ Q
  hQ' : Q ≤ 2 * S
  hx : x.Slow K pr
  hy : y.Slow K pr
  hxf : x.Fast
  hyf : y.Fast

namespace Compare

theorem symm (h : Compare K S Q Δ pr x y) : Compare K S Q Δ pr y x where
  v i := abs_sub_comm (x.v i) _ ▸ h.v i
  P i := abs_sub_comm (x.P i) _ ▸ h.P i
  Y i := abs_sub_comm (x.Y i) _ ▸ h.Y i
  G i := abs_sub_comm (x.G i) _ ▸ h.G i
  Z i := abs_sub_comm (x.Z i) _ ▸ h.Z i
  hS := h.hS
  hK := h.hK
  hΔ := h.hΔ
  hQ := h.hQ
  hQ' := h.hQ'
  hx := h.hy
  hy := h.hx
  hxf := h.hyf
  hyf := h.hxf

variable (h : Compare K S Q Δ pr x y)
include h

theorem QΔ_pos : 0 < Q * Δ := mul_pos (by linarith [h.hQ]) h.hΔ

theorem le_QΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ

theorem dPv (i : ι) : |x.P i * x.v i - y.P i * y.v i| ≤ 27 / 10 * Δ := by
  have h1 := mul_bd (a := x.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith [h.hx.P_ge i], h.hx.P_le i⟩) (h.v i)
  have h2 := mul_bd (h.P i) (b := y.v i) (B := 16 / 10) (abs_le.2 ⟨by linarith [h.hy.v_ge i], h.hy.v_le i⟩)
  rw [show x.P i * x.v i - y.P i * y.v i = x.P i * (x.v i - y.v i) + (x.P i - y.P i) * y.v i by ring]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dV (i : ι) : |x.V K i - y.V K i| ≤ 28 / 10 * Δ := by
  have h0 := h.QΔ_pos; have := h.hΔ
  have h1 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.G i).trans (by linarith)))
  have h2 := abs_le.1 (h.dPv i)
  rw [sub_div] at h1
  unfold Pt.V; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dφ (i : ι) : |x.φ K pr i - y.φ K pr i| ≤ 28 / 10 * Δ := h.dV (pr i)

theorem dq (i : ι) : |x.q i - y.q i| ≤ 1050 * Δ := by
  have hK' := K_ge h.hS h.hK
  have h0 := h.QΔ_pos; have := h.hΔ
  have h1 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.Y i).trans (by linarith)))
  have h2 := abs_le.1 (h.v i)
  have h3 := Pt.q_bd hK' h.hy h.hyf i
  have h4 := mul_bd (a := y.q i) (A := 24) (abs_le.2 ⟨by linarith, h3.2⟩) (h.dφ i)
  have h5 := Pt.φ_bd (pr := pr) hK' h.hx.toRange h.hxf i
  rw [sub_div] at h1
  have h6 : x.φ K pr i * (x.q i - y.q i) =
      x.Y i / K - y.Y i / K + (x.v i - y.v i) - y.q i * (x.φ K pr i - y.φ K pr i) := by
    linear_combination h.hx.rel i - h.hy.rel i
  refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra hc <;> nlinarith

theorem dE (i : ι) : |x.E i - y.E i| ≤ 1051 * Δ := by
  have h1 := abs_le.1 (h.dq i); have h2 := abs_le.1 (h.v i)
  unfold Pt.E; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dζ (i : ι) : |x.ζ K i - y.ζ K i - (x.v i - y.v i)| ≤ 1051 * Δ / K := by
  have hK := K_ge h.hS h.hK
  have h0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  rw [show x.ζ K i - y.ζ K i - (x.v i - y.v i) = (x.E i - y.E i) / K by unfold Pt.ζ; ring, abs_div, abs_of_pos h0]
  exact div_le_div_of_nonneg_right (h.dE i) h0.le

theorem dζ' (i : ι) : |x.ζ K i - y.ζ K i| ≤ 1001 / 1000 * Δ := by
  have h1 := abs_le.1 (h.dζ i); have h2 := abs_le.1 (h.v i); have h3 := h.le_QΔ; have := h.hΔ
  have h4 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' (a := 1051 * Δ)
    (by rw [abs_of_pos (by linarith)]; linarith))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dW (i : ι) : |x.W K pr i - y.W K pr i - (x.Y i - y.Y i)| ≤ Δ / 10 ^ 6 := by
  have h3 := h.le_QΔ; have := h.hΔ
  have hφ := Pt.φ_bd (pr := pr) (K_ge h.hS h.hK) h.hx.toRange h.hxf i
  have h1 := mul_bd (a := x.φ K pr i) (abs_le.2 ⟨by linarith, hφ.2⟩) (h.Z i)
  have h2 := mul_bd (h.dφ i) (h.hyf.Z i)
  have h4 := small_diff' h.hS h.hK h.hΔ.le h.hQ'
    (a := x.φ K pr i * (x.Z i - y.Z i) + (x.φ K pr i - y.φ K pr i) * y.Z i) (abs_le.2 ⟨by linarith, by linarith⟩)
  rwa [show x.W K pr i - y.W K pr i - (x.Y i - y.Y i) =
    -((x.φ K pr i * (x.Z i - y.Z i) + (x.φ K pr i - y.φ K pr i) * y.Z i) / (K - 1)) by unfold Pt.W; ring, abs_neg]

theorem dfP (i : ι) : |x.fP K i - y.fP K i| ≤ 9 / 1000 * Δ := by
  have h3 := h.le_QΔ; have := h.hΔ
  have h1 := abs_le.1 (h.dPv i)
  have h6 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.P i).trans (by linarith)))
  have h7 : x.fP K i - y.fP K i = -c * (x.P i * x.v i - y.P i * y.v i) - (x.P i - y.P i) / K := by
    unfold Pt.fP; ring
  rw [h7]; unfold c; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The difference of `H` is that of `m (1 - q) - Y`, up to almost nothing. -/
theorem dH (i : ι) : |x.H K pr i - y.H K pr i - (-m * (x.q i - y.q i) - (x.Y i - y.Y i))| ≤ Δ / 10 ^ 5 := by
  have h3 := h.le_QΔ; have := h.hΔ
  have h1 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.Z i).trans (by linarith)))
  have h2 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.dζ' i).trans (by linarith)))
  have h4 := abs_le.1 (h.dW i); have h5 := abs_le.1 (h.Y i)
  have h6 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' (a := x.W K pr i - y.W K pr i)
    (abs_le.2 ⟨by linarith, by linarith⟩))
  have e : x.H K pr i - y.H K pr i - (-m * (x.q i - y.q i) - (x.Y i - y.Y i)) =
      -m * ((x.Z i - y.Z i) / K) - (x.ζ K i - y.ζ K i) / K - (x.W K pr i - y.W K pr i - (x.Y i - y.Y i)) +
        (x.W K pr i - y.W K pr i) / K := by unfold Pt.H Pt.u; ring
  rw [e]; unfold m; exact abs_le.2 ⟨by linarith, by linarith⟩

variable {τ τ' : ℝ} (hτ : 9 / 10 ≤ τ) (hττ : |τ - τ'| ≤ Δ)
include hτ hττ

theorem wall_Y (i : ι) (hY : x.Y i - y.Y i = 2000 * (Q * Δ)) :
    τ * (K * x.bY K pr i) - τ' * (K * y.bY K pr i) < -(2000 * (S * Δ)) := by
  have hK' := K_ge h.hS h.hK
  have k0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  have h0 := h.QΔ_pos; have hΔ := h.hΔ; have hQΔ := h.le_QΔ
  have hφ := Pt.φ_bd (pr := pr) hK' h.hx.toRange h.hxf i; have hφ' := Pt.φ_bd (pr := pr) hK' h.hy.toRange h.hyf i
  have h1 := abs_le.1 (h.dH i); have h2 := abs_le.1 (h.dq i)
  have h3 : x.H K pr i - y.H K pr i ≤ -1700 * (Q * Δ) := by rw [hY] at h1; unfold m at h1; linarith
  have h4 : x.φ K pr i * (x.H K pr i - y.H K pr i) ≤ 67 / 1000 * (-1700 * (Q * Δ)) := by nlinarith
  have h5 := mul_bd (h.dφ i) (Pt.H_le hK' h.hy h.hyf i)
  have hin : x.φ K pr i * x.H K pr i - y.φ K pr i * y.H K pr i ≤ -80 * (Q * Δ) := by linarith
  have h6 := abs_le.1 (h.dW i)
  have h7 := mul_bd (h.G (pr i)) (b := x.q i) (B := 24)
    (abs_le.2 ⟨by linarith [(Pt.q_bd hK' h.hx h.hxf i).1], (Pt.q_bd hK' h.hx h.hxf i).2⟩)
  have h8 := mul_bd (h.hyf.G (pr i)) (h.dq i)
  have h10 : K * (-80 * (Q * Δ)) + 10 ^ 6 * (Q * Δ) ≤ -79 * (K * (Q * Δ)) := by
    have : 0 ≤ (K - 10 ^ 32) * (Q * Δ) := mul_nonneg (by linarith) h0.le
    nlinarith
  have hb : x.bY K pr i - y.bY K pr i ≤ -79 * (K * (Q * Δ)) := by
    have := mul_le_mul_of_nonneg_left hin k0.le
    unfold Pt.bY; linarith
  have hKΔ : K * Δ ≤ K * (Q * Δ) := mul_le_mul_of_nonneg_left hQΔ k0.le
  have hKΔ' : Δ ≤ K * Δ := le_mul_of_one_le_left hΔ.le (by linarith [show (1 : ℝ) < 10 ^ 32 by norm_num])
  have hy : |y.bY K pr i| ≤ 18 * K := by
    have a1 := mul_bd (a := y.φ K pr i) (abs_le.2 ⟨by linarith, hφ'.2⟩) (Pt.H_le hK' h.hy h.hyf i)
    have a2 := mul_bd (a := K) (A := K) (abs_of_pos k0).le (abs_le.2 a1)
    have a3 := abs_le.1 (Pt.lowY hK' h.hy h.hyf i)
    unfold Pt.bY; exact abs_le.2 ⟨by linarith, by linarith⟩
  have h11 := mul_bd hττ hy
  have h12 : τ * (x.bY K pr i - y.bY K pr i) ≤ 9 / 10 * (-79 * (K * (Q * Δ))) := by
    have : 0 ≤ K * (Q * Δ) := by positivity
    nlinarith
  rw [show τ * (K * x.bY K pr i) - τ' * (K * y.bY K pr i) =
    K * (τ * (x.bY K pr i - y.bY K pr i) + (τ - τ') * y.bY K pr i) by ring]
  exact close_up h.hS h.hK h.hΔ (by linarith) (by norm_num)

theorem wall_G (i : ι) (hG : x.G i - y.G i = 2500 * (Q * Δ)) :
    τ * (K * x.bG K pr i) - τ' * (K * y.bG K pr i) < -(2500 * (S * Δ)) := by
  have hK' := K_ge h.hS h.hK
  have hQΔ := h.le_QΔ; have := h.hΔ
  have h1 := abs_le.1 (Pt.restG hK' h.hy h.hyf i); have h2 := abs_le.1 (h.hyf.G i)
  have h3 := mul_bd (h.v i) (Pt.fP_bd hK' h.hx.toRange i)
  have h4 := mul_bd (a := y.v i) (A := 16 / 10) (abs_le.2 ⟨by linarith [h.hy.v_ge i], h.hy.v_le i⟩) (h.dfP i)
  have hY := abs_le.1 (h.Y i); have hW := abs_le.1 (h.dW i)
  have h5 := mul_bd (a := x.P i) (A := 11 / 10) (b := x.W K pr i - y.W K pr i) (B := 2001 * (Q * Δ))
    (abs_le.2 ⟨by linarith [h.hx.P_ge i], h.hx.P_le i⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h6 := mul_bd (h.P i) (Pt.W_le (pr := pr) hK' h.hy.toRange h.hyf i)
  refine wall_aux h.hS h.hK h.hΔ h.hQ hτ hττ (R := 250) ?_ ?_ (by norm_num) (by norm_num)
  · have : x.bG K pr i - y.bG K pr i = -(x.G i - y.G i) - (x.v i - y.v i) * x.fP K i -
        y.v i * (x.fP K i - y.fP K i) - x.P i * (x.W K pr i - y.W K pr i) -
        (x.P i - y.P i) * y.W K pr i := by unfold Pt.bG; ring
    rw [this]; linarith
  · unfold Pt.bG; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem wall_Z (i : ι) (hZ : x.Z i - y.Z i = 2 * (Q * Δ)) :
    τ * (K * x.bZ K pr i) - τ' * (K * y.bZ K pr i) < -(2 * (S * Δ)) := by
  have hK' := K_ge h.hS h.hK
  have k1 : (1 : ℝ) ≤ K := by linarith [show (1 : ℝ) < 10 ^ 32 by norm_num]
  have h0 := h.QΔ_pos; have hQΔ := h.le_QΔ; have hΔ := h.hΔ
  set A : ℝ := K ^ 4 + K ^ 2 - 1 with hA
  have h8 : 1 ≤ K ^ 2 := one_le_pow₀ k1
  have hA4 : K ^ 4 ≤ A := by linarith
  have hA1 : 1 ≤ A := (one_le_pow₀ k1).trans hA4
  have e1 : 10 ^ 32 * K ^ 3 ≤ A := by
    refine le_trans ?_ hA4
    rw [pow_succ K 3, mul_comm]; exact mul_le_mul_of_nonneg_left hK' (by positivity)
  have e2 : K ≤ K ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k1)]
  have e3 : 0 ≤ (K ^ 2 - 1) * (K - 1) := mul_nonneg (by linarith) (by linarith)
  have e4 : (K ^ 2 - 1) * (K - 1) ≤ K ^ 3 := by nlinarith
  -- the differences of the two small parts
  have d1 : |x.v i - x.p K i - (y.v i - y.p K i)| ≤ 1052 * (Q * Δ) := by
    have a1 := abs_le.1 (h.dE i)
    have a2 := abs_le.1 (small_diff'' h.hS h.hK h.hΔ.le h.hQ' ((h.Z i).trans (by linarith)))
    have : x.v i - x.p K i - (y.v i - y.p K i) = -(x.E i - y.E i) + (x.Z i - y.Z i) / (K * (K - 1)) := by
      unfold Pt.E Pt.p; ring
    rw [this]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have d2 : |x.H K pr i - y.H K pr i| ≤ 2300 * (Q * Δ) := by
    have a1 := abs_le.1 (h.dH i); have a2 := abs_le.1 (h.dq i); have a3 := abs_le.1 (h.Y i)
    unfold m at a1; exact abs_le.2 ⟨by linarith, by linarith⟩
  have b1 := mul_bd (a := (K ^ 2 - 1) * (K - 1)) (A := K ^ 3) (abs_le.2 ⟨by linarith, e4⟩) d1
  have b2 := mul_bd (a := K) (A := K ^ 3) (abs_le.2 ⟨by linarith, e2⟩) d2
  have b3 : K ^ 3 * (1052 * (Q * Δ)) + K ^ 3 * (2300 * (Q * Δ)) ≤ 1 / 10 * (A * (Q * Δ)) := by
    have := mul_le_mul_of_nonneg_right e1 h0.le
    have : 0 ≤ K ^ 3 * (Q * Δ) := by positivity
    linarith
  have hb : x.bZ K pr i - y.bZ K pr i ≤ -(19 / 10) * (A * (Q * Δ)) := by
    have : x.bZ K pr i - y.bZ K pr i = -A * (x.Z i - y.Z i) +
        (K ^ 2 - 1) * (K - 1) * (x.v i - x.p K i - (y.v i - y.p K i)) - K * (x.H K pr i - y.H K pr i) := by
      unfold Pt.bZ; ring
    rw [this, hZ]; linarith
  have hy : |y.bZ K pr i| ≤ 11 / 10 * A := by
    have a1 := abs_le.1 (Pt.restZ hK' h.hy h.hyf i)
    have a2 := mul_bd (a := A) (A := A) (abs_of_pos (by linarith)).le (h.hyf.Z i)
    rw [← hA] at a1
    unfold Pt.bZ; exact abs_le.2 ⟨by linarith, by linarith⟩
  have h11 := mul_bd hττ hy
  have h12 : τ * (x.bZ K pr i - y.bZ K pr i) ≤ 9 / 10 * (-(19 / 10) * (A * (Q * Δ))) := by
    have : 0 ≤ A * (Q * Δ) := by positivity
    nlinarith
  have h13 : A * Δ ≤ A * (Q * Δ) := mul_le_mul_of_nonneg_left hQΔ (by linarith)
  have h14 : Δ ≤ A * Δ := le_mul_of_one_le_left hΔ.le hA1
  have h15 : 2 * Δ ≤ K * Δ := mul_le_mul_of_nonneg_right (by linarith [show (2 : ℝ) < 10 ^ 32 by norm_num]) hΔ.le
  have h16 : K * Δ ≤ A * Δ := mul_le_mul_of_nonneg_right (by nlinarith) hΔ.le
  rw [show τ * (K * x.bZ K pr i) - τ' * (K * y.bZ K pr i) =
    K * (τ * (x.bZ K pr i - y.bZ K pr i) + (τ - τ') * y.bZ K pr i) by ring]
  exact close_up h.hS h.hK h.hΔ (by linarith) (by norm_num)

end Compare

theorem close_iff {ι : Type*} {Q Δ : ℝ} {x y : Pt ι} : Close Q Δ x y ↔
    (∀ i, |x.v i - y.v i| ≤ Δ) ∧ (∀ i, |x.P i - y.P i| ≤ Δ) ∧
      ∀ k, |x.fast k - y.fast k| ≤ diffSize k.2 * (Q * Δ) := by
  refine ⟨fun h => ⟨h.v, h.P, ?_⟩, fun h => ⟨h.1, h.2.1, fun i => h.2.2 (i, 0), fun i => h.2.2 (i, 1),
    fun i => h.2.2 (i, 2)⟩⟩
  rintro ⟨i, k⟩; fin_cases k
  exacts [h.Y i, h.G i, h.Z i]

/-- **The differences of the fast variables stay behind the shrinking wall**, as long as the slow variables
of both solutions stay in their range and differ by at most `Δ`. -/
theorem diff_stays [Finite ι] {τ τ' T : ℝ} {x y : ℝ → Pt ι} (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (hΔ : 0 < Δ)
    (hτ : 9 / 10 ≤ τ) (hτ' : 9 / 10 ≤ τ') (hττ : |τ - τ'| ≤ Δ) (hT : T ≤ 1)
    (hx : IsTraj K pr τ x) (hy : IsTraj K pr τ' y)
    (hxs : ∀ s ∈ Icc 0 T, (x s).Slow K pr) (hys : ∀ s ∈ Icc 0 T, (y s).Slow K pr)
    (hxf : ∀ s ∈ Icc 0 T, (x s).Fast) (hyf : ∀ s ∈ Icc 0 T, (y s).Fast)
    (hv : ∀ s ∈ Icc 0 T, ∀ i, |(x s).v i - (y s).v i| ≤ Δ)
    (hP : ∀ s ∈ Icc 0 T, ∀ i, |(x s).P i - (y s).P i| ≤ Δ)
    (h0 : ∀ k, |(x 0).fast k - (y 0).fast k| ≤ diffSize k.2 * (wall S 0 * Δ)) :
    ∀ s ∈ Icc 0 T, Compare K S (wall S s) Δ pr (x s) (y s) := by
  have hsub : ∀ s, s ∈ Icc 0 T → s ∈ Icc (0 : ℝ) 1 := fun s h => ⟨h.1, h.2.trans hT⟩
  have mk : ∀ s ∈ Icc 0 T, (∀ k, |(x s).fast k - (y s).fast k| ≤ diffSize k.2 * (wall S s * Δ)) →
      Compare K S (wall S s) Δ pr (x s) (y s) := fun s hs h => by
    have h1 : 0 ≤ S * (1 - s) := mul_nonneg (by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]) (by linarith [(hsub s hs).2])
    have h2 : 0 ≤ S * s := mul_nonneg (by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]) hs.1
    exact ⟨close_iff.2 ⟨hv s hs, hP s hs, h⟩, hS, hK, hΔ, by unfold wall; linarith,
      by unfold wall; linarith [show (1 : ℝ) ≤ 10 ^ 16 by norm_num], hxs s hs, hys s hs, hxf s hs, hyf s hs⟩
  have hb : ∀ (k : ι × Fin 3) (s : ℝ) (t : Set ℝ),
      HasDerivWithinAt (fun s => diffSize k.2 * (wall S s * Δ)) (-(diffSize k.2 * (S * Δ))) t s := fun k s t => by
    have := ((hasDerivWithinAt_wall S s t).mul_const Δ).const_mul (diffSize k.2)
    exact this.congr_deriv (by ring)
  have key := first_exit (f := fun k s => (x s).fast k - (y s).fast k) (T := T)
    (b := fun k s => diffSize k.2 * (wall S s * Δ)) (b' := fun k _ => -(diffSize k.2 * (S * Δ)))
    (fun k s h => (((hx.fast s (hsub s h) k).sub (hy.fast s (hsub s h) k)).continuousWithinAt).mono fun t ht => ht.1)
    (fun k s _ => (hb k s _).continuousWithinAt)
    (fun k s h => ((hx.fast s (hsub s (Ico_subset_Icc_self h)) k).sub
      (hy.fast s (hsub s (Ico_subset_Icc_self h)) k)).mono fun t ht => h.1.trans ht)
    (fun k s _ => hb k s _) h0 ?_
  · exact fun s h => mk s h (key s h)
  · rintro s h hf
    have hc := mk s (Ico_subset_Icc_self h) hf
    have hc' := hc.symm
    have hττ' : |τ' - τ| ≤ Δ := abs_sub_comm τ _ ▸ hττ
    have flip : ∀ {a b A : ℝ}, b - a < -A → - -A < a - b := fun h => by linarith
    have flip' : ∀ {a b A : ℝ}, a - b = -A → b - a = A := fun h => by linarith
    rintro ⟨i, k⟩
    fin_cases k
    · exact ⟨fun h => hc.wall_Y hτ hττ i h, fun h => flip (hc'.wall_Y hτ' hττ' i (flip' h))⟩
    · exact ⟨fun h => hc.wall_G hτ hττ i h, fun h => flip (hc'.wall_G hτ' hττ' i (flip' h))⟩
    · exact ⟨fun h => hc.wall_Z hτ hττ i h, fun h => flip (hc'.wall_Z hτ' hττ' i (flip' h))⟩

end SIRS.FatalNetwork.Counterexample
