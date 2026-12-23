module

public import SIRS.Unordered.Counterexample.FastSlow

/-!
# Two solutions: the difference of the fast variables

If the slow variables of two solutions differ by at most `Δ`, the fast ones (multiplied by `K`) differ by at
most a constant times `Q * Δ`, where `Q s = S * (1 - s) + 1` and `S = √K`. At the start the bound is of size
`S * Δ`, at the end it is of size `Δ`. This gain of a factor `S` makes the fast part of the return map a
contraction.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.Unified.Unordered.Counterexample

/-- Size of the box for the differences, in units of `Q * Δ`. -/
def diffSize : Fin 4 → ℝ := ![2000, 1100, 3700, 4000]

/-- Two states are close: slow variables up to `Δ`, fast ones up to a constant times `Q * Δ`. -/
structure Close {ι : Type*} (Q Δ : ℝ) (x y : Pt ι) : Prop where
  u : ∀ i, |x.u i - y.u i| ≤ Δ
  P : ∀ i, |x.P i - y.P i| ≤ Δ
  Y : ∀ i, |x.Y i - y.Y i| ≤ 2000 * (Q * Δ)
  W : ∀ i, |x.W i - y.W i| ≤ 1100 * (Q * Δ)
  G : ∀ i, |x.G i - y.G i| ≤ 3700 * (Q * Δ)
  Z : ∀ i, |x.Z i - y.Z i| ≤ 4000 * (Q * Δ)

variable {ι : Type*} {K S Q Δ : ℝ} {pr : ι → ι} {x y : Pt ι}

theorem K_ge (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) : 10 ^ 32 ≤ K := by
  rw [hK]; nlinarith

/-- `Q * Δ / K` is negligible. -/
theorem small_diff (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (hΔ : 0 ≤ Δ) (hQ' : Q ≤ 2 * S) {a : ℝ}
    (ha : |a| ≤ 10 ^ 8 * (Q * Δ)) : |a / K| ≤ Δ / 10 ^ 6 := by
  have h0 : (0 : ℝ) < S := by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]
  have h1 : 0 < K := by rw [hK]; positivity
  rw [abs_div, abs_of_pos h1, div_le_iff₀ h1, hK]
  have h2 : Q * Δ ≤ 2 * S * Δ := mul_le_mul_of_nonneg_right hQ' hΔ
  have h3 : 0 ≤ (S - 10 ^ 16) * (S * Δ) := mul_nonneg (by linarith) (by positivity)
  have h4 : 0 ≤ S * Δ := by positivity
  nlinarith

/-- The last step of all four estimates: an excess of size `Δ` beats the slope of the wall. -/
theorem close_up (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (hΔ : 0 < Δ) {a A : ℝ} (ha : a ≤ -Δ)
    (hA : A ≤ 10 ^ 4) : K * a < -(A * (S * Δ)) := by
  have h0 : (0 : ℝ) < S := by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]
  have h1 : 0 < S * Δ := by positivity
  have h2 : S ^ 2 * a ≤ S ^ 2 * -Δ := mul_le_mul_of_nonneg_left ha (by positivity)
  have h3 : 0 ≤ (S - 10 ^ 16) * (S * Δ) := mul_nonneg (by linarith) h1.le
  have h4 : A * (S * Δ) ≤ 10 ^ 4 * (S * Δ) := mul_le_mul_of_nonneg_right hA h1.le
  rw [hK]; nlinarith

/-- `|bY| ≤ 92 K`. -/
theorem bY_le (hK' : 10 ^ 32 ≤ K) (hy : y.Slow K pr) (hyf : y.Fast) (i : ι) : |y.bY K pr i| ≤ 92 * K := by
  have h1 := Pt.φ_bd (pr := pr) hK' hy.toRange hyf i; have h2 := abs_le.1 (Pt.lowY hK' hy hyf i)
  have h3 := mul_bd (a := y.φ K pr i) (abs_le.2 ⟨by linarith, h1.2⟩) (hyf.Y i)
  have := hy.u_ge i; have := hy.u_le i
  have h4 := mul_bd (a := K) (A := K) (b := y.φ K pr i - y.u i - y.φ K pr i * y.Y i / (2 * m)) (B := 91)
    (abs_of_pos (by linarith)).le (by rw [two_m, div_div_eq_mul_div]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  unfold Pt.bY; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The other three walls: damping `A` against `B`, and at most `100 Δ` from the times. -/
theorem wall_aux (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (hΔ : 0 < Δ) (hQ : 1 ≤ Q) {τ τ' : ℝ}
    (hτ : 9 / 10 ≤ τ) (hττ : |τ - τ'| ≤ Δ) {a b R A : ℝ} (hab : a - b ≤ -(R * (Q * Δ))) (hb : |b| ≤ 125)
    (hR : 140 ≤ R) (hA : A ≤ 10 ^ 4) :
    τ * (K * a) - τ' * (K * b) < -(A * (S * Δ)) := by
  have h0 : 0 < Q * Δ := by positivity
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left hΔ.le hQ
  have h1 := mul_bd hττ hb
  have h2 : 140 * (Q * Δ) ≤ R * (Q * Δ) := mul_le_mul_of_nonneg_right hR h0.le
  have h3 : τ * (a - b) ≤ 9 / 10 * (-(140 * (Q * Δ))) := by nlinarith
  rw [show τ * (K * a) - τ' * (K * b) = K * (τ * (a - b) + (τ - τ') * b) by ring]
  exact close_up hS hK hΔ (by linarith) hA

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
  u i := abs_sub_comm (x.u i) _ ▸ h.u i
  P i := abs_sub_comm (x.P i) _ ▸ h.P i
  Y i := abs_sub_comm (x.Y i) _ ▸ h.Y i
  W i := abs_sub_comm (x.W i) _ ▸ h.W i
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

theorem dv (i : ι) : |x.v K i - y.v K i| ≤ 1001 / 1000 * Δ := by
  have h0 := h.QΔ_pos
  have h1 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.W i).trans (by linarith)))
  have h2 := abs_le.1 (h.u i)
  rw [sub_div] at h1
  unfold Pt.v; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dPv (i : ι) : |x.P i * x.v K i - y.P i * y.v K i| ≤ 27012 / 10000 * Δ := by
  have hK' := K_ge h.hS h.hK
  have h1 := h.dv i
  have h2 := Pt.v_bd hK' h.hy.toRange h.hyf i
  have h3 := mul_bd (a := x.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith [h.hx.P_ge i], h.hx.P_le i⟩) h1
  have h4 := mul_bd (b := y.v K i) (B := 160001 / 100000) (h.P i) (abs_le.2 ⟨by linarith, h2.2⟩)
  rw [show x.P i * x.v K i - y.P i * y.v K i = x.P i * (x.v K i - y.v K i) + (x.P i - y.P i) * y.v K i by ring]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dV (i : ι) : |x.V K i - y.V K i| ≤ 28 / 10 * Δ := by
  have h0 := h.QΔ_pos
  have h1 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.G i).trans (by linarith)))
  have h2 := abs_le.1 (h.dPv i)
  rw [sub_div] at h1
  unfold Pt.V; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dφ (i : ι) : |x.φ K pr i - y.φ K pr i| ≤ 28 / 10 * Δ := h.dV (pr i)

theorem dp (i : ι) : |x.p i - y.p i| ≤ 1100 * Δ := by
  have hK' := K_ge h.hS h.hK
  have h0 := h.QΔ_pos
  have h1 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.Y i).trans (by linarith)))
  have h2 := abs_le.1 (h.u i)
  have h3 := Pt.p_bd hK' h.hy h.hyf i
  have h4 := mul_bd (a := y.p i) (A := 24) (abs_le.2 ⟨by linarith, h3.2⟩) (h.dφ i)
  have h5 := Pt.φ_bd (pr := pr) hK' h.hx.toRange h.hxf i
  rw [sub_div] at h1
  have h6 : x.φ K pr i * (x.p i - y.p i) =
      x.Y i / K - y.Y i / K + (x.u i - y.u i) - y.p i * (x.φ K pr i - y.φ K pr i) := by
    linear_combination h.hx.rel i - h.hy.rel i
  refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra hc <;> nlinarith

theorem dfP (i : ι) : |x.fP K i - y.fP K i| ≤ 9 / 1000 * Δ := by
  have h0 := h.QΔ_pos
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have h1 := abs_le.1 (h.dPv i)
  have h2 := abs_le.1 (h.P i); have h3 := abs_le.1 (h.G i); have h4 := abs_le.1 (h.Z i)
  have h5 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' (a := x.G i - y.G i + (x.Z i - y.Z i))
    (abs_le.2 ⟨by linarith, by linarith⟩))
  have h6 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ'
    (a := -(x.P i - y.P i) + (x.G i - y.G i + (x.Z i - y.Z i)) / K) (abs_le.2 ⟨by linarith, by linarith⟩))
  have h7 : x.fP K i - y.fP K i = -c * (x.P i * x.v K i - y.P i * y.v K i) +
      (-(x.P i - y.P i) + (x.G i - y.G i + (x.Z i - y.Z i)) / K) / K := by unfold Pt.fP; ring
  rw [h7]; unfold c; exact abs_le.2 ⟨by linarith, by linarith⟩

variable {τ τ' : ℝ} (hτ : 9 / 10 ≤ τ) (hττ : |τ - τ'| ≤ Δ)
include hτ hττ

theorem wall_Y (i : ι) (hY : x.Y i - y.Y i = 2000 * (Q * Δ)) :
    τ * (K * x.bY K pr i) - τ' * (K * y.bY K pr i) < -(2000 * (S * Δ)) := by
  have hK' := K_ge h.hS h.hK
  have h0 := h.QΔ_pos
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have hφ := Pt.φ_bd (pr := pr) hK' h.hx.toRange h.hxf i; have hφ' := Pt.φ_bd (pr := pr) hK' h.hy.toRange h.hyf i
  have dφ := h.dφ i
  have dp := h.dp i
  have h1 : (67 / 1000) * (2000 * (Q * Δ)) ≤ x.φ K pr i * (x.Y i - y.Y i) := by
    rw [hY]; exact mul_le_mul_of_nonneg_right hφ.1 (by positivity)
  have h2 := mul_bd dφ (h.hyf.Y i)
  have h3 := abs_le.1 dφ; have h4 := abs_le.1 (h.u i); have h5 := abs_le.1 (h.W i)
  have hin : (x.φ K pr i - x.u i - x.φ K pr i * x.Y i / (2 * m)) -
      (y.φ K pr i - y.u i - y.φ K pr i * y.Y i / (2 * m)) ≤ -191 * (Q * Δ) := by
    rw [two_m, div_div_eq_mul_div, div_div_eq_mul_div]; linarith
  have h6 := mul_bd dφ (b := 1 - x.u i) (B := 1) (abs_le.2 ⟨by linarith [h.hx.u_le i], by linarith [h.hx.u_ge i]⟩)
  have h7 := mul_bd (a := y.φ K pr i) (abs_le.2 ⟨by linarith, hφ'.2⟩) (h.u i)
  have h8 := mul_bd (a := x.p i) (A := 24) (abs_le.2 ⟨by linarith [(Pt.p_bd hK' h.hx h.hxf i).1],
    (Pt.p_bd hK' h.hx h.hxf i).2⟩) (h.G (pr i))
  have h9 := mul_bd dp (h.hyf.G (pr i))
  have h10 : K * (-191 * (Q * Δ)) + 10 ^ 6 * (Q * Δ) ≤ -190 * (K * (Q * Δ)) := by
    have : 0 ≤ (K - 10 ^ 32) * (Q * Δ) := mul_nonneg (by linarith) h0.le
    nlinarith
  have hb : x.bY K pr i - y.bY K pr i ≤ -190 * (K * (Q * Δ)) := by
    have := mul_le_mul_of_nonneg_left hin (show 0 ≤ K by linarith)
    unfold Pt.bY; linarith
  have hKΔ : K * Δ ≤ K * (Q * Δ) := mul_le_mul_of_nonneg_left hQΔ (by linarith)
  have hKΔ' : Δ ≤ K * Δ := le_mul_of_one_le_left h.hΔ.le (by linarith)
  have h11 := mul_bd hττ (bY_le hK' h.hy h.hyf i)
  have h12 : τ * (x.bY K pr i - y.bY K pr i) ≤ 9 / 10 * (-190 * (K * (Q * Δ))) := by
    have : 0 ≤ K * (Q * Δ) := by linarith
    nlinarith
  rw [show τ * (K * x.bY K pr i) - τ' * (K * y.bY K pr i) =
    K * (τ * (x.bY K pr i - y.bY K pr i) + (τ - τ') * y.bY K pr i) by ring]
  exact close_up h.hS h.hK h.hΔ (by linarith) (by norm_num)

theorem wall_W (i : ι) (hW : x.W i - y.W i = 1100 * (Q * Δ)) :
    τ * (K * x.bW i) - τ' * (K * y.bW i) < -(1100 * (S * Δ)) := by
  have h1 := abs_le.1 (h.Y i); have := abs_le.1 (h.hyf.Y i); have := abs_le.1 (h.hyf.W i)
  refine wall_aux h.hS h.hK h.hΔ h.hQ hτ hττ (R := 200) ?_ ?_ (by norm_num) (by norm_num) <;>
    unfold Pt.bW
  · linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩

theorem wall_G (i : ι) (hG : x.G i - y.G i = 3700 * (Q * Δ)) :
    τ * (K * x.bG K i) - τ' * (K * y.bG K i) < -(3700 * (S * Δ)) := by
  have hK' := K_ge h.hS h.hK
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have h1 := abs_le.1 (Pt.restG hK' h.hy h.hyf i); have h2 := abs_le.1 (h.hyf.G i)
  have h3 := mul_bd (h.dv i) (Pt.fP_bd hK' h.hx h.hxf i)
  have hv := Pt.v_bd hK' h.hy.toRange h.hyf i
  have h4 := mul_bd (a := y.v K i) (A := 160001 / 100000) (abs_le.2 ⟨by linarith, hv.2⟩)
    (h.dfP i)
  have hY := abs_le.1 (h.Y i); have hW := abs_le.1 (h.W i)
  have h5 := mul_bd (a := x.P i) (A := 11 / 10) (b := x.Y i - y.Y i - (x.W i - y.W i)) (B := 3100 * (Q * Δ))
    (abs_le.2 ⟨by linarith [h.hx.P_ge i], h.hx.P_le i⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have := abs_le.1 (h.hyf.Y i); have := abs_le.1 (h.hyf.W i)
  have h6 := mul_bd (h.P i) (b := y.Y i - y.W i) (B := 35) (abs_le.2 ⟨by linarith, by linarith⟩)
  refine wall_aux h.hS h.hK h.hΔ h.hQ hτ hττ (R := 250) ?_ ?_ (by norm_num) (by norm_num)
  · have : x.bG K i - y.bG K i = -(x.G i - y.G i) - (x.v K i - y.v K i) * x.fP K i -
        y.v K i * (x.fP K i - y.fP K i) - x.P i * (x.Y i - y.Y i - (x.W i - y.W i)) -
        (x.P i - y.P i) * (y.Y i - y.W i) := by unfold Pt.bG; ring
    rw [this]; linarith
  · unfold Pt.bG; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem wall_Z (i : ι) (hZ : x.Z i - y.Z i = 4000 * (Q * Δ)) :
    τ * (K * x.bZ i) - τ' * (K * y.bZ i) < -(4000 * (S * Δ)) := by
  have h1 := abs_le.1 (h.G i); have := abs_le.1 (h.hyf.G i); have := abs_le.1 (h.hyf.Z i)
  refine wall_aux h.hS h.hK h.hΔ h.hQ hτ hττ (R := 300) ?_ ?_ (by norm_num) (by norm_num) <;>
    unfold Pt.bZ
  · linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩

end Compare

/-- The wall for the differences: it shrinks from `S + 1` to `1`. -/
def wall (S s : ℝ) : ℝ := S * (1 - s) + 1

theorem hasDerivWithinAt_wall (S s : ℝ) (t : Set ℝ) : HasDerivWithinAt (wall S) (-S) t s := by
  have := (((hasDerivAt_id s).const_sub 1).const_mul S).add_const 1
  exact (this.congr_deriv (by ring)).hasDerivWithinAt

theorem close_iff {ι : Type*} {Q Δ : ℝ} {x y : Pt ι} : Close Q Δ x y ↔
    (∀ i, |x.u i - y.u i| ≤ Δ) ∧ (∀ i, |x.P i - y.P i| ≤ Δ) ∧
      ∀ k, |x.fast k - y.fast k| ≤ diffSize k.2 * (Q * Δ) := by
  refine ⟨fun h => ⟨h.u, h.P, ?_⟩, fun h => ⟨h.1, h.2.1, fun i => h.2.2 (i, 0), fun i => h.2.2 (i, 1),
    fun i => h.2.2 (i, 2), fun i => h.2.2 (i, 3)⟩⟩
  rintro ⟨i, k⟩; fin_cases k
  exacts [h.Y i, h.W i, h.G i, h.Z i]

/-- **The differences of the fast variables stay behind the shrinking wall**, as long as the slow variables
of both solutions stay in their range and differ by at most `Δ`. -/
theorem diff_stays [Finite ι] {τ τ' T : ℝ} {x y : ℝ → Pt ι} (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (hΔ : 0 < Δ)
    (hτ : 9 / 10 ≤ τ) (hτ' : 9 / 10 ≤ τ') (hττ : |τ - τ'| ≤ Δ) (hT : T ≤ 1)
    (hx : IsTraj K pr τ x) (hy : IsTraj K pr τ' y)
    (hxs : ∀ s ∈ Icc 0 T, (x s).Slow K pr) (hys : ∀ s ∈ Icc 0 T, (y s).Slow K pr)
    (hxf : ∀ s ∈ Icc 0 T, (x s).Fast) (hyf : ∀ s ∈ Icc 0 T, (y s).Fast)
    (hu : ∀ s ∈ Icc 0 T, ∀ i, |(x s).u i - (y s).u i| ≤ Δ)
    (hP : ∀ s ∈ Icc 0 T, ∀ i, |(x s).P i - (y s).P i| ≤ Δ)
    (h0 : ∀ k, |(x 0).fast k - (y 0).fast k| ≤ diffSize k.2 * (wall S 0 * Δ)) :
    ∀ s ∈ Icc 0 T, Compare K S (wall S s) Δ pr (x s) (y s) := by
  have hsub : ∀ s, s ∈ Icc 0 T → s ∈ Icc (0 : ℝ) 1 := fun s h => ⟨h.1, h.2.trans hT⟩
  have mk : ∀ s ∈ Icc 0 T, (∀ k, |(x s).fast k - (y s).fast k| ≤ diffSize k.2 * (wall S s * Δ)) →
      Compare K S (wall S s) Δ pr (x s) (y s) := fun s hs h => by
    have h1 : 0 ≤ S * (1 - s) := mul_nonneg (by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]) (by linarith [(hsub s hs).2])
    have h2 : 0 ≤ S * s := mul_nonneg (by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]) hs.1
    exact ⟨close_iff.2 ⟨hu s hs, hP s hs, h⟩, hS, hK, hΔ, by unfold wall; linarith,
      by unfold wall; linarith [show (1 : ℝ) ≤ 10 ^ 16 by norm_num], hxs s hs, hys s hs, hxf s hs, hyf s hs⟩
  have hb : ∀ (k : ι × Fin 4) (s : ℝ) (t : Set ℝ),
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
    · exact ⟨fun h => hc.wall_W hτ hττ i h, fun h => flip (hc'.wall_W hτ' hττ' i (flip' h))⟩
    · exact ⟨fun h => hc.wall_G hτ hττ i h, fun h => flip (hc'.wall_G hτ' hττ' i (flip' h))⟩
    · exact ⟨fun h => hc.wall_Z hτ hττ i h, fun h => flip (hc'.wall_Z hτ' hττ' i (flip' h))⟩

end SIRS.Unified.Unordered.Counterexample
