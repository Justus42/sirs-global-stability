module

public import SIRS.Unordered.Counterexample.Difference

/-!
# The slow variables of the true model follow the limit model up to a remainder of size `1 / K`

In `ζ` and `P` the true model reads `ζ' = τ (m (1 - ζ / (P₋ ζ₋)) + rz / K)`, `P' = τ (c (1 - P ζ) + rP / K)`,
where `₋` marks the preceding pair. Without `rz` and `rP` this is the limit model. The remainders are bounded
(`rz_le`, `rP_le`), and so are their differences for two solutions (`drz`, `drP`).
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.Unified.Unordered.Counterexample

namespace Pt

variable {ι : Type*} (K : ℝ) (pr : ι → ι) (x : Pt ι) (i : ι)

/-- `K * (ζ - u)`. -/
noncomputable def E : ℝ := m * x.p i + x.W i / 2 - m * x.u i / K
/-- The product `P₋ ζ₋`. -/
noncomputable def D : ℝ := x.P (pr i) * x.ζ K (pr i)
/-- `K * (p * D - ζ)`. -/
noncomputable def N : ℝ :=
  x.Y i - x.E K i + x.p i * (x.P (pr i) * (x.E K (pr i) - x.W (pr i)) - x.G (pr i))
noncomputable def rz : ℝ := m * (1 - x.v K i) - m * (x.N K pr i / x.D K pr i)
noncomputable def rP : ℝ := c * (x.P i * (x.E K i - x.W i)) + (1 - x.P i + (x.G i + x.Z i) / K)

theorem ζ_eq : x.ζ K i = x.u i + x.E K i / K := rfl

theorem fP_eq : x.fP K i = c * (1 - x.P i * x.ζ K i) + x.rP K i / K := by
  rw [ζ_eq]; unfold fP rP v; ring

variable {K pr x}

theorem E_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |x.E K i| ≤ 13 ∧ |x.E K i - x.W i| ≤ 13 := by
  have h1 := p_bd hK h hf i; have h2 := abs_le.1 (hf.W i)
  have := h.u_ge i; have := h.u_le i
  have h3 := abs_le.1 (small hK (a := m * x.u i) (abs_le.2 ⟨by unfold m; linarith, by unfold m; linarith⟩))
  unfold E; unfold m at *
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem ζ_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    7499 / 100000 ≤ x.ζ K i ∧ x.ζ K i ≤ 160001 / 100000 := by
  have := abs_le.1 (small hK ((E_le hK h hf i).1.trans (by norm_num)))
  have := h.u_ge i; have := h.u_le i
  rw [ζ_eq]; constructor <;> linarith

theorem D_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : 67 / 1000 ≤ x.D K pr i := by
  have := ζ_bd hK h hf (pr i); have := h.P_ge (pr i)
  unfold D; nlinarith

theorem N_eq (h : x.Slow K pr) (i : ι) :
    x.p i * x.D K pr i = x.ζ K i + x.N K pr i / K := by
  have h1 := h.rel i
  rw [ζ_eq]; unfold D N; rw [ζ_eq]; unfold φ V v at h1
  linear_combination h1

theorem PXG_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |x.P i * (x.E K i - x.W i) - x.G i| ≤ 643 / 10 := by
  have h1 := mul_bd (a := x.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith [h.P_ge i], h.P_le i⟩) (E_le hK h hf i).2
  have := abs_le.1 (hf.G i)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem N_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.N K pr i| ≤ 1580 := by
  have h1 := abs_le.1 (E_le hK h hf i).1; have h2 := abs_le.1 (hf.Y i); have h4 := p_bd hK h hf i
  have h3 := mul_bd (a := x.p i) (A := 24) (abs_le.2 ⟨by linarith, h4.2⟩) (PXG_le hK h hf (pr i))
  unfold N; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem ND_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |x.N K pr i / x.D K pr i| ≤ 23600 := by
  have h1 := D_bd hK h hf i
  rw [abs_div, abs_of_pos (a := x.D K pr i) (by linarith), div_le_iff₀ (by linarith)]
  linarith [N_le hK h hf i]

/-- The equation of `ζ` in the form "limit model plus remainder". -/
theorem ζ_rhs (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    m * (1 - x.p i) + m * (1 - x.v K i) / K = m * (1 - x.ζ K i / x.D K pr i) + x.rz K pr i / K := by
  have h1 := D_bd hK h hf i
  have h2 : x.p i = x.ζ K i / x.D K pr i + x.N K pr i / x.D K pr i / K := by
    rw [div_right_comm, ← add_div, eq_div_iff (by linarith), N_eq h i]
  unfold rz; linear_combination -m * h2

theorem rz_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.rz K pr i| ≤ 5000 := by
  have h1 := abs_le.1 (ND_le hK h hf i); have h2 := v_bd hK h.toRange hf i
  unfold rz m; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem rP_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.rP K i| ≤ 1 := by
  have h1 := mul_bd (a := x.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith [h.P_ge i], h.P_le i⟩) (E_le hK h hf i).2
  have h2 := abs_le.1 (hf.G i); have h3 := abs_le.1 (hf.Z i)
  have h4 := abs_le.1 (small hK (a := x.G i + x.Z i) (abs_le.2 ⟨by linarith, by linarith⟩))
  have := h.P_ge i; have := h.P_le i
  unfold rP c; exact abs_le.2 ⟨by linarith, by linarith⟩

end Pt

namespace Compare

variable {ι : Type*} {K S Q Δ : ℝ} {pr : ι → ι} {x y : Pt ι} (h : Compare K S Q Δ pr x y)
include h

theorem dE (i : ι) : |x.E K i - y.E K i| ≤ 800 * (Q * Δ) ∧
    |x.E K i - x.W i - (y.E K i - y.W i)| ≤ 800 * (Q * Δ) := by
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have h1 := abs_le.1 (h.dp i); have h2 := abs_le.1 (h.W i); have h3 := abs_le.1 (h.u i)
  have h4 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' (a := m * (x.u i - y.u i))
    (abs_le.2 ⟨by unfold m; linarith, by unfold m; linarith⟩))
  rw [mul_sub, sub_div] at h4
  unfold Pt.E; unfold m at *
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem dζ (i : ι) : |x.ζ K i - y.ζ K i - (x.u i - y.u i)| ≤ 800 * (Q * Δ) / K := by
  have hK := K_ge h.hS h.hK
  have h0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  rw [Pt.ζ_eq, Pt.ζ_eq, show x.u i + x.E K i / K - (y.u i + y.E K i / K) - (x.u i - y.u i) =
    (x.E K i - y.E K i) / K by ring, abs_div, abs_of_pos h0]
  exact div_le_div_of_nonneg_right (h.dE i).1 h0.le

theorem dD (i : ι) : |x.D K pr i - y.D K pr i| ≤ 28 / 10 * Δ := by
  have hK := K_ge h.hS h.hK
  have h0 := h.QΔ_pos
  have h1 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' ((h.dE (pr i)).1.trans (by linarith)))
  have h2 := abs_le.1 (h.u (pr i))
  have h3 := Pt.ζ_bd hK h.hy h.hyf (pr i)
  have h4 := mul_bd (a := x.P (pr i)) (A := 11 / 10) (b := x.ζ K (pr i) - y.ζ K (pr i)) (B := 1001 / 1000 * Δ)
    (abs_le.2 ⟨by linarith [h.hx.P_ge (pr i)], h.hx.P_le _⟩)
    (by rw [sub_div] at h1; rw [Pt.ζ_eq, Pt.ζ_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have h5 := mul_bd (h.P (pr i)) (b := y.ζ K (pr i)) (B := 160001 / 100000) (abs_le.2 ⟨by linarith, h3.2⟩)
  unfold Pt.D
  rw [show x.P (pr i) * x.ζ K (pr i) - y.P (pr i) * y.ζ K (pr i) =
    x.P (pr i) * (x.ζ K (pr i) - y.ζ K (pr i)) + (x.P (pr i) - y.P (pr i)) * y.ζ K (pr i) by ring]
  have := h.hΔ
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dN (i : ι) : |x.N K pr i - y.N K pr i| ≤ 184000 * (Q * Δ) := by
  have hK := K_ge h.hS h.hK
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have h1 := abs_le.1 (h.Y i); have h2 := abs_le.1 (h.dE i).1
  have h3 := mul_bd (h.dp i) (Pt.PXG_le hK h.hx h.hxf (pr i))
  have h4 := mul_bd (h.P (pr i)) (Pt.E_le hK h.hx h.hxf (pr i)).2
  have h5 := mul_bd (a := y.P (pr i)) (A := 11 / 10)
    (abs_le.2 ⟨by linarith [h.hy.P_ge (pr i)], h.hy.P_le _⟩) (h.dE (pr i)).2
  have h6 := abs_le.1 (h.G (pr i))
  have h7 := Pt.p_bd hK h.hy h.hyf i
  have h8 := mul_bd (a := y.p i) (A := 24) (abs_le.2 ⟨by linarith, h7.2⟩)
    (b := (x.P (pr i) - y.P (pr i)) * (x.E K (pr i) - x.W (pr i)) +
      y.P (pr i) * (x.E K (pr i) - x.W (pr i) - (y.E K (pr i) - y.W (pr i))) - (x.G (pr i) - y.G (pr i)))
    (B := 4593 * (Q * Δ)) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [show x.N K pr i - y.N K pr i = (x.Y i - y.Y i) - (x.E K i - y.E K i) +
    (x.p i - y.p i) * (x.P (pr i) * (x.E K (pr i) - x.W (pr i)) - x.G (pr i)) + y.p i *
    ((x.P (pr i) - y.P (pr i)) * (x.E K (pr i) - x.W (pr i)) +
      y.P (pr i) * (x.E K (pr i) - x.W (pr i) - (y.E K (pr i) - y.W (pr i))) - (x.G (pr i) - y.G (pr i)))
    by unfold Pt.N; ring]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem drz (i : ι) : |x.rz K pr i - y.rz K pr i| ≤ 800000 * (Q * Δ) := by
  have hK := K_ge h.hS h.hK
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have h0 := h.QΔ_pos
  have hD := Pt.D_bd hK h.hx h.hxf i; have hD' := Pt.D_bd hK h.hy h.hyf i
  have h1 := mul_bd (Pt.ND_le hK h.hy h.hyf i) (h.dD i)
  have h2 := abs_le.1 (h.dN i); have h3 := abs_le.1 (h.dv i)
  have h4 : x.D K pr i * (x.N K pr i / x.D K pr i - y.N K pr i / y.D K pr i) =
      x.N K pr i - y.N K pr i - y.N K pr i / y.D K pr i * (x.D K pr i - y.D K pr i) := by
    have : x.D K pr i ≠ 0 := by linarith
    have : y.D K pr i ≠ 0 := by linarith
    field_simp; ring
  have h5 : |x.N K pr i / x.D K pr i - y.N K pr i / y.D K pr i| ≤ 3800000 * (Q * Δ) := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra hc <;> nlinarith
  have h6 := abs_le.1 h5
  rw [show x.rz K pr i - y.rz K pr i = -m * (x.v K i - y.v K i) -
    m * (x.N K pr i / x.D K pr i - y.N K pr i / y.D K pr i) by unfold Pt.rz; ring]
  unfold m; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem drP (i : ι) : |x.rP K i - y.rP K i| ≤ 4 * (Q * Δ) := by
  have hK := K_ge h.hS h.hK
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have h0 := h.hΔ
  have h1 := mul_bd (h.P i) (Pt.E_le hK h.hx h.hxf i).2
  have h2 := mul_bd (a := y.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith [h.hy.P_ge i], h.hy.P_le i⟩) (h.dE i).2
  have h3 := abs_le.1 (h.G i); have h4 := abs_le.1 (h.Z i); have h5 := abs_le.1 (h.P i)
  have h6 := abs_le.1 (small_diff h.hS h.hK h.hΔ.le h.hQ' (a := x.G i - y.G i + (x.Z i - y.Z i))
    (abs_le.2 ⟨by linarith, by linarith⟩))
  rw [show x.rP K i - y.rP K i = c * ((x.P i - y.P i) * (x.E K i - x.W i) +
    y.P i * (x.E K i - x.W i - (y.E K i - y.W i))) - (x.P i - y.P i) +
      (x.G i - y.G i + (x.Z i - y.Z i)) / K by unfold Pt.rP; ring]
  unfold c; exact abs_le.2 ⟨by linarith, by linarith⟩

end Compare

end SIRS.Unified.Unordered.Counterexample
