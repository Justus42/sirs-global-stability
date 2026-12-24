module

public import SIRS.FatalNetwork.Counterexample.Difference
public import SIRS.Unordered.Counterexample.Translate

/-!
# The slow variables of the true model follow the limit model up to a remainder of size `1 / K`

In `ζ` and `P` the true model reads `ζ' = τ (m (1 - ζ / (P₋ ζ₋)) + rz / K)`, `P' = τ (c (1 - P ζ) + rP / K)`,
where `₋` marks the preceding pair. Without `rz` and `rP` this is the limit model. The remainders are bounded
(`rz_le`, `rP_le`), and so are their differences for two solutions (`drz`, `drP`). The second half of the file repeats
this in the logarithmic coordinates of the limit model: `IsTraj.slow`, `Pt.R_le`, `Compare.dR`.
-/

@[expose] public section

open Set Filter Topology Real

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (m c small mul_bd K_ge small_diff h rhs logs log_close div_diff h_logs_of_pos)

namespace Pt

variable {ι : Type*} (K : ℝ) (pr : ι → ι) (x : Pt ι) (i : ι)

/-- The product `P₋ ζ₋`. -/
noncomputable def D : ℝ := x.P (pr i) * x.ζ K (pr i)
/-- `K * (q * D - ζ)`. -/
def N : ℝ := x.Y i - x.E i + x.q i * (x.P (pr i) * x.E (pr i) - x.G (pr i))
noncomputable def rz : ℝ := 1 - x.ζ K i - m * (x.N pr i / x.D K pr i + x.Z i)
noncomputable def rP : ℝ := c * (x.P i * x.E i) + (1 - x.P i)

theorem ζ_eq : x.ζ K i = x.v i + x.E i / K := rfl

theorem fP_eq : x.fP K i = c * (1 - x.P i * x.ζ K i) + x.rP i / K := by
  rw [ζ_eq]; unfold fP rP; ring

variable {K pr x}

theorem D_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : 67 / 1000 ≤ x.D K pr i := by
  have := ζ_bd hK h hf (pr i); have := h.P_ge (pr i)
  unfold D; nlinarith

theorem N_eq (h : x.Slow K pr) (i : ι) : x.q i * x.D K pr i = x.ζ K i + x.N pr i / K := by
  have h1 := h.rel i
  rw [ζ_eq]; unfold D N; rw [ζ_eq]; unfold φ V at h1
  linear_combination h1

theorem PEG_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.P i * x.E i - x.G i| ≤ 324 / 10 := by
  have h1 := mul_bd (a := x.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith [h.P_ge i], h.P_le i⟩) (E_le hK h hf i)
  have := abs_le.1 (hf.G i)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem N_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.N pr i| ≤ 810 := by
  have h1 := abs_le.1 (E_le hK h hf i); have h2 := abs_le.1 (hf.Y i); have h4 := q_bd hK h hf i
  have h3 := mul_bd (a := x.q i) (A := 24) (abs_le.2 ⟨by linarith, h4.2⟩) (PEG_le hK h hf (pr i))
  unfold N; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem ND_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.N pr i / x.D K pr i| ≤ 12100 := by
  have h1 := D_bd hK h hf i
  rw [abs_div, abs_of_pos (a := x.D K pr i) (by linarith), div_le_iff₀ (by linarith)]
  linarith [N_le hK h hf i]

/-- The equation of `ζ` in the form "limit model plus remainder". -/
theorem ζ_rhs (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    m * (1 - x.u K i) + (1 - x.ζ K i) / K = m * (1 - x.ζ K i / x.D K pr i) + x.rz K pr i / K := by
  have h1 := D_bd hK h hf i
  have h2 : x.q i = x.ζ K i / x.D K pr i + x.N pr i / x.D K pr i / K := by
    rw [div_right_comm, ← add_div, eq_div_iff (by linarith), N_eq h i]
  unfold rz u; linear_combination -m * h2

theorem rz_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.rz K pr i| ≤ 5000 := by
  have h1 := abs_le.1 (ND_le hK h hf i); have h2 := ζ_bd hK h hf i; have h3 := abs_le.1 (hf.Z i)
  unfold rz m; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem rP_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.rP i| ≤ 1 := by
  have h1 := mul_bd (a := x.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith [h.P_ge i], h.P_le i⟩) (E_le hK h hf i)
  have := h.P_ge i; have := h.P_le i
  unfold rP c; exact abs_le.2 ⟨by linarith, by linarith⟩

end Pt

namespace Compare

variable {ι : Type*} {K S Q Δ : ℝ} {pr : ι → ι} {x y : Pt ι} (h : Compare K S Q Δ pr x y)
include h

theorem dD (i : ι) : |x.D K pr i - y.D K pr i| ≤ 28 / 10 * Δ := by
  have hK := K_ge h.hS h.hK
  have h3 := Pt.ζ_bd hK h.hy h.hyf (pr i)
  have h4 := mul_bd (a := x.P (pr i)) (A := 11 / 10)
    (abs_le.2 ⟨by linarith [h.hx.P_ge (pr i)], h.hx.P_le _⟩) (h.dζ' (pr i))
  have h5 := mul_bd (h.P (pr i)) (b := y.ζ K (pr i)) (B := 160001 / 100000) (abs_le.2 ⟨by linarith, h3.2⟩)
  unfold Pt.D
  rw [show x.P (pr i) * x.ζ K (pr i) - y.P (pr i) * y.ζ K (pr i) =
    x.P (pr i) * (x.ζ K (pr i) - y.ζ K (pr i)) + (x.P (pr i) - y.P (pr i)) * y.ζ K (pr i) by ring]
  have := h.hΔ
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dN (i : ι) : |x.N pr i - y.N pr i| ≤ 130000 * (Q * Δ) := by
  have hK := K_ge h.hS h.hK
  have hQΔ := h.le_QΔ
  have h1 := abs_le.1 (h.Y i); have h2 := abs_le.1 (h.dE i)
  have h3 := mul_bd (h.dq i) (Pt.PEG_le hK h.hx h.hxf (pr i))
  have h4 := mul_bd (h.P (pr i)) (Pt.E_le hK h.hx h.hxf (pr i))
  have h5 := mul_bd (a := y.P (pr i)) (A := 11 / 10)
    (abs_le.2 ⟨by linarith [h.hy.P_ge (pr i)], h.hy.P_le _⟩) (h.dE (pr i))
  have h6 := abs_le.1 (h.G (pr i))
  have h7 := Pt.q_bd hK h.hy h.hyf i
  have h8 := mul_bd (a := y.q i) (A := 24) (abs_le.2 ⟨by linarith, h7.2⟩)
    (b := (x.P (pr i) - y.P (pr i)) * x.E (pr i) + y.P (pr i) * (x.E (pr i) - y.E (pr i)) - (x.G (pr i) - y.G (pr i)))
    (B := 3681 * (Q * Δ)) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [show x.N pr i - y.N pr i = (x.Y i - y.Y i) - (x.E i - y.E i) +
    (x.q i - y.q i) * (x.P (pr i) * x.E (pr i) - x.G (pr i)) + y.q i *
    ((x.P (pr i) - y.P (pr i)) * x.E (pr i) + y.P (pr i) * (x.E (pr i) - y.E (pr i)) - (x.G (pr i) - y.G (pr i)))
    by unfold Pt.N; ring]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem drz (i : ι) : |x.rz K pr i - y.rz K pr i| ≤ 800000 * (Q * Δ) := by
  have hK := K_ge h.hS h.hK
  have hQΔ := h.le_QΔ
  have h0 := h.QΔ_pos
  have hD := Pt.D_bd hK h.hx h.hxf i; have hD' := Pt.D_bd hK h.hy h.hyf i
  have h1 := mul_bd (Pt.ND_le hK h.hy h.hyf i) (h.dD i)
  have h2 := abs_le.1 (h.dN i); have h3 := abs_le.1 (h.dζ' i); have h7 := abs_le.1 (h.Z i)
  have h4 : x.D K pr i * (x.N pr i / x.D K pr i - y.N pr i / y.D K pr i) =
      x.N pr i - y.N pr i - y.N pr i / y.D K pr i * (x.D K pr i - y.D K pr i) := by
    have : x.D K pr i ≠ 0 := by linarith
    have : y.D K pr i ≠ 0 := by linarith
    field_simp; ring
  have h5 : |x.N pr i / x.D K pr i - y.N pr i / y.D K pr i| ≤ 3800000 * (Q * Δ) := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra hc <;> nlinarith
  have h6 := abs_le.1 h5
  rw [show x.rz K pr i - y.rz K pr i = -(x.ζ K i - y.ζ K i) -
    m * (x.N pr i / x.D K pr i - y.N pr i / y.D K pr i + (x.Z i - y.Z i)) by unfold Pt.rz; ring]
  unfold m; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem drP (i : ι) : |x.rP i - y.rP i| ≤ 5 * (Q * Δ) := by
  have hK := K_ge h.hS h.hK
  have hQΔ := h.le_QΔ
  have h1 := mul_bd (h.P i) (Pt.E_le hK h.hx h.hxf i)
  have h2 := mul_bd (a := y.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith [h.hy.P_ge i], h.hy.P_le i⟩) (h.dE i)
  have h5 := abs_le.1 (h.P i)
  rw [show x.rP i - y.rP i = c * ((x.P i - y.P i) * x.E i + y.P i * (x.E i - y.E i)) - (x.P i - y.P i) by
    unfold Pt.rP; ring]
  unfold c; exact abs_le.2 ⟨by linarith, by linarith⟩

end Compare

/-! ## The slow variables of the true model in logarithmic coordinates -/

namespace Pt

variable {ι : Type*} (K : ℝ) (pr : ι → ι) (x : Pt ι)

/-- `(log ζ, 20 log P)`; these numbers follow the limit model. -/
noncomputable def slow : ι ⊕ ι → ℝ := logs (x.ζ K) x.P
/-- `(log v, 20 log P)`; these numbers are the unknowns of Newton's method. -/
noncomputable def start : ι ⊕ ι → ℝ := logs x.v x.P
/-- The remainder in logarithmic coordinates. -/
noncomputable def R : ι ⊕ ι → ℝ
  | .inl j => x.rz K pr j / x.ζ K j / K
  | .inr j => 20 * (x.rP j / x.P j) / K

variable {K pr x}

theorem start_near (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι ⊕ ι) :
    |x.slow K i - x.start i| ≤ 1 / 10 ^ 20 := by
  rcases i with j | j
  · have h1 := small hK ((E_le hK h hf j).trans (by norm_num))
    refine (log_close (β := 7 / 100) (by norm_num) (by linarith [ζ_bd hK h hf j]) (by linarith [h.v_ge j])
      (A := 1 / 10 ^ 24) (by rw [ζ_eq, add_sub_cancel_left]; exact h1)).trans (by norm_num)
  · simp [slow, start, logs]

theorem R_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι ⊕ ι) : |x.R K pr i| ≤ 100000 / K := by
  have h0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  rcases i with j | j <;> simp only [R] <;> rw [abs_div, abs_of_pos h0] <;>
    refine div_le_div_of_nonneg_right ?_ h0.le
  · have h1 := ζ_bd hK h hf j
    rw [abs_div, abs_of_pos (a := x.ζ K j) (by linarith), div_le_iff₀ (by linarith)]
    linarith [rz_le hK h hf j]
  · have h1 := h.P_ge j
    rw [abs_mul, abs_div, abs_of_pos (a := x.P j) (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 20),
      ← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith [rP_le hK h hf j]

end Pt

namespace Compare

variable {ι : Type*} {K S Q Δ : ℝ} {pr : ι → ι} {x y : Pt ι} (h : Compare K S Q Δ pr x y)
include h

theorem dstart (i : ι ⊕ ι) : |x.slow K i - x.start i - (y.slow K i - y.start i)| ≤ Δ / 10 ^ 8 := by
  have hK := K_ge h.hS h.hK
  have h0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  have hQΔ := h.le_QΔ
  have hΔ := h.hΔ
  rcases i with j | j
  · have fact : ∀ {x : Pt ι}, x.Slow K pr → x.Fast → 9 / 10 ≤ 1 + x.E j / x.v j / K ∧
        x.slow K (.inl j) - x.start (.inl j) = log (1 + x.E j / x.v j / K) := fun {x} hx hf => by
      have h1 := hx.v_ge j; have h2 := Pt.ζ_bd hK hx hf j
      have h3 : |x.E j / x.v j| ≤ 400 := by
        rw [abs_div, abs_of_pos (a := x.v j) (by linarith), div_le_iff₀ (by linarith)]
        linarith [Pt.E_le hK hx hf j]
      refine ⟨by linarith [abs_le.1 (small hK (h3.trans (by norm_num)))], ?_⟩
      simp only [Pt.slow, Pt.start, logs]
      rw [← log_div (by linarith) (by linarith)]; congr 1
      rw [Pt.ζ_eq]; field_simp
    obtain ⟨a1, a2⟩ := fact h.hx h.hxf; obtain ⟨b1, b2⟩ := fact h.hy h.hyf
    rw [a2, b2]
    have h1 := div_diff (β := 75 / 1000) (by norm_num) (h.hx.v_ge j) (h.hy.v_ge j) (h.dE j)
      (Pt.E_le hK h.hy h.hyf j) (h.v j)
    have h2 := small_diff h.hS h.hK h.hΔ.le h.hQ' (a := 1000 * (x.E j / x.v j - y.E j / y.v j))
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]; linarith)
    refine (log_close (β := 9 / 10) (by norm_num) a1 b1 (A := Δ / 10 ^ 6 / 1000) ?_).trans (by linarith)
    rw [show 1 + x.E j / x.v j / K - (1 + y.E j / y.v j / K) =
      1000 * (x.E j / x.v j - y.E j / y.v j) / K / 1000 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    linarith
  · simp only [Pt.slow, Pt.start, logs, sub_self, abs_zero]; positivity

theorem dR (i : ι ⊕ ι) : |x.R K pr i - y.R K pr i| ≤ 12000000 * (Q * Δ) / K := by
  have hK := K_ge h.hS h.hK
  have h0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  have hQΔ := h.le_QΔ
  have hΔ := h.hΔ
  rcases i with j | j <;> simp only [Pt.R] <;> rw [← sub_div, abs_div, abs_of_pos h0] <;>
    refine div_le_div_of_nonneg_right ?_ h0.le
  · exact (div_diff (β := 749 / 10000) (by norm_num) (by linarith [Pt.ζ_bd hK h.hx h.hxf j])
      (by linarith [Pt.ζ_bd hK h.hy h.hyf j]) (h.drz j) (Pt.rz_le hK h.hy h.hyf j) (h.dζ' j)).trans (by linarith)
  · have h1 := div_diff (β := 9 / 10) (by norm_num) (h.hx.P_ge j) (h.hy.P_ge j) (h.drP j)
      (Pt.rP_le hK h.hy h.hyf j) (h.P j)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]; linarith

end Compare

/-- The slow variables of the true model solve the limit model up to the remainder. -/
theorem IsTraj.slow {ι : Type*} {pr : ι → ι} {K τ : ℝ} {x : ℝ → Pt ι} (hx : IsTraj K pr τ x) (hK : 10 ^ 32 ≤ K)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsl : (x s).Slow K pr) (hf : (x s).Fast) (i : ι ⊕ ι) :
    HasDerivWithinAt (fun s => (x s).slow K i) (τ * h pr ((x s).slow K) i + τ * (x s).R K pr i) (Ici 0) s := by
  have h0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  have hζ : ∀ j, 0 < (x s).ζ K j := fun j => by linarith [Pt.ζ_bd hK hsl hf j]
  have hP : ∀ j, 0 < (x s).P j := fun j => by linarith [hsl.P_ge j]
  rw [show (x s).slow K = logs ((x s).ζ K) (x s).P from rfl, h_logs_of_pos hζ hP]
  rcases i with j | j
  · refine ((hx.ζ s hs j).log (hζ j).ne').congr_deriv ?_
    have := (hζ j).ne'; have := (hζ (pr j)).ne'; have := (hP (pr j)).ne'
    rw [Pt.ζ_rhs hK hsl hf]; simp only [rhs, Pt.R, Pt.D]; field_simp
  · refine (((hx.P s hs j).log (hP j).ne').const_mul 20).congr_deriv ?_
    have := (hP j).ne'
    rw [Pt.fP_eq]; simp only [rhs, Pt.R]; field_simp

end SIRS.FatalNetwork.Counterexample
