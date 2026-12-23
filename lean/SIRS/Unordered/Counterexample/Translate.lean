module

public import SIRS.Unordered.Counterexample.Remainder
public import SIRS.Unordered.Counterexample.Certificate

/-!
# The true model in the coordinates of the limit model

This file translates the true model into the coordinates of the limit model: `IsTraj.slow` is the limit
model with a remainder `R`, `Pt.R_le` and `Compare.dR` bound the remainder, and `bootstrap` is the argument
by continuity that is used in the next file.
-/

@[expose] public section

open Set Filter Topology Real

namespace SIRS.Unified.Unordered.Counterexample

/-! ## Tools -/

theorem log_close {a b β A : ℝ} (hβ : 0 < β) (ha : β ≤ a) (hb : β ≤ b) (h : |a - b| ≤ A) :
    |log a - log b| ≤ A / β := by
  have key : ∀ {x y : ℝ}, β ≤ x → β ≤ y → |x - y| ≤ A → log x - log y ≤ A / β := fun {x y} hx hy hxy => by
    have hx0 := hβ.trans_le hx; have hy0 := hβ.trans_le hy
    rw [← log_div hx0.ne' hy0.ne']
    refine (log_le_sub_one_of_pos (div_pos hx0 hy0)).trans ?_
    rw [div_sub_one hy0.ne']
    exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hxy) hy0.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) hβ hy)
  exact abs_le.2 ⟨by linarith [key hb ha (abs_sub_comm a b ▸ h)], key ha hb h⟩

theorem exp_close {a b B r : ℝ} (ha : 0 < a) (hb : 0 < b) (hB : b ≤ B) (h : |log a - log b| ≤ r)
    (h1 : |log a - log b| ≤ 1) : |a - b| ≤ 2 * B * r := by
  have h2 : a - b = b * (exp (log a - log b) - 1) := by
    rw [exp_sub, exp_log ha, exp_log hb]; field_simp
  rw [h2, abs_mul, abs_of_pos hb]
  have h3 := (abs_exp_sub_one_le h1).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  calc _ ≤ B * (2 * r) := mul_le_mul hB h3 (abs_nonneg _) (hb.le.trans hB)
    _ = _ := by ring

theorem div_diff {a₁ a₂ b₁ b₂ β A B C : ℝ} (hβ : 0 < β) (h₁ : β ≤ b₁) (h₂ : β ≤ b₂) (hA : |a₁ - a₂| ≤ A)
    (hB : |a₂| ≤ B) (hC : |b₁ - b₂| ≤ C) : |a₁ / b₁ - a₂ / b₂| ≤ A / β + B / β * (C / β) := by
  have h1 := hβ.trans_le h₁; have h2 := hβ.trans_le h₂
  have e : a₁ / b₁ - a₂ / b₂ = (a₁ - a₂) / b₁ - a₂ / b₂ * ((b₁ - b₂) / b₁) := by field_simp; ring
  have q : ∀ {a b M : ℝ}, β ≤ b → |a| ≤ M → |a / b| ≤ M / β := fun {a b M} hb ha => by
    rw [abs_div, abs_of_pos (hβ.trans_le hb)]
    exact (div_le_div_of_nonneg_right ha (hβ.trans_le hb).le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans ha) hβ hb)
  have h3 := abs_le.1 (q h₁ hA); have h4 := mul_bd (q h₂ hB) (q h₁ hC)
  rw [e]; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If finitely many continuous functions start in a closed box, and staying in the closed box up to time `T`
implies being in the open box at time `T`, then they stay in the box. -/
theorem bootstrap {κ : Type*} [Finite κ] {f : κ → ℝ → ℝ} {b : κ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc 0 1))
    (h0 : ∀ i, |f i 0| ≤ b i)
    (H : ∀ T ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 T, ∀ i, |f i s| ≤ b i) → ∀ i, |f i T| < b i) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, |f i s| ≤ b i := by
  by_contra! hc
  obtain ⟨s, hs, i, hi⟩ := hc
  set B : Set ℝ := ⋃ i, {s ∈ Icc (0 : ℝ) 1 | b i ≤ |f i s|} with hB
  have hBc : IsCompact B := isCompact_iUnion fun i =>
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const (hf i).abs) fun _ h => h.1
  obtain ⟨T, hT, hmin⟩ := hBc.exists_isLeast ⟨s, mem_iUnion.2 ⟨i, hs, hi.le⟩⟩
  obtain ⟨j, hT1, hj⟩ := mem_iUnion.1 hT
  have hlt : ∀ s ∈ Ico 0 T, ∀ i, |f i s| ≤ b i := fun s h i => by
    by_contra! hc
    exact (hmin (mem_iUnion.2 ⟨i, ⟨h.1, h.2.le.trans hT1.2⟩, hc.le⟩)).not_gt h.2
  have hle : ∀ s ∈ Icc 0 T, ∀ i, |f i s| ≤ b i := by
    rcases hT1.1.eq_or_lt with h | h
    · intro s hs i
      have : s = 0 := le_antisymm (hs.2.trans h.ge) hs.1
      rw [this]; exact h0 i
    · intro s hs i
      have h1 : IsClosed {s ∈ Icc 0 T | |f i s| ≤ b i} :=
        isClosed_Icc.isClosed_le ((hf i).mono (Icc_subset_Icc_right hT1.2)).abs continuousOn_const
      have h2 : closure (Ico 0 T) ⊆ {s ∈ Icc 0 T | |f i s| ≤ b i} :=
        h1.closure_subset_iff.2 fun s h => ⟨Ico_subset_Icc_self h, hlt s h i⟩
      rw [closure_Ico h.ne] at h2
      exact (h2 hs).2
  exact (H T hT1 hle j).not_ge hj

/-! ## The slow variables of the true model in logarithmic coordinates -/

namespace Pt

variable {ι : Type*} (K : ℝ) (pr : ι → ι) (x : Pt ι)

/-- `(log ζ, 20 log P)`; these numbers follow the limit model. -/
noncomputable def slow : ι ⊕ ι → ℝ := logs (x.ζ K) x.P
/-- `(log u, 20 log P)`; these numbers are the unknowns of Newton's method. -/
noncomputable def start : ι ⊕ ι → ℝ := logs x.u x.P
/-- The remainder in logarithmic coordinates. -/
noncomputable def R : ι ⊕ ι → ℝ
  | .inl j => x.rz K pr j / x.ζ K j / K
  | .inr j => 20 * (x.rP K j / x.P j) / K

variable {K pr x}

theorem start_near (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι ⊕ ι) :
    |x.slow K i - x.start i| ≤ 1 / 10 ^ 20 := by
  rcases i with j | j
  · have h1 := small hK ((E_le hK h hf j).1.trans (by norm_num))
    refine (log_close (β := 7 / 100) (by norm_num) (by linarith [ζ_bd hK h hf j]) (by linarith [h.u_ge j])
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
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have hΔ := h.hΔ
  rcases i with j | j
  · have fact : ∀ {x : Pt ι}, x.Slow K pr → x.Fast → 9 / 10 ≤ 1 + x.E K j / x.u j / K ∧
        x.slow K (.inl j) - x.start (.inl j) = log (1 + x.E K j / x.u j / K) := fun {x} hx hf => by
      have h1 := hx.u_ge j; have h2 := Pt.ζ_bd hK hx hf j
      have h3 : |x.E K j / x.u j| ≤ 200 := by
        rw [abs_div, abs_of_pos (a := x.u j) (by linarith), div_le_iff₀ (by linarith)]
        linarith [(Pt.E_le hK hx hf j).1]
      refine ⟨by linarith [abs_le.1 (small hK (h3.trans (by norm_num)))], ?_⟩
      simp only [Pt.slow, Pt.start, logs]
      rw [← log_div (by linarith) (by linarith)]; congr 1
      rw [Pt.ζ_eq]; field_simp
    obtain ⟨a1, a2⟩ := fact h.hx h.hxf; obtain ⟨b1, b2⟩ := fact h.hy h.hyf
    rw [a2, b2]
    have h1 := div_diff (β := 75 / 1000) (by norm_num) (h.hx.u_ge j) (h.hy.u_ge j) (h.dE j).1
      (Pt.E_le hK h.hy h.hyf j).1 (h.u j)
    have h2 := small_diff h.hS h.hK h.hΔ.le h.hQ' (a := 1000 * (x.E K j / x.u j - y.E K j / y.u j))
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]; linarith)
    refine (log_close (β := 9 / 10) (by norm_num) a1 b1 (A := Δ / 10 ^ 6 / 1000) ?_).trans (by linarith)
    rw [show 1 + x.E K j / x.u j / K - (1 + y.E K j / y.u j / K) =
      1000 * (x.E K j / x.u j - y.E K j / y.u j) / K / 1000 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    linarith
  · simp only [Pt.slow, Pt.start, logs, sub_self, abs_zero]; positivity

theorem dR (i : ι ⊕ ι) : |x.R K pr i - y.R K pr i| ≤ 12000000 * (Q * Δ) / K := by
  have hK := K_ge h.hS h.hK
  have h0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  have hQΔ : Δ ≤ Q * Δ := le_mul_of_one_le_left h.hΔ.le h.hQ
  have hΔ := h.hΔ
  rcases i with j | j <;> simp only [Pt.R] <;> rw [← sub_div, abs_div, abs_of_pos h0] <;>
    refine div_le_div_of_nonneg_right ?_ h0.le
  · have h1 := abs_le.1 (h.dζ j); have h2 := abs_le.1 (h.u j)
    have h3 : 800 * (Q * Δ) / K ≤ Δ / 10 ^ 6 := (le_abs_self _).trans
      (small_diff h.hS h.hK h.hΔ.le h.hQ' (by rw [abs_of_pos (by linarith)]; linarith))
    refine (div_diff (β := 749 / 10000) (by norm_num) (by linarith [Pt.ζ_bd hK h.hx h.hxf j])
      (by linarith [Pt.ζ_bd hK h.hy h.hyf j]) (h.drz j) (Pt.rz_le hK h.hy h.hyf j) (C := 11 / 10 * Δ)
      (abs_le.2 ⟨by linarith, by linarith⟩)).trans (by linarith)
  · have h1 := div_diff (β := 9 / 10) (by norm_num) (h.hx.P_ge j) (h.hy.P_ge j) (h.drP j)
      (Pt.rP_le hK h.hy h.hyf j) (h.P j)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]; linarith

end Compare

theorem h_logs_of_pos {ι : Type*} {pr : ι → ι} {z q : ι → ℝ} (hz : ∀ j, 0 < z j) (hq : ∀ j, 0 < q j) :
    h pr (logs z q) = rhs pr z q := by
  have h1 : (fun j => exp (logs z q (.inl j))) = z := funext fun j => exp_log (hz j)
  have h2 : (fun j => exp (logs z q (.inr j) / 20)) = q := funext fun j => by
    simp only [logs]; rw [mul_div_cancel_left₀ _ (by norm_num : (20 : ℝ) ≠ 0)]; exact exp_log (hq j)
  unfold h; rw [h1, h2]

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

end SIRS.Unified.Unordered.Counterexample
