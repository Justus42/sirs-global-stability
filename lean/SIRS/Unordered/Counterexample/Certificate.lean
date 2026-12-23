module

public import SIRS.Unordered.Counterexample.Limit
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.BigOperators.Field

/-!
# What has to be computed in the limit model

`Certificate` lists all the numerical facts about the limit model that the counterexample needs: an
approximate wave `(z, q)` over one step, an approximate derivative `V` of the step with respect to its start,
and an approximate inverse `A` of the matrix `M` of Newton's method. All conditions are inequalities between
rational expressions of the data. `linearise` is the only consequence for the dynamics: the difference of
two solutions is `V` times the difference of the starts, up to a small error.
-/

@[expose] public section

open Set Filter Topology Real

namespace SIRS.Unified.Unordered.Counterexample

/-- The matrix of Newton's method: unknowns are the start and the duration `τ` of the step; the equations say
that the end is the start of the preceding pair, and one more equation fixes the phase. -/
def newtonMatrix {ι : Type*} [DecidableEq ι] (pr : ι → ι) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (w ℓ : ι ⊕ ι → ℝ) : Matrix ((ι ⊕ ι) ⊕ Unit) ((ι ⊕ ι) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (V - Matrix.of fun i j => if Sum.map pr pr i = j then 1 else 0)
    (Matrix.of fun i _ => w i) (Matrix.of fun _ j => ℓ j) 0

/-- **The certificate.** Time runs from `0` to `1`; derivatives are right derivatives, so the curves may be
glued from polynomials. `pr` is the preceding pair. -/
structure Certificate (ι : Type*) [Fintype ι] [DecidableEq ι] (pr : Equiv.Perm ι) where
  /-- Duration of the step. -/
  τ : ℝ
  /-- The wave: `ζ = z`, `P = q`, with their derivatives. -/
  (z q z' q' : ℝ → ι → ℝ)
  /-- The derivative of the solution with respect to the start, in the coordinates `log ζ`, `20 log P`. -/
  (V V' : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  /-- The equation that fixes the phase. -/
  ℓ : ι ⊕ ι → ℝ
  /-- The approximate inverse. -/
  A : Matrix ((ι ⊕ ι) ⊕ Unit) ((ι ⊕ ι) ⊕ Unit) ℝ
  τ_near : |τ - 1| ≤ 1 / 10 ^ 4
  z_cont : ∀ j, ContinuousOn (fun s => z s j) (Icc 0 1)
  q_cont : ∀ j, ContinuousOn (fun s => q s j) (Icc 0 1)
  V_cont : ∀ i j, ContinuousOn (fun s => V s i j) (Icc 0 1)
  z_deriv : ∀ s ∈ Ico (0 : ℝ) 1, ∀ j, HasDerivWithinAt (fun s => z s j) (z' s j) (Ici s) s
  q_deriv : ∀ s ∈ Ico (0 : ℝ) 1, ∀ j, HasDerivWithinAt (fun s => q s j) (q' s j) (Ici s) s
  V_deriv : ∀ s ∈ Ico (0 : ℝ) 1, ∀ i j, HasDerivWithinAt (fun s => V s i j) (V' s i j) (Ici s) s
  range : ∀ s ∈ Icc (0 : ℝ) 1, InRange (z s) (q s)
  /-- The wave solves the limit model up to `10⁻¹³`. -/
  z_defect : ∀ s ∈ Ico (0 : ℝ) 1, ∀ j, |z' s j / z s j - τ * rhs pr (z s) (q s) (.inl j)| ≤ 1 / 10 ^ 13
  q_defect : ∀ s ∈ Ico (0 : ℝ) 1, ∀ j, |20 * (q' s j / q s j) - τ * rhs pr (z s) (q s) (.inr j)| ≤ 1 / 10 ^ 13
  /-- After the step every pair is where the preceding pair was. -/
  z_close : ∀ j, |z 1 j - z 0 (pr j)| ≤ 5 / 10 ^ 15
  q_close : ∀ j, |q 1 j - q 0 (pr j)| ≤ 4 / 10 ^ 15
  /-- Speed of the wave. -/
  speed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, |rhs pr (z s) (q s) i| ≤ 3 / 2
  /-- Perturbations grow at most at the rate `8 / 5`. -/
  rate : ∀ s ∈ Ico (0 : ℝ) 1, ∀ j, τ * (m * (21 / 20 / (q s (pr j) * z s (pr j)) - 1 / z s j)) ≤ 8 / 5
  V_zero : V 0 = 1
  V_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∑ j, |V s i j| ≤ 26 / 10
  /-- `V` solves the linearised model up to `10⁻⁵`. -/
  V_defect : ∀ s ∈ Ico (0 : ℝ) 1, ∀ i,
    ∑ j, |V' s i j - τ * lin pr (z s) (q s) (fun k => V s k j) i| ≤ 1 / 10 ^ 5
  A_le : ∀ i, ∑ j, |A i j| ≤ 3600
  A_inv : ∀ i, ∑ j, |(1 - A * newtonMatrix pr (V 1) (rhs pr (z 1) (q 1)) ℓ) i j| ≤ 1 / 5
  /-- The wave is not constant. -/
  not_const : ∃ i j, z 0 i * (101 / 100) ≤ z 0 j

/-- The ring of the counterexample: `200` pairs, and `prev j = j - 1` is the preceding one. -/
def prev : Equiv.Perm (Fin 200) := Equiv.subRight 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pr : Equiv.Perm ι}

omit [DecidableEq ι] in
/-- A row of a matrix applied to a small vector. -/
theorem abs_sum_le {κ : Type*} [Fintype κ] {a v : κ → ℝ} {R D : ℝ} (ha : ∑ j, |a j| ≤ R) (hv : ∀ j, |v j| ≤ D)
    (hD : 0 ≤ D) : |∑ j, a j * v j| ≤ R * D := by
  calc _ ≤ ∑ j, |a j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |a j| * D := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |a j|) * D := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha hD

omit [DecidableEq ι] in
theorem lin_sum (z q : ι → ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (v : ι ⊕ ι → ℝ) (i : ι ⊕ ι) :
    lin pr z q (fun k => ∑ j, V k j * v j) i = ∑ j, lin pr z q (fun k => V k j) i * v j := by
  rcases i with a | a <;> simp only [lin, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;> exact Finset.sum_congr rfl fun j _ => by ring

namespace Certificate

variable (C : Certificate ι pr)

/-- The wave in logarithmic coordinates. -/
noncomputable def X (s : ℝ) : ι ⊕ ι → ℝ := logs (C.z s) (C.q s)

/-- Its derivative. -/
noncomputable def X' (s : ℝ) : ι ⊕ ι → ℝ
  | .inl j => C.z' s j / C.z s j
  | .inr j => 20 * (C.q' s j / C.q s j)

/-- Its speed according to the limit model. -/
noncomputable def w (s : ℝ) : ι ⊕ ι → ℝ := rhs pr (C.z s) (C.q s)

theorem h_X {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : h pr (C.X s) = C.w s := h_logs (C.range s hs)

theorem X_defect {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (i : ι ⊕ ι) : |C.X' s i - C.τ * C.w s i| ≤ 1 / 10 ^ 13 := by
  rcases i with j | j
  exacts [C.z_defect s hs j, C.q_defect s hs j]

theorem X_cont (i : ι ⊕ ι) : ContinuousOn (fun s => C.X s i) (Icc 0 1) := by
  rcases i with j | j
  · exact (C.z_cont j).log fun s hs => by linarith [(C.range s hs).z_ge j]
  · exact continuousOn_const.mul ((C.q_cont j).log fun s hs => by linarith [(C.range s hs).q_ge j])

theorem X_deriv {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (i : ι ⊕ ι) :
    HasDerivWithinAt (fun s => C.X s i) (C.X' s i) (Ici s) s := by
  have hr := C.range s (Ico_subset_Icc_self hs)
  rcases i with j | j
  · exact (C.z_deriv s hs j).log (by linarith [hr.z_ge j])
  · exact ((C.q_deriv s hs j).log (by linarith [hr.q_ge j])).const_mul 20

theorem w_cont (i : ι ⊕ ι) : ContinuousOn (fun s => C.w s i) (Icc 0 1) := by
  have hz : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, C.z s j ≠ 0 := fun j s hs => by linarith [(C.range s hs).z_ge j]
  have hq : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, C.q s j ≠ 0 := fun j s hs => by linarith [(C.range s hs).q_ge j]
  rcases i with j | j
  · exact continuousOn_const.mul ((continuousOn_const.div (C.z_cont j) (hz j)).sub (continuousOn_const.div
      ((C.q_cont (pr j)).mul (C.z_cont (pr j))) fun s hs => mul_ne_zero (hq _ s hs) (hz _ s hs)))
  · exact continuousOn_const.mul ((continuousOn_const.div (C.q_cont j) (hq j)).sub (C.z_cont j))

/-- The speed solves the linearised equation. -/
theorem w_deriv {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (i : ι ⊕ ι) :
    HasDerivWithinAt (fun s => C.w s i) (lin pr (C.z s) (C.q s) (C.X' s) i) (Ici s) s := by
  have hr := C.range s (Ico_subset_Icc_self hs)
  have hz : ∀ j, C.z s j ≠ 0 := fun j => by linarith [hr.z_ge j]
  have hq : ∀ j, C.q s j ≠ 0 := fun j => by linarith [hr.q_ge j]
  rcases i with j | j
  · have h1 := (hasDerivWithinAt_const s (Ici s) (1 : ℝ)).div (C.z_deriv s hs j) (hz j)
    have h2 := (hasDerivWithinAt_const s (Ici s) (1 : ℝ)).div
      ((C.q_deriv s hs (pr j)).mul (C.z_deriv s hs (pr j))) (mul_ne_zero (hq _) (hz _))
    refine ((h1.sub h2).const_mul m).congr_deriv ?_
    have := hz j; have := hz (pr j); have := hq (pr j)
    simp only [lin, X', Pi.mul_apply]; field_simp; ring
  · have h1 := (hasDerivWithinAt_const s (Ici s) (1 : ℝ)).div (C.q_deriv s hs j) (hq j)
    refine ((h1.sub (C.z_deriv s hs j)).const_mul (20 * c)).congr_deriv ?_
    have := hz j; have := hq j
    simp only [lin, X']; field_simp; ring

/-- What `V` and the speed predict for a change `v` of the start and `t` of the duration. -/
noncomputable def pred (v : ι ⊕ ι → ℝ) (t : ℝ) (s : ℝ) (i : ι ⊕ ι) : ℝ := ∑ j, C.V s i j * v j + t * (s * C.w s i)

theorem pred_le {v : ι ⊕ ι → ℝ} {t D : ℝ} (hv : ∀ i, |v i| ≤ D) (ht : |t| ≤ D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (i : ι ⊕ ι) : |C.pred v t s i| ≤ 41 / 10 * D := by
  have hD := (abs_nonneg t).trans ht
  have h1 := abs_le.1 (abs_sum_le (C.V_le s hs i) hv hD)
  have h2 := mul_bd (abs_le.2 ⟨by linarith [hs.1], hs.2⟩) (C.speed s hs i)
  have h3 := mul_bd ht (abs_le.2 h2)
  change |_ + _ * (s * rhs pr (C.z s) (C.q s) i)| ≤ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Linearisation.** `X₁` and `X₂` solve the limit model with durations `τ₁`, `τ₂` up to `ρ₁`, `ρ₂` and stay
within `t` of the wave and within `d` of each other. Then their difference is what `pred` says, up to
`5 (g₀ + b s + G s)`. -/
theorem linearise {T : ℝ} (hT : T ≤ 1) {X₁ X₂ ρ₁ ρ₂ : ℝ → ι ⊕ ι → ℝ} {τ₁ τ₂ t d D g₀ b : ℝ} {G r : ℝ → ℝ}
    {v : ι ⊕ ι → ℝ} (ht : t ≤ 1 / 2) (hg0 : 0 ≤ g₀) (hb0 : 0 ≤ b)
    (c₁ : ∀ i, ContinuousOn (fun s => X₁ s i) (Icc 0 T)) (c₂ : ∀ i, ContinuousOn (fun s => X₂ s i) (Icc 0 T))
    (d₁ : ∀ s ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => X₁ s i) (τ₁ * h pr (X₁ s) i + ρ₁ s i) (Ici s) s)
    (d₂ : ∀ s ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => X₂ s i) (τ₂ * h pr (X₂ s) i + ρ₂ s i) (Ici s) s)
    (t₁ : ∀ s ∈ Ico 0 T, ∀ i, |X₁ s i - C.X s i| ≤ t) (t₂ : ∀ s ∈ Ico 0 T, ∀ i, |X₂ s i - C.X s i| ≤ t)
    (hd : ∀ s ∈ Ico 0 T, ∀ i, |X₁ s i - X₂ s i| ≤ d) (hv : ∀ i, |v i| ≤ D) (hτ : |τ₁ - τ₂| ≤ D)
    (hτ₁ : |τ₁ - C.τ| ≤ 5 / 10 ^ 8) (h0 : ∀ i, |X₁ 0 i - X₂ 0 i - v i| ≤ g₀)
    (hρ : ∀ s ∈ Ico 0 T, ∀ i, |ρ₁ s i - ρ₂ s i| ≤ r s) (hG : ∀ s, HasDerivAt G (r s) s) (hG0 : G 0 = 0)
    (hG' : ∀ s ∈ Icc 0 T, 0 ≤ G s)
    (hb : 5 / 10 ^ 8 * (54 / 10 * d + 12 * (t * d)) + 1001 / 1000 * (12 * (t * d)) + D * (54 / 10 * t + 12 * (t * t)) +
      1 / 10 ^ 5 * D + D * (54 / 10 * (1 / 10 ^ 13)) < b) :
    ∀ s ∈ Icc 0 T, ∀ i, |X₁ s i - X₂ s i - C.pred v (τ₁ - τ₂) s i| ≤ 5 * (g₀ + b * s + G s) := by
  have hsub : ∀ s ∈ Ico 0 T, s ∈ Ico (0 : ℝ) 1 := fun s h => ⟨h.1, h.2.trans_le hT⟩
  have hsub' : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hT
  have hD : 0 ≤ D := (abs_nonneg _).trans hτ
  have hτC := abs_le.1 C.τ_near
  set e : ι ⊕ ι → ℝ → ℝ := fun i s => X₁ s i - X₂ s i - C.pred v (τ₁ - τ₂) s i with he
  set e' : ι ⊕ ι → ℝ → ℝ := fun i s => τ₁ * h pr (X₁ s) i + ρ₁ s i - (τ₂ * h pr (X₂ s) i + ρ₂ s i) -
    (∑ j, C.V' s i j * v j + (τ₁ - τ₂) * (1 * C.w s i + s * lin pr (C.z s) (C.q s) (C.X' s) i)) with he'
  have hed : ∀ i, ∀ s ∈ Ico 0 T, HasDerivWithinAt (e i) (e' i s) (Ici s) s := fun i s hs => by
    refine ((d₁ s hs i).sub (d₂ s hs i)).sub (HasDerivWithinAt.add ?_ ?_)
    · exact HasDerivWithinAt.fun_sum fun j _ => (C.V_deriv s (hsub s hs) i j).mul_const (v j)
    · exact ((hasDerivWithinAt_id s _).mul (C.w_deriv (hsub s hs) i)).const_mul _
  have key := growth (pr := pr) (T := T) (τ := C.τ) (z := C.z) (q := C.q) (e := e)
    (β := fun i s => e' i s - C.τ * lin pr (C.z s) (C.q s) (fun k => e k s) i)
    (g := fun s => g₀ + b * s + G s) (g' := fun s => b + r s) hT (by linarith) (by linarith)
    (fun s hs => C.range s (Ico_subset_Icc_self (hsub s hs))) (fun s hs => C.rate s (hsub s hs)) ?_
    (fun i s hs => (hed i s hs).congr_deriv (by ring)) ?_ (fun s => ?_) ?_ ?_
  · exact fun s hs i => key s hs i
  · refine fun i => ((c₁ i).sub (c₂ i)).sub (ContinuousOn.add ?_ ?_)
    · exact continuousOn_finsetSum _ fun j _ => ((C.V_cont i j).mono hsub').mul continuousOn_const
    · exact continuousOn_const.mul (continuousOn_id.mul ((C.w_cont i).mono hsub'))
  · intro i s hs
    have hs1 := hsub s hs
    have hr := C.range s (Ico_subset_Icc_self hs1)
    have t0 : 0 ≤ t := (abs_nonneg _).trans (t₁ s hs i)
    have p1 := taylor (pr := pr) hr ht (t₁ s hs) (t₂ s hs) (hd s hs)
    have p2 := taylor (pr := pr) (Y := C.X s) hr ht (t₂ s hs) (fun i => by simpa [X] using t0) (t₂ s hs)
    have p3 := lin_le (pr := pr) hr (hd s hs)
    have p4 := lin_le (pr := pr) hr (t₂ s hs)
    have p5 := lin_le (pr := pr) hr (fun i => C.X_defect hs1 i) i
    have q1 : |h pr (X₁ s) i - h pr (X₂ s) i| ≤ 54 / 10 * d + 12 * (t * d) := by
      have a1 := abs_le.1 (p1 i); have a2 := abs_le.1 (p3 i); exact abs_le.2 ⟨by linarith, by linarith⟩
    have q2 : |h pr (X₂ s) i - C.w s i| ≤ 54 / 10 * t + 12 * (t * t) := by
      rw [← C.h_X (Ico_subset_Icc_self hs1)]
      have a1 := abs_le.1 (p2 i); have a2 := abs_le.1 (p4 i); exact abs_le.2 ⟨by linarith, by linarith⟩
    have r1 := mul_bd hτ₁ q1
    have r2 := mul_bd (a := C.τ) (A := 1001 / 1000) (abs_le.2 ⟨by linarith, by linarith⟩) (p1 i)
    have r3 := mul_bd hτ q2
    have r4 := abs_le.1 (abs_sum_le (C.V_defect s hs1 i) hv hD)
    have r5 := mul_bd (a := s) (A := 1) (abs_le.2 ⟨by linarith [hs1.1], hs1.2.le⟩) p5
    have r6 := mul_bd hτ (abs_le.2 r5)
    have r7 := abs_le.1 (hρ s hs i)
    have s1 : lin pr (C.z s) (C.q s) (fun k => e k s) i =
        lin pr (C.z s) (C.q s) (fun k => X₁ s k - X₂ s k) i -
          (∑ j, lin pr (C.z s) (C.q s) (fun k => C.V s k j) i * v j +
            (τ₁ - τ₂) * (s * lin pr (C.z s) (C.q s) (C.w s) i)) := by
      rw [← lin_sum, ← lin_smul, ← lin_smul, ← lin_add, sub_eq_add_neg, ← lin_neg, ← lin_add]
      congr 1
    have s2 : lin pr (C.z s) (C.q s) (fun k => C.X' s k - C.τ * C.w s k) i =
        lin pr (C.z s) (C.q s) (C.X' s) i - C.τ * lin pr (C.z s) (C.q s) (C.w s) i := by
      rw [← lin_smul, sub_eq_add_neg, ← lin_neg, ← lin_add]; congr 1
    have s3 : ∑ j, (C.V' s i j - C.τ * lin pr (C.z s) (C.q s) (fun k => C.V s k j) i) * v j =
        ∑ j, C.V' s i j * v j - C.τ * ∑ j, lin pr (C.z s) (C.q s) (fun k => C.V s k j) i * v j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [s2] at r6; rw [s3] at r4
    have hfin : e' i s - C.τ * lin pr (C.z s) (C.q s) (fun k => e k s) i =
        (τ₁ - C.τ) * (h pr (X₁ s) i - h pr (X₂ s) i) +
        C.τ * (h pr (X₁ s) i - h pr (X₂ s) i - lin pr (C.z s) (C.q s) (fun i => X₁ s i - X₂ s i) i) +
        (τ₁ - τ₂) * (h pr (X₂ s) i - C.w s i) + (ρ₁ s i - ρ₂ s i) -
        (∑ j, C.V' s i j * v j - C.τ * ∑ j, lin pr (C.z s) (C.q s) (fun k => C.V s k j) i * v j) -
        (τ₁ - τ₂) * (s * (lin pr (C.z s) (C.q s) (C.X' s) i - C.τ * lin pr (C.z s) (C.q s) (C.w s) i)) := by
      rw [s1]; simp only [he']; ring
    simp only [hfin]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have h1 : HasDerivAt (fun s : ℝ => b * s) b s := by simpa using (hasDerivAt_id s).const_mul b
    exact (h1.const_add g₀).add (hG s)
  · intro s hs
    have := mul_nonneg hb0 hs.1; have := hG' s hs
    linarith
  · intro i
    simp only [he, pred, C.V_zero]
    simpa [hG0, Matrix.one_apply] using h0 i

end Certificate

end SIRS.Unified.Unordered.Counterexample
