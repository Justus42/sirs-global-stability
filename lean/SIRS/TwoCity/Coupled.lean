module

public import SIRS.Lyapunov

@[expose] public section

/-!
# A Lyapunov function with a coupled logarithm

  `V = ∑ i, [ α i / 2 * (x i - x* i)² + β i / 2 * (z i - z* i)² ] + h - h* - h* * log (h / h*)`,
  `h = ∑ i, p i * y i`.

Gatti and Como (arXiv:2604.21065, Prop. 2) use this form for `W` of rank one and equal recovery
rates. This file contains the function, its derivative along solutions and its positivity, for any
number of cities. When it decreases for two cities is the subject of `CoupledTheorem.lean`.
-/

open Set

namespace SIRS

variable {ι : Type*} [Fintype ι]

/-- Weights of the coupled function. -/
structure CoupledWeights (ι : Type*) where
  p : ι → ℝ
  α : ι → ℝ
  β : ι → ℝ

/-- All weights are positive. -/
structure CoupledWeights.Pos {ι : Type*} (w : CoupledWeights ι) : Prop where
  p_pos : ∀ i, 0 < w.p i
  α_pos : ∀ i, 0 < w.α i
  β_pos : ∀ i, 0 < w.β i

/-- The weighted total infection `h = ∑ i, p i * y i`. -/
def CoupledWeights.h (w : CoupledWeights ι) (s : State ι) : ℝ := ∑ i, w.p i * s.y i

/-- The coupled function `V`. Only meaningful where `h > 0`, that is `y ≠ 0`. -/
noncomputable def coupledV (w : CoupledWeights ι) (e s : State ι) : ℝ :=
  ∑ i, (w.α i / 2 * (s.x i - e.x i) ^ 2 + w.β i / 2 * (s.z i - e.z i) ^ 2)
    + (w.h s - w.h e - w.h e * Real.log (w.h s / w.h e))

/-- The derivative of `coupledV` along the vector field; note `x' = -(y' + z')`. -/
noncomputable def coupledVdot (P : Params ι) (w : CoupledWeights ι) (e s : State ι) : ℝ :=
  ∑ i, (w.α i * (s.x i - e.x i) * (-(P.dy s i + P.dz s i))
      + w.β i * (s.z i - e.z i) * P.dz s i)
    + (1 - w.h e / w.h s) * ∑ i, w.p i * P.dy s i

/-- "`V` strictly decreases": `V' < 0` at every state with `y ≥ 0`, `y ≠ 0`, except `e`.
Cities without infection are allowed as long as one city is infected. The conditions `0 ≤ x`,
`0 ≤ z` are not needed, so this covers every admissible state with `y ≠ 0`. -/
def CoupledStrictlyDecreasing (P : Params ι) (w : CoupledWeights ι) (e : State ι) : Prop :=
  ∀ s : State ι, (∀ i, 0 ≤ s.y i) → s.y ≠ 0 → s ≠ e → coupledVdot P w e s < 0

theorem CoupledWeights.h_pos {w : CoupledWeights ι} (hp : ∀ i, 0 < w.p i) {s : State ι}
    (hs : ∀ i, 0 ≤ s.y i) (hne : s.y ≠ 0) : 0 < w.h s := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (hs j))
    ⟨i, Finset.mem_univ i, mul_pos (hp i) ((hs i).lt_of_ne' hi)⟩

/-- `coupledVdot` is the time derivative of `coupledV` along every solution while `h > 0`. -/
theorem hasDerivWithinAt_coupledV {P : Params ι} {w : CoupledWeights ι} {e : State ι}
    {u : ℝ → State ι} (hu : P.IsSolution u) (he : 0 < w.h e) {t : ℝ} (ht : 0 ≤ t)
    (hy : 0 < w.h (u t)) :
    HasDerivWithinAt (fun τ => coupledV w e (u τ)) (coupledVdot P w e (u t)) (Ici 0) t := by
  have hyd : ∀ i, HasDerivWithinAt (fun τ => (u τ).y i) (P.dy (u t) i) (Ici 0) t := fun i =>
    (hasDerivWithinAt_pi.1 (hu t ht).fst) i
  have hzd : ∀ i, HasDerivWithinAt (fun τ => (u τ).z i) (P.dz (u t) i) (Ici 0) t := fun i =>
    (hasDerivWithinAt_pi.1 (hu t ht).snd) i
  have hhd : HasDerivWithinAt (fun τ => w.h (u τ)) (∑ i, w.p i * P.dy (u t) i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun i _ => (hyd i).const_mul (w.p i)
  have hlog := (hhd.div_const (w.h e)).log (div_pos hy he).ne'
  unfold coupledV coupledVdot
  refine HasDerivWithinAt.add (HasDerivWithinAt.fun_sum fun i _ => ?_) ?_
  · have hxd : HasDerivWithinAt (fun τ => (u τ).x i) (-(P.dy (u t) i + P.dz (u t) i)) (Ici 0) t :=
      (((hyd i).const_sub 1).sub (hzd i)).congr_deriv (by ring)
    have h := (((hxd.sub_const (e.x i)).pow 2).const_mul (w.α i / 2)).add
      (((hzd i).sub_const (e.z i)).pow 2 |>.const_mul (w.β i / 2))
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  · refine ((hhd.sub_const (w.h e)).sub (hlog.const_mul (w.h e))).congr_deriv ?_
    have h1 := he.ne'
    have h2 := hy.ne'
    field_simp

/-- `V` vanishes at the equilibrium. -/
theorem coupledV_self (w : CoupledWeights ι) {e : State ι} (he : 0 < w.h e) :
    coupledV w e e = 0 := by
  simp [coupledV, div_self he.ne']

/-- The logarithmic part is nonnegative. -/
theorem coupled_log_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a - b - b * Real.log (a / b) := by
  have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  rw [mul_sub, mul_div_cancel₀ _ hb.ne'] at this
  linarith

/-- The logarithmic part vanishes only at `a = b`. -/
theorem coupled_log_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < a - b - b * Real.log (a / b) := by
  have hne : a / b ≠ 1 := fun h => hab ((div_eq_one_iff_eq hb.ne').1 h)
  have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos ha hb) hne) hb
  rw [mul_sub, mul_div_cancel₀ _ hb.ne'] at this
  linarith

/-- `V` is positive at every other state with `h > 0`: a strict minimum at the equilibrium. -/
theorem coupledV_pos {w : CoupledWeights ι} (hw : w.Pos) {e s : State ι} (he : 0 < w.h e)
    (hs : 0 < w.h s) (hne : s ≠ e) : 0 < coupledV w e s := by
  have hterm : ∀ i, 0 ≤ w.α i / 2 * (s.x i - e.x i) ^ 2 + w.β i / 2 * (s.z i - e.z i) ^ 2 :=
    fun i => by
      have h1 := hw.α_pos i
      have h2 := hw.β_pos i
      positivity
  obtain ⟨i, hi⟩ : ∃ i, s.x i ≠ e.x i ∨ s.z i ≠ e.z i := by
    by_contra! hall
    refine hne (Prod.ext (funext fun i => ?_) (funext fun i => (hall i).2))
    have := s.x_add_y_add_z i
    have := e.x_add_y_add_z i
    have := hall i
    change s.y i = e.y i
    linarith
  refine add_pos_of_pos_of_nonneg
    (Finset.sum_pos' (fun i _ => hterm i) ⟨i, Finset.mem_univ i, ?_⟩) (coupled_log_nonneg hs he)
  have h1 := hw.α_pos i
  have h2 := hw.β_pos i
  rcases hi with hx | hz
  · have : 0 < (s.x i - e.x i) ^ 2 := by have := sub_ne_zero.2 hx; positivity
    positivity
  · have : 0 < (s.z i - e.z i) ^ 2 := by have := sub_ne_zero.2 hz; positivity
    positivity

/-- `V` is large where the infection is nearly gone in *all* cities: `V ≥ h* log (h* / h) - h*`.
If only some cities are free of infection, `h` stays positive and `V` stays finite. -/
theorem coupledV_ge {w : CoupledWeights ι} (hw : w.Pos) (e : State ι) {s : State ι}
    (hs : 0 < w.h s) : w.h e * Real.log (w.h e / w.h s) - w.h e ≤ coupledV w e s := by
  have hterm : 0 ≤ ∑ i, (w.α i / 2 * (s.x i - e.x i) ^ 2 + w.β i / 2 * (s.z i - e.z i) ^ 2) :=
    Finset.sum_nonneg fun i _ => by
      have h1 := hw.α_pos i
      have h2 := hw.β_pos i
      positivity
  have hl : Real.log (w.h e / w.h s) = -Real.log (w.h s / w.h e) := by
    rw [← Real.log_inv, inv_div]
  rw [hl]
  unfold coupledV
  linarith

end SIRS
