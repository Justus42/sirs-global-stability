module

public import SIRS.Model

@[expose] public section

/-!
# The candidate Lyapunov function `V` and the statement "`V` decreases"

  `V = ∑ i, [ a i / 2 * (x i - x* i)² + b i / 2 * (z i - z* i)²
              + c i * (y i - y* i - y* i * log (y i / y* i)) ]`

`Vdot` is the derivative of `V` along the vector field, written out by hand;
`hasDerivWithinAt_V` proves that it really is the derivative along solutions.
-/

open Set

namespace SIRS

variable {ι : Type*} [Fintype ι]

/-- Weights of the three parts of `V`. -/
structure Weights (ι : Type*) where
  a : ι → ℝ
  b : ι → ℝ
  c : ι → ℝ

/-- All weights are positive. -/
structure Weights.Pos {ι : Type*} (w : Weights ι) : Prop where
  a_pos : ∀ i, 0 < w.a i
  b_pos : ∀ i, 0 < w.b i
  c_pos : ∀ i, 0 < w.c i

/-- The function `V` with equilibrium `e`. Only meaningful where all `y i` are positive: Lean's
`Real.log 0 = 0` hides that the true `V` is infinite at `y i = 0`. -/
noncomputable def V (w : Weights ι) (e s : State ι) : ℝ :=
  ∑ i, (w.a i / 2 * (s.x i - e.x i) ^ 2 + w.b i / 2 * (s.z i - e.z i) ^ 2
    + w.c i * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i)))

/-- The derivative of `V` along the vector field; note `x' = -(y' + z')`. -/
noncomputable def Vdot (P : Params ι) (w : Weights ι) (e s : State ι) : ℝ :=
  ∑ i, (w.a i * (s.x i - e.x i) * (-(P.dy s i + P.dz s i))
    + w.b i * (s.z i - e.z i) * P.dz s i
    + w.c i * (1 - e.y i / s.y i) * P.dy s i)

/-- "`V` decreases": `V' ≤ 0` at every admissible state with infection in every city.

This does not say that the weights are positive or that `e` is an equilibrium (with all weights
zero it always holds). A theorem that uses it has to state both separately. -/
def VNonincreasing (P : Params ι) (w : Weights ι) (e : State ι) : Prop :=
  ∀ s : State ι, s.Admissible → (∀ i, 0 < s.y i) → Vdot P w e s ≤ 0

/-- "`V` strictly decreases": moreover `V' < 0` away from the equilibrium. -/
def VStrictlyDecreasing (P : Params ι) (w : Weights ι) (e : State ι) : Prop :=
  ∀ s : State ι, s.Admissible → (∀ i, 0 < s.y i) → s ≠ e → Vdot P w e s < 0

/-- At every endemic equilibrium of `P`, some positive weights make `V` nonincreasing. The
numerics in `ZIEL.md` suggest that this *fails* for some rates, so it is only a definition.

Weaker than the name may suggest: it asks for `V' ≤ 0` only, not for `V' < 0` away from the
equilibrium (`VStrictlyDecreasing`), and it holds trivially if `P` has no endemic equilibrium. So it
gives neither convergence nor the existence of an equilibrium. -/
def HasLyapunovWeights (P : Params ι) : Prop :=
  ∀ e, P.IsEndemic e → ∃ w : Weights ι, w.Pos ∧ VNonincreasing P w e

/-- `Vdot` is the time derivative of `V` along every solution, as long as `y` is positive. -/
theorem hasDerivWithinAt_V {P : Params ι} {w : Weights ι} {e : State ι} {u : ℝ → State ι}
    (hu : P.IsSolution u) (he : ∀ i, 0 < e.y i) {t : ℝ} (ht : 0 ≤ t) (hy : ∀ i, 0 < (u t).y i) :
    HasDerivWithinAt (fun τ => V w e (u τ)) (Vdot P w e (u t)) (Ici 0) t := by
  have hyd : ∀ i, HasDerivWithinAt (fun τ => (u τ).y i) (P.dy (u t) i) (Ici 0) t := fun i =>
    (hasDerivWithinAt_pi.1 (hu t ht).fst) i
  have hzd : ∀ i, HasDerivWithinAt (fun τ => (u τ).z i) (P.dz (u t) i) (Ici 0) t := fun i =>
    (hasDerivWithinAt_pi.1 (hu t ht).snd) i
  unfold V Vdot
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  have hxd : HasDerivWithinAt (fun τ => (u τ).x i) (-(P.dy (u t) i + P.dz (u t) i)) (Ici 0) t :=
    (((hyd i).const_sub 1).sub (hzd i)).congr_deriv (by ring)
  have hlog := ((hyd i).div_const (e.y i)).log (div_pos (hy i) (he i)).ne'
  have h := ((((hxd.sub_const (e.x i)).pow 2).const_mul (w.a i / 2)).add
    (((hzd i).sub_const (e.z i)).pow 2 |>.const_mul (w.b i / 2))).add
    ((((hyd i).sub_const (e.y i)).sub (hlog.const_mul (e.y i))).const_mul (w.c i))
  refine h.congr_deriv ?_
  have h1 := (he i).ne'
  have h2 := (hy i).ne'
  field_simp
  ring

/-- `V` vanishes at the equilibrium. -/
theorem V_self (w : Weights ι) {e : State ι} (he : ∀ i, 0 < e.y i) : V w e e = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [div_self (he i).ne']

/-- `V` is positive at every other state with infection in every city. -/
theorem V_pos {w : Weights ι} (hw : w.Pos) {e s : State ι} (he : ∀ i, 0 < e.y i)
    (hs : ∀ i, 0 < s.y i) (hne : s ≠ e) : 0 < V w e s := by
  have hent : ∀ i, 0 ≤ s.y i - e.y i - e.y i * Real.log (s.y i / e.y i) := fun i => by
    have := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hs i) (he i))) (he i).le
    rw [mul_sub, mul_div_cancel₀ _ (he i).ne'] at this
    linarith
  have hterm : ∀ i, 0 ≤ w.a i / 2 * (s.x i - e.x i) ^ 2 + w.b i / 2 * (s.z i - e.z i) ^ 2
      + w.c i * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i)) := fun i => by
    have h1 := hw.a_pos i
    have h2 := hw.b_pos i
    have h3 := mul_nonneg (hw.c_pos i).le (hent i)
    positivity
  obtain ⟨i, hi⟩ : ∃ i, s.x i ≠ e.x i ∨ s.z i ≠ e.z i := by
    by_contra! hall
    refine hne (Prod.ext (funext fun i => ?_) (funext fun i => (hall i).2))
    have := s.x_add_y_add_z i
    have := e.x_add_y_add_z i
    have := hall i
    change s.y i = e.y i
    linarith
  refine Finset.sum_pos' (fun i _ => hterm i) ⟨i, Finset.mem_univ i, ?_⟩
  have h1 := hw.a_pos i
  have h2 := hw.b_pos i
  have h3 := mul_nonneg (hw.c_pos i).le (hent i)
  rcases hi with hx | hz
  · have : 0 < (s.x i - e.x i) ^ 2 := by have := sub_ne_zero.2 hx; positivity
    positivity
  · have : 0 < (s.z i - e.z i) ^ 2 := by have := sub_ne_zero.2 hz; positivity
    positivity

end SIRS
