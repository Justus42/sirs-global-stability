module

public import SIRS.Model

@[expose] public section

/-!
# The threshold statement

Definitions for the full threshold theorem, and the theorem itself as a `Prop`. Only
`SIRS/Model.lean` is used. The proof is `thresholdTheorem` in `SIRS/Threshold/Main.lean`.
-/

open Filter Topology

namespace SIRS

variable {ι : Type*}

/-- The disease-free state: nobody is infected or immune, so `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0)

variable [Fintype ι]

/-- **Lyapunov stability** of the state `e` among admissible states: solutions that start close
enough to `e` stay as close to `e` as desired for all times `t ≥ 0`. The distance of two states is the
largest difference of a fraction `y i` or `z i`. -/
def LyapunovStable (P : Params ι) (e : State ι) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ u : ℝ → State ι, P.IsSolution u → (u 0).Admissible → dist (u 0) e < η →
    ∀ t, 0 ≤ t → dist (u t) e < ε

/-- The full threshold behaviour for the rates `P`.

* Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
* If `R0 ≤ 1`, there is no endemic equilibrium, the disease-free state is stable, and every
  admissible solution converges to it.
* If `1 < R0`, there is exactly one endemic equilibrium `e`; it is stable, and every admissible
  solution with `y ≠ 0` at time `0` converges to it. The disease-free state is not stable, and only
  the solutions with `y = 0` at time `0` converge to it. -/
def ThresholdBehaviour [DecidableEq ι] (P : Params ι) : Prop :=
  (∀ s : State ι, s.Admissible →
    ∃ u : ℝ → State ι, u 0 = s ∧ P.IsSolution u ∧ (∀ t, 0 ≤ t → (u t).Admissible) ∧
      ∀ v : ℝ → State ι, v 0 = s → P.IsSolution v → ∀ t, 0 ≤ t → v t = u t) ∧
  (P.R0 ≤ 1 →
    (∀ e, ¬ P.IsEndemic e) ∧ LyapunovStable P (diseaseFree ι) ∧
      ∀ u : ℝ → State ι, P.IsSolution u → (u 0).Admissible → Tendsto u atTop (𝓝 (diseaseFree ι))) ∧
  (1 < P.R0 →
    ¬ LyapunovStable P (diseaseFree ι) ∧
    (∀ u : ℝ → State ι, P.IsSolution u → (u 0).Admissible → (u 0).y = 0 →
      Tendsto u atTop (𝓝 (diseaseFree ι))) ∧
    ∃ e : State ι, P.IsEndemic e ∧ (∀ e', P.IsEndemic e' → e' = e) ∧ LyapunovStable P e ∧
      ∀ u : ℝ → State ι, P.IsSolution u → (u 0).Admissible → (u 0).y ≠ 0 → Tendsto u atTop (𝓝 e))

/-- **The threshold theorem**: any number of cities, `W` nonnegative and irreducible, all rates
positive, no further condition. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → ThresholdBehaviour P

end SIRS
