module

public import SIRS.Unordered.Statement

@[expose] public section

/-!
# Without a condition on the death rates, an infection need not settle

This file contains one statement, no proof. `SIRS.Unified.Unordered.ThresholdTheorem` shows convergence to
the equilibrium with infection only if every city satisfies condition (Z) or condition (B). The statement
below says that some condition is needed.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

/-- **An infection that never settles.** There is a network with positive death rates, without vaccination
and without saturation, and with `1 < R0`, in which some solution with infection converges to no state at
all. In particular it does not converge to the equilibrium with infection, although that equilibrium is
stable. This refutes that *every* solution with infection converges. It leaves open whether *almost every*
solution does: nothing is said about how many starts behave in this way. -/
def CounterexampleStatement : Prop :=
  ∃ (n : ℕ) (P : Params (Fin n)), Valid P ∧ (∀ i, 0 < P.μS i) ∧ (∀ i, P.ν i = 0) ∧
    (∀ i j y, P.g i j y = y) ∧ 1 < P.R0 ∧
    ∃ u : ℝ → State (Fin n), Solves P.field u ∧ u 0 ∈ P.admissible ∧ u 0 ∈ infected (Fin n) ∧
      ∀ e, ¬ Tendsto u atTop (𝓝 e)

end SIRS.Unified.Unordered
