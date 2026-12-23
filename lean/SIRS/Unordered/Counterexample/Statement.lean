module

public import SIRS.Unordered.Statement

@[expose] public section

/-!
# Without a condition on the death rates, an infection need not settle

This file contains one statement, no proof. **The statement is not proved yet.** `Main.lean` proves it under
the assumption that a `Certificate` for the limit model exists; that such a certificate exists is still open.

`SIRS.Unified.Unordered.ThresholdTheorem` gives convergence to the equilibrium with infection under the
assumption that every city satisfies condition (Z) or condition (B). The statement below, if true, says that
this assumption cannot simply be dropped.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

/-- **An infection that never settles (statement only, proved so far only from a `Certificate`).** It says:
there is a network with positive death rates, without vaccination and without saturation, and with `1 < R0`,
in which some solution with infection converges to no state at all, so in particular not to the equilibrium
with infection.

If true, this refutes that *every* solution with infection converges. It leaves open whether *almost every*
solution does: nothing is said about how many starts behave in this way. That the equilibrium with infection
is stable is not part of this statement; it follows from `ThresholdTheorem`.

The network behind it, `net` in `Network.lean`, has extreme rates that no disease has: `R0` is about
`5 * 10 ^ 14`. The statement itself does not mention the size of the rates. -/
def CounterexampleStatement : Prop :=
  ∃ (n : ℕ) (P : Params (Fin n)), Valid P ∧ (∀ i, 0 < P.μS i) ∧ (∀ i, P.ν i = 0) ∧
    (∀ i j y, P.g i j y = y) ∧ 1 < P.R0 ∧
    ∃ u : ℝ → State (Fin n), Solves P.field u ∧ u 0 ∈ P.admissible ∧ u 0 ∈ infected (Fin n) ∧
      ∀ e, ¬ Tendsto u atTop (𝓝 e)

end SIRS.Unified.Unordered
