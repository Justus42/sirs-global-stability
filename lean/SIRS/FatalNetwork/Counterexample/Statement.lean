module

public import SIRS.FatalNetwork.Statement

@[expose] public section

/-!
# Without (A), (B), (C), an infection need not settle

This file contains one statement, no proof. The model, the standing assumptions `Params.Valid`, the basic
reproduction number `Params.R0` and the solutions (`Solves`) are those of `SIRS/FatalNetwork/Statement.lean`.

`FatalTheorem` gives convergence to the equilibrium with infection if every city satisfies (A), (B) or (C). The
statement below says that this assumption cannot simply be dropped: convergence can fail if, in some cities, immunity
is lost, the susceptible are vaccinated and the immune die from the additional causes.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

/-- **An infection that never settles, with deaths among the immune.** There is a network with admissible rates and
`1 < R0` in which some solution with infection converges to no state at all, so in particular not to the equilibrium
with infection.

* In all cities there are births, no newborn is vaccinated, and nobody dies from the additional causes while infected.
  Recovery is equally fast from both infectious stages, and both stages are equally infectious.
* Every city is of one of two kinds. In the first kind immunity is lost, the susceptible are vaccinated, and the immune
  die from the additional causes. In the second kind immunity is lifelong, nobody is vaccinated, and nobody dies
  from the additional causes.

Cities of the second kind satisfy (A), (B) and (C). Cities of the first kind violate (A) and (C), and of (B) only
`ν i = 0 ∨ dZ i = 0`: the first inequality of (B) holds with equality. The statement does not say that both kinds occur,
but at least one city must be of the first kind, because otherwise `FatalTheorem` gives convergence.

The statement refutes that *every* solution with infection converges. It leaves open whether almost every solution
does. It does not mention the size of the rates; in the network behind it they are extreme, and no disease has them. -/
def CounterexampleStatement : Prop :=
  ∃ (n : ℕ) (P : Params (Fin n)), P.Valid ∧ 1 < P.R0 ∧
    (∀ i, 0 < P.μ i ∧ P.p i = 0 ∧ P.dA i = 0 ∧ P.dY i = 0 ∧ 0 < P.γ i ∧ P.κ i = P.γ i) ∧ P.WA = P.WI ∧
    (∀ i, (0 < P.δ i ∧ 0 < P.ν i ∧ 0 < P.dZ i) ∨ (P.δ i = 0 ∧ P.ν i = 0 ∧ P.dZ i = 0)) ∧
    ∃ u : ℝ → State (Fin n), Solves P.field u ∧ u 0 ∈ P.admissible ∧ u 0 ∈ P.infected ∧
      ∀ e, ¬ Tendsto u atTop (𝓝 e)

end SIRS.FatalNetwork
