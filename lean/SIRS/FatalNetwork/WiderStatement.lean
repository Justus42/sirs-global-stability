module

public import SIRS.FatalNetwork.Statement

@[expose] public section

/-!
# Additional deaths of the immune in cities that vaccinate: the statement

Only definitions and two statements. `SIRS/FatalNetwork/Statement.lean` asks, in a city where immunity is lost and the
susceptible are vaccinated, that the immune have no additional deaths. Here it is enough that their additional death
rate is at most as high as that of the infected in each of the two stages: `dZ i ≤ dA i` and `dZ i ≤ dY i`. For
`dZ i = 0` this is always true, because no rate is negative, and the conditions are then those of the older file.

Not covered by `WiderFatalTheorem` are cities in which people die from the disease, immunity is lost, and one of the
following holds: nobody recovers from the second stage (`γ i = 0`); the susceptible are vaccinated and the immune have
a higher additional death rate than the infected in at least one of the two stages; the susceptible are vaccinated, and
both inequalities of (B) fail. The second of these cannot simply be admitted: `CounterexampleStatement` gives a network
in which some cities are of this kind, with `dA i = dY i = 0 < dZ i`. For `dZ i ≤ dA i` or `dZ i ≤ dY i` alone nothing is proved here.

The proof is in `SIRS/FatalNetwork/WiderMain.lean`.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

namespace Params

variable {ι : Type*}

/-- The additional death rate of the immune of city `i` is at most as high as that of the infected in each of the two
stages. -/
def Milder (P : Params ι) (i : ι) : Prop := P.dZ i ≤ P.dA i ∧ P.dZ i ≤ P.dY i

/-- **The wider condition (B)**. People recover from the second stage, and one of two things holds.

* The susceptible are not vaccinated in city `i` (the newborn may be). The other rates are arbitrary.
* The additional death rate of the immune is at most as high as that of the infected in each of the two stages, and one
  of the two inequalities holds. The first one holds, for example, if `κ i ≤ γ i` and `dA i ≤ dY i`, and also if `κ i = 0`. The second one
  holds, for example, if `δ i ≤ γ i`.

For `dZ i = 0` this is `CondB`. -/
def WiderB (P : Params ι) (i : ι) : Prop :=
  0 < P.γ i ∧ (P.ν i = 0 ∨ (P.Milder i ∧
    (P.κ i * (P.α i + P.κ i + P.dA i) ≤ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i ∨
      P.κ i * (P.δ i + P.dZ i) ≤ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i)))

end Params

/-- **The whole threshold behaviour** if every city satisfies (A), the wider condition (B), or (C). Different cities
may satisfy different conditions. -/
def WiderFatalTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → (∀ i, P.CondA i ∨ P.WiderB i ∨ P.CondC i) →
    ThresholdLaw P.field P.admissible P.infected P.diseaseFree P.R0

/-- **Extinction.** If `R0 ≤ 1`, and every city has no vaccination of the susceptible, or lifelong immunity, or an
additional death rate of the immune that is at most as high as that of the infected in each of the two stages, then the
state without infection is stable, and all solutions converge to it. This includes cities where nobody recovers from the second stage (`γ i = 0`). -/
def WiderExtinctionTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → P.R0 ≤ 1 → (∀ i, P.ν i = 0 ∨ P.δ i = 0 ∨ P.Milder i) →
    StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u : ℝ → State (Fin n), Solves P.field u → u 0 ∈ P.admissible → Tendsto u atTop (𝓝 P.diseaseFree)

end SIRS.FatalNetwork
