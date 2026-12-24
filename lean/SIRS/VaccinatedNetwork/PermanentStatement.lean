module

public import SIRS.VaccinatedNetwork.CoveredStatement

@[expose] public section

/-!
# The network theorem with lifelong immunity: the statement

The theorems of `SIRS/VaccinatedNetwork/CoveredStatement.lean` assume `Params.Valid`, so `δ i > 0` in every city.
Here `Params.Basic` is enough: some or all cities may have `δ i = 0`, that is, lifelong immunity, if they have
births, `μ i > 0`. The simplest form is `LifelongThresholdTheorem`: every city satisfies

  `κ i ≤ γ i`  or  `δ i + ν i ≤ γ i`  or  `δ i = 0`.

Different cities may satisfy different conditions. `CoveredLifelongTheorem` has the weaker condition
`Params.CondA`, which holds automatically if `δ i = 0` and `γ i < κ i` (`Params.Basic.condA_of_zero`). The
theorem without any of these conditions is stated in `SIRS/VaccinatedNetwork/GeneralStatement.lean`.

All statements are proved in `SIRS/VaccinatedNetwork/PermanentMain.lean`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

/-- **All rates**, without any condition apart from `Params.Basic`. This is `UnconditionalTheorem` with
lifelong immunity. -/
def LifelongUnconditionalTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Basic → P.HasSolutions ∧
    (P.R0 ≤ 1 → (∀ e, ¬ P.IsEndemic e) ∧ StableIn P.field (admissible (Fin n)) P.diseaseFree ∧
      ∀ u : ℝ → State (Fin n), Solves P.field u → u 0 ∈ admissible (Fin n) →
        Tendsto u atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.R0 → ¬ StableIn P.field (admissible (Fin n)) P.diseaseFree ∧
      (∀ u : ℝ → State (Fin n), Solves P.field u → u 0 ∈ admissible (Fin n) →
        u 0 ∉ P.toParams.infected → Tendsto u atTop (𝓝 P.diseaseFree)) ∧
      ∃! e, P.IsEndemic e)

/-- **The whole threshold behaviour** if every city satisfies `κ i ≤ γ i` or `Params.CondA`. -/
def CoveredLifelongTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Basic → (∀ i, P.κ i ≤ P.γ i ∨ P.CondA i) →
    ThresholdLaw P.field (admissible (Fin n)) P.toParams.infected P.diseaseFree P.R0

/-- **The whole threshold behaviour, in its simplest form.** -/
def LifelongThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Basic →
    (∀ i, P.κ i ≤ P.γ i ∨ P.δ i + P.ν i ≤ P.γ i ∨ P.δ i = 0) →
    ThresholdLaw P.field (admissible (Fin n)) P.toParams.infected P.diseaseFree P.R0

end SIRS.VaccinatedNetwork
