module

public import SIRS.VaccinatedNetwork.Statement

@[expose] public section

/-!
# Two infectious stages and vaccination in a network of cities: the threshold, statement

Only definitions and two statements. The model, `Params.Valid`, `Params.R0`, `Params.IsEndemic` and the
conditions (d), (e), (e') are those of `SIRS/VaccinatedNetwork/Statement.lean`. `ThresholdLaw` is defined
in `SIRS/Demography/Statement.lean`.

* `UnconditionalTheorem`: what holds **for all rates**. If `R0 ≤ 1`, the disease dies out from every
  start, and the state without infection is stable. If `1 < R0`, the state without infection is not stable,
  and there is exactly one equilibrium with infection. Whether every solution with infection converges to it
  is **not** part of this statement.
* `ThresholdTheorem`: the whole threshold behaviour if the rates of every city satisfy (d) or (e'). The
  condition is only needed for `1 < R0`, and there only for stability and convergence.

With vaccination the state without infection is not "everybody susceptible": the fraction
`ν i / (δ i + μ i + ν i)` is immune (`Params.diseaseFree`).

The hand proof for `R0 ≤ 1` is part C of `verallgemeinerung/impfung/SATZ.md`. Newborns are not vaccinated in
this model. Here `δ i > 0` is assumed; `SIRS/VaccinatedNetwork/PermanentStatement.lean` also admits `δ i = 0`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*}

/-- The state without infection. Its susceptible fraction is `x₀ i` (`Params.Basic.diseaseFree_x`). -/
noncomputable def Params.diseaseFree (P : Params ι) : State ι :=
  (0, 0, fun i => P.ν i / (P.δ i + P.μ i + P.ν i))

/-- **The target for all rates.** Any number of cities, all rates may differ between the cities, no
condition apart from `Params.Valid`. -/
def UnconditionalTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → P.HasSolutions ∧
    (P.R0 ≤ 1 → (∀ e, ¬ P.IsEndemic e) ∧ StableIn P.field (admissible (Fin n)) P.diseaseFree ∧
      ∀ u : ℝ → State (Fin n), Solves P.field u → u 0 ∈ admissible (Fin n) →
        Tendsto u atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.R0 → ¬ StableIn P.field (admissible (Fin n)) P.diseaseFree ∧
      (∀ u : ℝ → State (Fin n), Solves P.field u → u 0 ∈ admissible (Fin n) →
        u 0 ∉ P.toParams.infected → Tendsto u atTop (𝓝 P.diseaseFree)) ∧
      ∃! e, P.IsEndemic e)

/-- **The target: the whole threshold behaviour**, if every city satisfies (d) or (e'). Different cities
may satisfy different conditions. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → (∀ i, P.CondD i ∨ P.CondE' i) →
    ThresholdLaw P.field (admissible (Fin n)) P.toParams.infected P.diseaseFree P.R0

end SIRS.VaccinatedNetwork
