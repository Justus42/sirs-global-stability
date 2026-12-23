module

public import SIRS.VaccinatedNetwork.ThresholdStatement

@[expose] public section

/-!
# Cities in which the first stage recovers faster than the second one: the target statement

The conditions (d), (e) and (e') of `SIRS/VaccinatedNetwork/Statement.lean` all contain `κ i ≤ γ i`: the
second stage of the infection recovers at least as fast as the first one. This file states the theorem for
networks in which this may be the other way round in some or all cities, as it is for a disease whose
infections without symptoms are over sooner than those with symptoms.

`CondA` is condition (a) of `verallgemeinerung/impfung-netz/SATZ.md`, section 1, for `γ i < κ i`, or the
third of the older conditions there, also for `γ i < κ i`. Both involve only the rates. The second one
holds whenever vaccination is not faster than recovery and immunity lasts long enough, for example
if `ν i ≤ γ i / 2` and `2 * δ i ≤ γ i`.

Both statements are proved in `SIRS/VaccinatedNetwork/EarlyMain.lean`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*}

/-- **Condition (a)**: recovery from the first stage is faster than from the second one, and immunity does
not last too short, compared either with vaccination or with the infection. -/
def Params.CondA (P : Params ι) (i : ι) : Prop :=
  P.γ i < P.κ i ∧
  (P.δ i * (P.κ i - P.ν i) ≤ P.Γ i * (P.ν i + P.μ i + P.δ i) ∨
    P.ν i ≤ P.γ i ∧ P.δ i * (P.κ i - P.ν i) ≤ (P.γ i - P.ν i) * (P.α i + P.κ i - P.ν i))

/-- **The target.** Any number of cities, all rates may differ between the cities. If every city satisfies
(d), (e) or (a), the equilibrium with infection is globally stable. Different cities may satisfy
different conditions. -/
def MixedTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → ∀ e, P.IsEndemic e →
    (∀ i, P.CondD i ∨ P.CondE i (e.x i / P.x₀ i) ∨ P.CondA i) → P.GloballyStable e

/-- **The target: the whole threshold behaviour**, with conditions on the rates alone. -/
def MixedThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → (∀ i, P.CondD i ∨ P.CondE' i ∨ P.CondA i) →
    ThresholdLaw P.field (admissible (Fin n)) P.toParams.infected P.diseaseFree P.R0

end SIRS.VaccinatedNetwork
