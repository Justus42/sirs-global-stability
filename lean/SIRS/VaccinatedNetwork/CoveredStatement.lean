module

public import SIRS.VaccinatedNetwork.ThresholdStatement

@[expose] public section

/-!
# The network theorem with simpler and weaker conditions: the statement

The conditions (d) and (e) of `SIRS/VaccinatedNetwork/Statement.lean` all contain `κ i ≤ γ i`: the second stage
of the infection recovers at least as fast as the first one. Here this alone is enough. In addition, cities
with `γ i < κ i` are allowed, as for a disease whose infections without symptoms are over sooner than those
with symptoms, if immunity does not last too short (`Params.CondA`).

The simplest form is `SimpleThresholdTheorem`: every city satisfies

  `κ i ≤ γ i`  or  `δ i + ν i ≤ γ i`,

that is, the first stage does not recover faster than the second one, or loss of immunity and vaccination
together are not faster than recovery from the second stage. Different cities may satisfy different
conditions. Each city may have its own rates. The theorem for all rates is stated in
`SIRS/VaccinatedNetwork/GeneralStatement.lean`.

All statements are proved in `SIRS/VaccinatedNetwork/CoveredMain.lean`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*}

/-- Recovery from the first stage is faster than from the second one, and immunity does not last too short,
compared either with vaccination or with the infection. The first alternative is condition (a) of
`verallgemeinerung/impfung-netz/SATZ.md`, section 1, the second one is the third of the older conditions
there. -/
def Params.CondA (P : Params ι) (i : ι) : Prop :=
  P.γ i < P.κ i ∧
  (P.δ i * (P.κ i - P.ν i) ≤ P.Γ i * (P.ν i + P.μ i + P.δ i) ∨
    P.ν i ≤ P.γ i ∧ P.δ i * (P.κ i - P.ν i) ≤ (P.γ i - P.ν i) * (P.α i + P.κ i - P.ν i))

/-- The equilibrium with infection is globally stable if every city satisfies `κ i ≤ γ i` or
`Params.CondA`. -/
def CoveredTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → ∀ e, P.IsEndemic e →
    (∀ i, P.κ i ≤ P.γ i ∨ P.CondA i) → P.GloballyStable e

/-- **The whole threshold behaviour** under the same conditions. -/
def CoveredThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → (∀ i, P.κ i ≤ P.γ i ∨ P.CondA i) →
    ThresholdLaw P.field (admissible (Fin n)) P.toParams.infected P.diseaseFree P.R0

/-- **The whole threshold behaviour, in its simplest form.** -/
def SimpleThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → (∀ i, P.κ i ≤ P.γ i ∨ P.δ i + P.ν i ≤ P.γ i) →
    ThresholdLaw P.field (admissible (Fin n)) P.toParams.infected P.diseaseFree P.R0

end SIRS.VaccinatedNetwork
