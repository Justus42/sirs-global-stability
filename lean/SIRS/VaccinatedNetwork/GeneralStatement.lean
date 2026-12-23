module

public import SIRS.VaccinatedNetwork.PermanentStatement

@[expose] public section

/-!
# The network theorem without conditions on the rates: the statement

The theorems of `SIRS/VaccinatedNetwork/CoveredStatement.lean` and
`SIRS/VaccinatedNetwork/PermanentStatement.lean` ask every city for one of several conditions on its rates. Here
`Params.Basic` is enough. It says that infection can spread, directly or in several steps, from every city to
every other one, that `0 < α i`, `0 < γ i + μ i`, `0 < δ i + μ i`, and that no rate is negative. All rates may
differ between the cities.

The statement is proved in `SIRS/VaccinatedNetwork/GeneralMain.lean`.
-/

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

/-- **The whole threshold behaviour of every network**, without any condition on the rates apart from
`Params.Basic`. `ThresholdLaw` says: solutions exist and are unique; if `R0 ≤ 1`, the infection dies out from
every initial state, and if `1 < R0`, there is exactly one equilibrium with infection, it is stable, and
all solutions with infection at the beginning converge to it. -/
def EveryNetworkTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Basic →
    ThresholdLaw P.field (admissible (Fin n)) P.toParams.infected P.diseaseFree P.R0

end SIRS.VaccinatedNetwork
