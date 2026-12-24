module

public import SIRS.FatalNetwork.Counterexample.Main
public import SIRS.Unordered.Counterexample.Main
public import SIRS.Unordered.Counterexample.CertificateData.Main

/-!
# With deaths among the immune, an infection need not settle

`counterexample` joins the two halves: `counterexample_of_certificate` (from a certified wave of the limit model to
the model with deaths) and `exists_certificate` (the certified wave, `SIRS/Unordered/Counterexample/`). It has no
assumptions.

The network has 400 cities and extreme rates that no disease has, see `Main.lean`. The theorem says that some solution
with infection does not converge. It does not say how many starts behave in this way.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (exists_certificate prev_transitive)

/-- **The counterexample.** If, in some cities, immunity is lost, the susceptible are vaccinated and the immune die
from the additional causes, then a solution with infection need not converge. -/
theorem counterexample : CounterexampleStatement :=
  exists_certificate.elim fun C => counterexample_of_certificate C prev_transitive

/-- So the conditions (A), (B), (C) in `FatalTheorem` cannot simply be dropped. -/
theorem not_thresholdLaw : ¬ ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field P.admissible P.infected P.diseaseFree P.R0 := fun h => by
  obtain ⟨n, P, hP, hR, -, -, -, u, hu, h0, hI, hn⟩ := counterexample
  obtain ⟨-, -, e, -, -, -, -, -, he⟩ := (h n P hP).2.2 hR
  exact hn e (he u hu h0 hI)

end SIRS.FatalNetwork.Counterexample
