module

public import SIRS.Unordered.Counterexample.Main
public import SIRS.Unordered.Counterexample.CertificateData.Main

/-!
# An infection that never settles

`counterexample` joins the two halves: `counterexample_of_certificate_200` (from a certified wave of the limit
model to the true model) and `exists_certificate` (the certified wave). It has no assumptions.

The network has 400 cities and extreme rates that no disease has, see `Main.lean`. The theorem says that some
solution with infection does not converge. It does not say how many starts behave in this way.
-/

@[expose] public section

namespace SIRS.Unified.Unordered.Counterexample

/-- **The counterexample.** Without a condition on the death rates, a solution with infection need not
converge, even with positive death rates in every city. -/
theorem counterexample : CounterexampleStatement :=
  exists_certificate.elim counterexample_of_certificate_200

end SIRS.Unified.Unordered.Counterexample
