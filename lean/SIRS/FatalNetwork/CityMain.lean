module

public import SIRS.FatalNetwork.DeathCert
public import SIRS.FatalNetwork.PlainRest
public import SIRS.FatalNetwork.PlainEarly
public import SIRS.FatalNetwork.Interface

@[expose] public section

/-!
# Every city has a function

`Ok.hasCert` collects the cases of the preceding files.
-/

namespace SIRS.FatalNetwork.City

/-- **A city without deaths, with `CondB`, or with lifelong immunity has a function.** -/
theorem Ok.hasCert {C : City} (h : C.Ok) (hc : C.NoDeaths ∨ C.CondB ∨ C.δ = 0) : C.HasCert := by
  rcases h.δ_nonneg.eq_or_lt with hδ | hδ
  · exact h.hasCert_lifelong hδ.symm
  by_cases hd : C.NoDeaths
  · by_cases hκ : C.κ ≤ C.γ
    · exact h.hasCert_late hd hδ hκ
    · by_cases hA : C.toNetwork.CondA ()
      · exact h.hasCert_early hd hδ hA
      · exact h.hasCert_rest hd hδ (not_le.1 hκ) hA
  · rcases hc with hc | hc | hc
    · exact absurd hc hd
    · exact h.hasCert_deaths hc hδ hd
    · exact absurd hc hδ.ne'

/-- The three conditions give what the network needs. -/
theorem Ok.good {C : City} (h : C.Ok) (hc : C.NoDeaths ∨ C.CondB ∨ C.δ = 0) : C.Good :=
  (h.hasCert hc).good h fun hδ hd => ((hc.resolve_left hd).resolve_right hδ).1

end SIRS.FatalNetwork.City
