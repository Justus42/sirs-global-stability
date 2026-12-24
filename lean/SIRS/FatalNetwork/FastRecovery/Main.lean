module

public import SIRS.FatalNetwork.FastRecovery.ShortCity
public import SIRS.FatalNetwork.FastRecovery.LongMain

@[expose] public section

/-!
# Fast recovery in the first stage

`Ok.good_fast`: a city with `CondD` in which the disease kills and immunity is lost satisfies `City.Good`. The proof is
by hand in `verallgemeinerung/todesfaelle-netz-schnelle-genesung/SATZ.md`. Vaccination together with immunity that is
much shorter than the second stage, `α γ < κ (δ - γ - dY)`, is not covered.
-/

namespace SIRS.FatalNetwork.City

theorem Ok.good_fast {C : City} (h : C.Ok) (hD : C.CondD) (hδ : 0 < C.δ) (hd : ¬C.NoDeaths) : C.Good := by
  obtain ⟨hγ, h1, h2⟩ := hD
  rcases le_or_gt (C.κ * (C.δ + C.dZ - (C.γ + C.dY))) (C.α * C.γ) with h3 | h3
  · exact h.good_long hγ.ne' hδ hd (h2.imp_right And.left) h1 h3
  · refine h.good_short hγ hδ hd (h2.resolve_right fun h4 => ?_) h3
    rw [h4.1, add_zero] at h3
    exact absurd h4.2 h3.not_ge

end SIRS.FatalNetwork.City
