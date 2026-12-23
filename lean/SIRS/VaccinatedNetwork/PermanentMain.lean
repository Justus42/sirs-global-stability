module

public import SIRS.VaccinatedNetwork.CoveredMain
public import SIRS.VaccinatedNetwork.PermanentStatement

@[expose] public section

/-!
# The network theorem with lifelong immunity: the proof

The function of a city is chosen in `globallyStable_of_covered`, see `SIRS/VaccinatedNetwork/CoveredMain.lean`:
`exists_permanentCert` for `δ i = 0`, `exists_lateCert` for `κ i ≤ γ i` and `exists_earlyCert` for
`Params.CondA` otherwise.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

/-- `Params.CondA` asks for nothing more if immunity lasts for life. -/
theorem Params.Basic.condA_of_zero {ι : Type*} {P : Params ι} (hP : P.Basic) {i : ι} (h : P.γ i < P.κ i)
    (hδ : P.δ i = 0) : P.CondA i := by
  refine ⟨h, Or.inl ?_⟩
  rw [hδ, zero_mul, add_zero]
  exact mul_nonneg (hP.Γ_pos i).le (add_nonneg (hP.ν_nonneg i) (hP.μ_nonneg i))

/-- **The theorem for all rates**, exactly as stated in `SIRS/VaccinatedNetwork/PermanentStatement.lean`. -/
theorem lifelongUnconditionalTheorem : LifelongUnconditionalTheorem := fun _ _ hP =>
  ⟨hP.hasSolutions, fun hR => ⟨hP.not_isEndemic hR, hP.extinction_of_R0_le_one hR⟩, fun hR => by
    obtain ⟨e, he⟩ := hP.exists_isEndemic hR
    exact ⟨hP.not_stable_diseaseFree he, fun u hu h0 hI => hP.tendsto_of_not_infected hu h0 hI,
      e, he, fun e' he' => hP.isEndemic_unique he he'⟩⟩

/-- **The whole threshold behaviour.** -/
theorem coveredLifelongTheorem : CoveredLifelongTheorem := fun _ _ hP hC =>
  hP.thresholdLaw fun _ he => globallyStable_of_covered hP he hC

/-- **The whole threshold behaviour, in its simplest form.** -/
theorem lifelongThresholdTheorem : LifelongThresholdTheorem := fun n P hP hC =>
  coveredLifelongTheorem n P hP fun i => (le_or_gt (P.κ i) (P.γ i)).imp id fun h =>
    ((hC i).resolve_left (not_le.2 h)).elim (hP.condA_of_le h) (hP.condA_of_zero h)

end SIRS.VaccinatedNetwork
