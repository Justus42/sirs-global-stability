module

public import SIRS.Stages.Endemic

@[expose] public section

/-!
# The threshold theorem for any number of stages

`Stages.thresholdTheorem`: a proof of `Stages.ThresholdTheorem` as stated in
`SIRS/Stages/Statement.lean`. The two halves are in `Extinction.lean` and `Endemic.lean`.
-/

open Set Filter Topology

namespace SIRS.Stages

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [Fintype ι] [∀ i, DecidableEq (κ i)]
  {P : Params κ}

/-- **The full threshold behaviour**, for any finite set of cities, any finite sets of stages and all
valid rates. -/
theorem thresholdLaw [DecidableEq ι] (hP : P.Valid) :
    ThresholdLaw P.field (admissible κ) P.infected (diseaseFree κ) P.R0 := by
  refine ⟨fun s hs => exists_unique_solution hP hs, fun hR => ⟨fun e he hI hF => ?_,
    extinction_of_R0_le_one hP hR⟩, fun hR => ?_⟩
  · have h1 := tendsto_nhds_unique tendsto_const_nhds
      ((extinction_of_R0_le_one hP hR).2 _ (solves_const hF) he)
    obtain ⟨j, q, hq, -⟩ := hI
    exact hq (by rw [h1]; rfl)
  · obtain ⟨e, he, hI, hF⟩ := exists_equilibrium hP hR
    obtain ⟨hstab, hconv⟩ := stable_and_tendsto hP he hI hF
    exact ⟨not_stable_diseaseFree hP he hI hF,
      fun u hu h0 h1 => tendsto_of_not_infected hP hu h0 h1,
      e, he, hI, hF, fun e' he' hI' hF' => tendsto_nhds_unique tendsto_const_nhds
        (hconv _ (solves_const hF') he' hI'), hstab, hconv⟩

/-- **The threshold theorem for any number of stages of infection**, exactly as stated in
`SIRS/Stages/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ _ hP => thresholdLaw hP

end SIRS.Stages
