module

public import SIRS.VaccinatedStages.Main

@[expose] public section

/-!
# One city, two infectious stages and vaccination: examples

Two choices of rates that satisfy all assumptions of `conjectureOfSlowSecondStage`, one for each case
of the proof: `fastVaccination` belongs to `Rates.good_of_fast`, `slowVaccination` to
`Rates.good_of_slow`. In both examples `γ < βA`, so the sufficient condition `βA < γ` of
arXiv 2109.05122 is not satisfied.
-/

namespace SIRS.VaccinatedStages

/-- Vaccination as fast as recovery. -/
noncomputable def fastVaccination : Params where
  βA := 4
  βI := 4
  α := 1
  κ := 1
  γ := 1
  δ := 1
  ν := 1
  μ := 0

/-- Slow vaccination, slow loss of immunity, births and deaths. -/
noncomputable def slowVaccination : Params where
  βA := 10
  βI := 10
  α := 1
  κ := 2
  γ := 1
  δ := 1 / 10
  ν := 1 / 10
  μ := 1 / 50

theorem fastVaccination_valid : fastVaccination.Valid := by
  constructor <;> norm_num [fastVaccination]

theorem slowVaccination_valid : slowVaccination.Valid := by
  constructor <;> norm_num [slowVaccination]

theorem fastVaccination_R0 : fastVaccination.R0 = 2 := by
  norm_num [Params.R0, Params.x₀, fastVaccination]

theorem slowVaccination_R0 : 1 < slowVaccination.R0 := by
  norm_num [Params.R0, Params.x₀, slowVaccination]

theorem fastVaccination_stable : fastVaccination.EndemicGloballyStable :=
  (conjectureOfSlowSecondStage _ fastVaccination_valid le_rfl).2 (by
    rw [fastVaccination_R0]; norm_num)

theorem slowVaccination_stable : slowVaccination.EndemicGloballyStable :=
  (conjectureOfSlowSecondStage _ slowVaccination_valid (by norm_num [slowVaccination])).2
    slowVaccination_R0

/-- The second example is not covered by the case of fast vaccination. -/
theorem slowVaccination_slow :
    slowVaccination.rates.ν < slowVaccination.rates.γ ∧
      slowVaccination.rates.δ * (slowVaccination.rates.κ - slowVaccination.rates.ν)
        < (slowVaccination.rates.γ - slowVaccination.rates.ν)
          * (slowVaccination.rates.α + slowVaccination.rates.κ - slowVaccination.rates.ν) := by
  norm_num [Params.rates, slowVaccination]

/-- The first example is covered by the case of fast vaccination. -/
theorem fastVaccination_fast :
    (fastVaccination.rates.γ - fastVaccination.rates.ν)
        * (fastVaccination.rates.α + fastVaccination.rates.κ - fastVaccination.rates.ν)
      ≤ fastVaccination.rates.δ * (fastVaccination.rates.κ - fastVaccination.rates.ν) := by
  norm_num [Params.rates, fastVaccination]

end SIRS.VaccinatedStages
