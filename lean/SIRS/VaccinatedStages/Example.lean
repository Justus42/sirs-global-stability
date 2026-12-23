module

public import SIRS.VaccinatedStages.Main

@[expose] public section

/-!
# One city, two infectious stages and vaccination: examples

Rates that satisfy all assumptions of `conjecture15`, one choice for each case of the proof:
`fastVaccination` belongs to `Rates.good_of_fast`, `slowVaccination` to `Rates.good_of_slow`,
`quickFast` to `Rates.good_of_quick_fast`, `quickSlow` to `Rates.good_of_quick_slow` and `lifelong` to
`Rates.good_of_lifelong`. In all examples `γ < βA`, so the sufficient condition `βA < γ` of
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

/-- No recovery from the first stage, fast vaccination. -/
noncomputable def quickFast : Params where
  βA := 4
  βI := 4
  α := 1
  κ := 0
  γ := 2
  δ := 1
  ν := 1
  μ := 0

/-- No recovery from the first stage, no vaccination, births and deaths. -/
noncomputable def quickSlow : Params where
  βA := 4
  βI := 4
  α := 1
  κ := 0
  γ := 2
  δ := 1
  ν := 0
  μ := 1 / 50

/-- Lifelong immunity, births and deaths. -/
noncomputable def lifelong : Params where
  βA := 4
  βI := 4
  α := 1
  κ := 1 / 2
  γ := 2
  δ := 0
  ν := 1 / 100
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
  (conjecture15 _ fastVaccination_valid).2 (by rw [fastVaccination_R0]; norm_num)

theorem slowVaccination_stable : slowVaccination.EndemicGloballyStable :=
  (conjecture15 _ slowVaccination_valid).2 slowVaccination_R0

theorem quickFast_stable : quickFast.EndemicGloballyStable :=
  (conjecture15 _ (by constructor <;> norm_num [quickFast])).2 (by
    norm_num [Params.R0, Params.x₀, quickFast])

theorem quickSlow_stable : quickSlow.EndemicGloballyStable :=
  (conjecture15 _ (by constructor <;> norm_num [quickSlow])).2 (by
    norm_num [Params.R0, Params.x₀, quickSlow])

theorem lifelong_stable : lifelong.EndemicGloballyStable :=
  (conjecture15 _ (by constructor <;> norm_num [lifelong])).2 (by
    norm_num [Params.R0, Params.x₀, lifelong])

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
