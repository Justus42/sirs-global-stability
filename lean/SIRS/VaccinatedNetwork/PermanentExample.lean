module

public import SIRS.VaccinatedNetwork.CoveredExample
public import SIRS.VaccinatedNetwork.PermanentMain

@[expose] public section

/-!
# The network theorem with lifelong immunity: an example

`ringLifelong` is a one-way ring of three different cities with `1 < R0`, time unit one day. People leave the
first stage after 5 days on average by falling ill, the second stage lasts 7 days, and a life 80 years.

* City `0`: immunity lasts for life, and the first stage is over sooner (`κ = 1 / 3 > γ = 1 / 7`).
* City `1`: immunity lasts a year, and the first stage is over sooner.
* City `2`: `κ = 0`, immunity lasts 10 days, and people are vaccinated every 10 days.

`simpleThresholdTheorem` does not apply because of city `0`, but `lifelongThresholdTheorem` does.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork.Examples

open SIRS.Examples Latency

/-- Three cities with different rates, one of them with lifelong immunity. -/
noncomputable def ringLifelong : Params (Fin 3) :=
  { WA := 0, WI := ringW, α := fun _ => 1 / 5, κ := ![1 / 3, 1 / 3, 0], γ := fun _ => 1 / 7,
    δ := ![0, 1 / 365, 1 / 10], μ := fun _ => 1 / 29200, ν := ![1 / 29200, 1 / 1825, 1 / 10] }

theorem ringLifelong_basic : ringLifelong.Basic where
  WA_nonneg _ _ := le_rfl
  WI_nonneg i j := ringW_isIrreducible.nonneg i j
  irreducible := by
    have : ringLifelong.WA + ringLifelong.WI = ringW := zero_add _
    rw [this]; exact ringW_isIrreducible
  α_pos _ := by norm_num [ringLifelong]
  κ_nonneg i := by fin_cases i <;> norm_num [ringLifelong]
  γ_nonneg _ := by norm_num [ringLifelong]
  δ_nonneg i := by fin_cases i <;> norm_num [ringLifelong]
  ν_nonneg i := by fin_cases i <;> norm_num [ringLifelong]
  μ_nonneg _ := by norm_num [ringLifelong]
  γμ_pos _ := by norm_num [ringLifelong]
  δμ_pos i := by fin_cases i <;> norm_num [ringLifelong]

/-- The older theorems do not apply. -/
theorem ringLifelong_not_valid : ¬ ringLifelong.Valid := fun h => by
  have := h.δ_pos 0
  norm_num [ringLifelong] at this

theorem ringLifelong_covered (i : Fin 3) : ringLifelong.κ i ≤ ringLifelong.γ i ∨
    ringLifelong.δ i + ringLifelong.ν i ≤ ringLifelong.γ i ∨ ringLifelong.δ i = 0 := by
  fin_cases i <;> norm_num [ringLifelong]

theorem ringLifelong_R0 : 1 < ringLifelong.R0 := by
  rw [ringLifelong_basic.R0_eq]
  by_contra! h
  obtain ⟨v, hv, h3⟩ := (R0_le_one_iff ringLifelong_basic.reduced_valid).1 h
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.reduced, TwoStage.Params.W, Params.x₀, ringLifelong, ringW,
    Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- The whole threshold behaviour of `ringLifelong`. -/
theorem ringLifelong_thresholdLaw : ThresholdLaw ringLifelong.field (admissible (Fin 3))
    ringLifelong.toParams.infected ringLifelong.diseaseFree ringLifelong.R0 :=
  lifelongThresholdTheorem 3 _ ringLifelong_basic ringLifelong_covered

/-- `ringLifelong` has an equilibrium with infection. -/
theorem ringLifelong_isEndemic : ∃ e, ringLifelong.IsEndemic e :=
  ringLifelong_basic.exists_isEndemic ringLifelong_R0

end SIRS.VaccinatedNetwork.Examples
