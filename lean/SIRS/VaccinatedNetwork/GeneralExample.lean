module

public import SIRS.VaccinatedNetwork.GeneralMain
public import SIRS.VaccinatedNetwork.PermanentExample

@[expose] public section

/-!
# The network theorem without conditions on the rates: an example

`ringEvery` is a one-way ring of three different cities with `1 < R0`, time unit one day. It is `ringLifelong` of
`SIRS/VaccinatedNetwork/PermanentExample.lean`, but in city `1` immunity lasts only 4 days. This city satisfies
none of the conditions of the older theorems, but `everyNetworkTheorem` applies.
-/

namespace SIRS.VaccinatedNetwork.Examples

open SIRS.Examples Latency

/-- Three cities with different rates: lifelong immunity, very short immunity, and fast vaccination. -/
noncomputable def ringEvery : Params (Fin 3) :=
  { WA := 0, WI := ringW, α := fun _ => 1 / 5, κ := ![1 / 3, 1 / 3, 0], γ := fun _ => 1 / 7,
    δ := ![0, 1 / 4, 1 / 10], μ := fun _ => 1 / 29200, ν := ![1 / 29200, 1 / 1825, 1 / 10] }

theorem ringEvery_basic : ringEvery.Basic where
  WA_nonneg _ _ := le_rfl
  WI_nonneg i j := ringW_isIrreducible.nonneg i j
  irreducible := by
    have : ringEvery.WA + ringEvery.WI = ringW := zero_add _
    rw [this]; exact ringW_isIrreducible
  α_pos _ := by norm_num [ringEvery]
  κ_nonneg i := by fin_cases i <;> norm_num [ringEvery]
  γ_nonneg _ := by norm_num [ringEvery]
  δ_nonneg i := by fin_cases i <;> norm_num [ringEvery]
  ν_nonneg i := by fin_cases i <;> norm_num [ringEvery]
  μ_nonneg _ := by norm_num [ringEvery]
  γμ_pos _ := by norm_num [ringEvery]
  δμ_pos i := by fin_cases i <;> norm_num [ringEvery]

/-- City `1` satisfies none of the older conditions. -/
theorem ringEvery_not_covered : ¬ (ringEvery.κ 1 ≤ ringEvery.γ 1 ∨ ringEvery.CondA 1) := by
  rintro (h | ⟨-, h | ⟨-, h⟩⟩) <;> norm_num [ringEvery, Params.Γ] at h

theorem ringEvery_R0 : 1 < ringEvery.R0 := by
  rw [ringEvery_basic.R0_eq]
  by_contra! h
  obtain ⟨v, hv, h3⟩ := (R0_le_one_iff ringEvery_basic.reduced_valid).1 h
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.reduced, TwoStage.Params.W, Params.x₀, ringEvery, ringW,
    Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- The whole threshold behaviour of `ringEvery`. -/
theorem ringEvery_thresholdLaw : ThresholdLaw ringEvery.field (admissible (Fin 3))
    ringEvery.toParams.infected ringEvery.diseaseFree ringEvery.R0 :=
  everyNetworkTheorem 3 _ ringEvery_basic

/-- `ringEvery` has an equilibrium with infection, and it is globally stable. -/
theorem ringEvery_globallyStable : ∃ e, ringEvery.IsEndemic e ∧ ringEvery.GloballyStable e := by
  obtain ⟨e, he⟩ := ringEvery_basic.exists_isEndemic ringEvery_R0
  exact ⟨e, he, ringEvery_basic.globallyStable he⟩

end SIRS.VaccinatedNetwork.Examples
