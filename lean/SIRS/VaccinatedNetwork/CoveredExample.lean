module

public import SIRS.VaccinatedNetwork.CoveredMain

@[expose] public section

/-!
# The network theorem with simpler and weaker conditions: an example

`ringMixed` is a one-way ring of three different cities with `1 < R0`, time unit one day. People leave the
first stage after 5 days on average by falling ill, and the second stage lasts 7 days.

* City `0` satisfies the older condition (d): nobody recovers from the first stage, immunity lasts a year.
* City `1`: the first stage is over sooner (`κ = 1 / 3 > γ = 1 / 7`).
* City `2`: `κ = 0`, but immunity lasts only 10 days, and people are vaccinated every 10 days.

Cities `1` and `2` satisfy none of the conditions (d) and (e'), so `thresholdTheorem` does not apply to this
network, but `simpleThresholdTheorem` does.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork.Examples

open SIRS.Examples Latency

/-- Three cities with different rates. -/
noncomputable def ringMixed : Params (Fin 3) :=
  { WA := 0, WI := ringW, α := fun _ => 1 / 5, κ := ![0, 1 / 3, 0], γ := fun _ => 1 / 7,
    δ := ![1 / 365, 1 / 365, 1 / 10], μ := 0, ν := ![1 / 1825, 1 / 1825, 1 / 10] }

theorem ringMixed_valid : ringMixed.Valid where
  WA_nonneg _ _ := le_rfl
  WI_nonneg i j := ringW_isIrreducible.nonneg i j
  irreducible := by
    have : ringMixed.WA + ringMixed.WI = ringW := zero_add _
    rw [this]; exact ringW_isIrreducible
  α_pos _ := by norm_num [ringMixed]
  κ_nonneg i := by fin_cases i <;> norm_num [ringMixed]
  γ_nonneg _ := by norm_num [ringMixed]
  δ_pos i := by fin_cases i <;> norm_num [ringMixed]
  ν_nonneg i := by fin_cases i <;> norm_num [ringMixed]
  μ_nonneg _ := le_rfl
  γμ_pos _ := by norm_num [ringMixed]

/-- The older conditions fail in the cities `1` and `2`. -/
theorem ringMixed_not_covered : (¬ ringMixed.CondD 1 ∧ ¬ ringMixed.CondE' 1) ∧
    (¬ ringMixed.CondD 2 ∧ ¬ ringMixed.CondE' 2) := by
  have h1 : ¬ ringMixed.κ 1 ≤ ringMixed.γ 1 := by norm_num [ringMixed]
  have h2 : ringMixed.Γ 2 < ringMixed.ν 2 + ringMixed.μ 2 := by norm_num [ringMixed, Params.Γ]
  have h3 : ¬ ringMixed.δ 2 ≤ ringMixed.Γ 2 := by norm_num [ringMixed, Params.Γ]
  exact ⟨⟨fun h => h1 h.1, fun h => h1 h.1⟩, fun h => h3 (h.2.2 h2), fun h => absurd h.2.1 (not_le.2 h2)⟩

/-- The new condition holds in every city. -/
theorem ringMixed_covered (i : Fin 3) :
    ringMixed.κ i ≤ ringMixed.γ i ∨ ringMixed.δ i + ringMixed.ν i ≤ ringMixed.γ i := by
  fin_cases i <;> norm_num [ringMixed]

theorem ringMixed_R0 : 1 < ringMixed.R0 := by
  rw [ringMixed_valid.R0_eq]
  by_contra! h
  obtain ⟨v, hv, h3⟩ := (R0_le_one_iff ringMixed_valid.reduced_valid).1 h
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.reduced, TwoStage.Params.W, Params.x₀, ringMixed, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- The whole threshold behaviour of `ringMixed`. -/
theorem ringMixed_thresholdLaw : ThresholdLaw ringMixed.field (admissible (Fin 3))
    ringMixed.toParams.infected ringMixed.diseaseFree ringMixed.R0 :=
  simpleThresholdTheorem 3 _ ringMixed_valid ringMixed_covered

/-- The equilibrium with infection of `ringMixed` exists and is globally stable. -/
theorem ringMixed_globallyStable : ∃ e, ringMixed.IsEndemic e ∧ ringMixed.GloballyStable e := by
  obtain ⟨e, he⟩ := ringMixed_valid.exists_isEndemic ringMixed_R0
  exact ⟨e, he, coveredTheorem 3 _ ringMixed_valid e he fun i =>
    (le_or_gt (ringMixed.κ i) (ringMixed.γ i)).imp id fun h =>
      ringMixed_valid.condA_of_le h ((ringMixed_covered i).resolve_left (not_le.2 h))⟩

end SIRS.VaccinatedNetwork.Examples
