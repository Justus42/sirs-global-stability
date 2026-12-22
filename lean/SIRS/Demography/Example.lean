module

public import SIRS.Demography.Main
public import SIRS.Threshold.Example

@[expose] public section

/-!
# Births and deaths: the hypotheses can be satisfied on both sides of the threshold

The one-way ring of three cities with infection rates `2, 4, 6` (`ringW`), different birth and death
rates in the three cities, none in the last one.

* `ringBirths`: recovery rates `1, 2, 3`, here `1 < R0`.
* `ringBirthsCritical`: recovery rates `1, 3, 6`, so that `γ + μ = 2, 4, 6`; here `R0` is exactly
`1`. -/

open Set Filter Topology

namespace SIRS.Demography.Examples

open SIRS.Examples

/-- Three cities in a one-way ring, `μ = (1/2, 1/50, 0)`. -/
noncomputable def ringBirths : Params (Fin 3) :=
  { W := ringW, γ := ![1, 2, 3], δ := fun _ => 1 / 100, μ := ![1 / 2, 1 / 50, 0] }

theorem ringBirths_valid : ringBirths.Valid where
  rates := ⟨ringW_isIrreducible, fun i => by fin_cases i <;> norm_num [ringBirths],
    fun i => by norm_num [ringBirths]⟩
  μ_nonneg i := by fin_cases i <;> norm_num [ringBirths]

theorem ringBirths_R0 : 1 < ringBirths.R0 := by
  rw [ringBirths_valid.R0_eq]
  by_contra! h
  obtain ⟨v, hv, h1⟩ := (R0_le_one_iff ringBirths_valid.reduced).1 h
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  simp [Params.reduced, ringBirths, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- Above the threshold there is a stable equilibrium with infection. -/
theorem ringBirths_stable : ∃ e ∈ admissible (Fin 3), e ∈ infected (Fin 3) ∧
    ringBirths.field e = 0 ∧ StableIn ringBirths.field (admissible (Fin 3)) e := by
  obtain ⟨-, -, e, he, hI, hF, -, hs, -⟩ :=
    (thresholdTheorem 3 ringBirths ringBirths_valid).2.2 ringBirths_R0
  exact ⟨e, he, hI, hF, hs⟩

/-- The same ring, exactly at the threshold; `μ = (1, 1, 0)`. -/
noncomputable def ringBirthsCritical : Params (Fin 3) :=
  { W := ringW, γ := ![1, 3, 6], δ := fun _ => 1 / 100, μ := ![1, 1, 0] }

theorem ringBirthsCritical_valid : ringBirthsCritical.Valid where
  rates := ⟨ringW_isIrreducible, fun i => by fin_cases i <;> norm_num [ringBirthsCritical],
    fun i => by norm_num [ringBirthsCritical]⟩
  μ_nonneg i := by fin_cases i <;> norm_num [ringBirthsCritical]

theorem ringBirthsCritical_R0 : ringBirthsCritical.R0 = 1 := by
  rw [ringBirthsCritical_valid.R0_eq, ← ringCritical_R0]
  have h : ringBirthsCritical.reduced.γ = ringCritical.γ := by
    funext i
    fin_cases i <;> norm_num [Params.reduced, ringBirthsCritical, ringCritical]
  rw [SIRS.Params.R0, SIRS.Params.R0, h]
  rfl

/-- Exactly at the threshold every admissible solution converges to the disease-free state. -/
theorem ringBirthsCritical_extinction {u : ℝ → State (Fin 3)}
    (hu : Solves ringBirthsCritical.field u) (h0 : u 0 ∈ admissible (Fin 3)) :
    Tendsto u atTop (𝓝 (diseaseFree (Fin 3))) :=
  ((thresholdTheorem 3 _ ringBirthsCritical_valid).2.1 ringBirthsCritical_R0.le).2.2 u hu h0

end SIRS.Demography.Examples
