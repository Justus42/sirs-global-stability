module

public import SIRS.ImmuneBirths.Main
public import SIRS.ImmuneStages.Example

@[expose] public section

/-!
# Two stages of immunity with births: the hypotheses can be satisfied on both sides of the threshold

The one-way ring of three cities with infection rates `2, 4, 6` (`ringW`). The first city has no births
and deaths, `μ 0 = 0`. In the second one immunity is never lost once the second stage is reached,
`δ₂ 1 = 0`. The third one has both, births and loss of immunity.

* `ringMixed`: `γ = (1, 2, 3)`; here `1 < R0`.
* `ringMixedCritical`: `γ + μ = (2, 4, 6)`; here `R0` is exactly `1`.
-/

open Set Filter Topology

namespace SIRS.ImmuneBirths.Examples

open SIRS.Examples
open ImmuneStages (admissible infected)

/-- Three cities in a one-way ring: without births, with lifelong immunity, and with both effects. -/
noncomputable def ringMixed : Params (Fin 3) :=
  { W := ringW, γ := ![1, 2, 3], δ₁ := ![1 / 100, 1 / 50, 1], δ₂ := ![1 / 200, 0, 1 / 10],
    μ := ![0, 1 / 50, 1 / 10] }

theorem ringMixed_valid : ringMixed.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringMixed]
  δ₁_pos i := by fin_cases i <;> norm_num [ringMixed]
  δ₂_nonneg i := by fin_cases i <;> norm_num [ringMixed]
  μ_nonneg i := by fin_cases i <;> norm_num [ringMixed]
  δ₂μ_pos i := by fin_cases i <;> norm_num [ringMixed]

theorem ringMixed_R0 : 1 < ringMixed.R0 := by
  rw [ringMixed_valid.R0_eq]
  by_contra! h
  obtain ⟨v, hv, h1⟩ := (R0_le_one_iff ringMixed_valid.reduced).1 h
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.reduced, ringMixed, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- Above the threshold there is a stable equilibrium with infection that attracts every admissible
solution with infection. -/
theorem ringMixed_stable : ∃ e ∈ admissible (Fin 3), e ∈ infected (Fin 3) ∧
    ringMixed.field e = 0 ∧ StableIn ringMixed.field (admissible (Fin 3)) e ∧
      ∀ u : ℝ → State (Fin 3), Solves ringMixed.field u → u 0 ∈ admissible (Fin 3) →
        u 0 ∈ infected (Fin 3) → Tendsto u atTop (𝓝 e) := by
  obtain ⟨-, -, e, he, hI, hF, -, hs, ht⟩ :=
    (thresholdTheorem 3 ringMixed ringMixed_valid).2.2 ringMixed_R0
  exact ⟨e, he, hI, hF, hs, ht⟩

/-- The same ring with faster recovery, exactly at the threshold. -/
noncomputable def ringMixedCritical : Params (Fin 3) :=
  { W := ringW, γ := ![2, 199 / 50, 59 / 10], δ₁ := ![1 / 100, 1 / 50, 1],
    δ₂ := ![1 / 200, 0, 1 / 10], μ := ![0, 1 / 50, 1 / 10] }

theorem ringMixedCritical_valid : ringMixedCritical.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringMixedCritical]
  δ₁_pos i := by fin_cases i <;> norm_num [ringMixedCritical]
  δ₂_nonneg i := by fin_cases i <;> norm_num [ringMixedCritical]
  μ_nonneg i := by fin_cases i <;> norm_num [ringMixedCritical]
  δ₂μ_pos i := by fin_cases i <;> norm_num [ringMixedCritical]

theorem ringMixedCritical_R0 : ringMixedCritical.R0 = 1 := by
  have h : ringMixedCritical.nextGen = ImmuneStages.Examples.ringTwoCritical.nextGen := by
    ext i j
    fin_cases j <;> norm_num [Params.nextGen, ImmuneStages.Params.nextGen, ringMixedCritical,
      ImmuneStages.Examples.ringTwoCritical]
  rw [Params.R0, h]
  exact ImmuneStages.Examples.ringTwoCritical_R0

/-- Exactly at the threshold every admissible solution converges to the disease-free state. -/
theorem ringMixedCritical_extinction {u : ℝ → State (Fin 3)}
    (hu : Solves ringMixedCritical.field u) (h0 : u 0 ∈ admissible (Fin 3)) :
    Tendsto u atTop (𝓝 (ImmuneStages.diseaseFree (Fin 3))) :=
  ((thresholdTheorem 3 _ ringMixedCritical_valid).2.1 ringMixedCritical_R0.le).2.2 u hu h0

/-! ### The special case without births and deaths -/

/-- The new theorem contains the one of `SIRS/ImmuneStages/Statement.lean`. -/
theorem immuneStages_thresholdTheorem (h : ThresholdTheorem) : ImmuneStages.ThresholdTheorem := by
  intro n Q hQ
  let P : Params (Fin n) := ⟨Q.W, Q.γ, Q.δ₁, Q.δ₂, 0⟩
  have h1 := h n P ((Params.valid_iff_of_μ_eq_zero (P := P) rfl).2 hQ)
  rwa [Params.field_of_μ_eq_zero (P := P) rfl, Params.R0_of_μ_eq_zero (P := P) rfl] at h1

end SIRS.ImmuneBirths.Examples
