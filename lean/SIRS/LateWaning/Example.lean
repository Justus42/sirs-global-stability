module

public import SIRS.LateWaning.Main
public import SIRS.ImmuneStages.Main
public import SIRS.Demography.Example

@[expose] public section

/-!
# Two states of protection: examples and a special case

The one-way ring of three cities with infection rates `2, 4, 6` (`ringW`), with
`ε = (1/100, 1/10, 1)`, `δ₁ = (1/50, 1/20, 1/10)`, `δ₂ = (1/10, 1/10, 1/100)`. The risk of losing
the protection grows with time in the first city, is constant in the second, falls in the third.

* `ringMixed`: `γ = (1, 2, 3)`; here `1 < R0`.
* `ringMixedCritical`: `γ = (2, 4, 6)`; here `R0` is exactly `1`.

`gives_immuneStages`: for `ε = 0` the theorem is the one with two stages of immunity.
-/

open Set Filter Topology

namespace SIRS.LateWaning.Examples

open SIRS.Examples
open ImmuneStages (admissible infected)

/-- Three cities in a one-way ring with rising, constant and falling risk. -/
noncomputable def ringMixed : Params (Fin 3) :=
  { W := ringW, γ := ![1, 2, 3], ε := ![1 / 100, 1 / 10, 1], δ₁ := ![1 / 50, 1 / 20, 1 / 10],
    δ₂ := ![1 / 10, 1 / 10, 1 / 100] }

theorem ringMixed_valid : ringMixed.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringMixed]
  ε_nonneg i := by fin_cases i <;> norm_num [ringMixed]
  δ₁_pos i := by fin_cases i <;> norm_num [ringMixed]
  δ₂_pos i := by fin_cases i <;> norm_num [ringMixed]

/-- All three cases occur. -/
theorem ringMixed_cases : ringMixed.ε 0 < ringMixed.δ₂ 0 ∧ ringMixed.ε 1 = ringMixed.δ₂ 1 ∧
    ringMixed.δ₂ 2 < ringMixed.ε 2 := by
  norm_num [ringMixed]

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
noncomputable def ringMixedCritical : Params (Fin 3) := { ringMixed with γ := ![2, 4, 6] }

theorem ringMixedCritical_valid : ringMixedCritical.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringMixedCritical]
  ε_nonneg := ringMixed_valid.ε_nonneg
  δ₁_pos := ringMixed_valid.δ₁_pos
  δ₂_pos := ringMixed_valid.δ₂_pos

theorem ringMixedCritical_R0 : ringMixedCritical.R0 = 1 := by
  rw [ringMixedCritical_valid.R0_eq, ← ringCritical_R0]
  rfl

/-- Exactly at the threshold every admissible solution converges to the disease-free state. -/
theorem ringMixedCritical_extinction {u : ℝ → State (Fin 3)}
    (hu : Solves ringMixedCritical.field u) (h0 : u 0 ∈ admissible (Fin 3)) :
    Tendsto u atTop (𝓝 (ImmuneStages.diseaseFree (Fin 3))) :=
  ((thresholdTheorem 3 _ ringMixedCritical_valid).2.1 ringMixedCritical_R0.le).2.2 u hu h0

/-- **For `ε = 0` the theorem is the one with two stages of immunity.** -/
theorem gives_immuneStages : ImmuneStages.ThresholdTheorem := fun n P hP => by
  let Q : Params (Fin n) := ⟨P.W, P.γ, fun _ => 0, P.δ₁, P.δ₂⟩
  have hF : Q.field = P.field := by
    funext s
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    change P.γ i * s.y i - (P.δ₁ i + 0) * s.z₁ i = P.γ i * s.y i - P.δ₁ i * s.z₁ i
    rw [add_zero]
  have h := thresholdTheorem n Q ⟨hP.irreducible, hP.γ_pos, fun _ => le_rfl, hP.δ₁_pos, hP.δ₂_pos⟩
  rw [hF] at h
  exact h

end SIRS.LateWaning.Examples
