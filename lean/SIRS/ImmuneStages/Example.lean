module

public import SIRS.ImmuneStages.Main
public import SIRS.ImmuneStages.ThreeStages
public import SIRS.Demography.Example

@[expose] public section

/-!
# Two stages of immunity: the hypotheses can be satisfied on both sides of the threshold

The one-way ring of three cities with infection rates `2, 4, 6` (`ringW`).

* `ringTwo`: `γ = (1, 2, 3)`, `δ₁ = (1/100, 1/50, 1)`, `δ₂ = (1/200, 1, 1/10)`; here `1 < R0`.
* `ringTwoCritical`: `γ = (2, 4, 6)` and the same `δ₁`, `δ₂`; here `R0` is exactly `1`.

The counterexample with three stages of immunity is in `SIRS/ImmuneStages/ThreeStages.lean`.
-/

open Set Filter Topology

namespace SIRS.ImmuneStages.Examples

open SIRS.Examples

/-- Three cities in a one-way ring, all rates different. -/
noncomputable def ringTwo : Params (Fin 3) :=
  { W := ringW, γ := ![1, 2, 3], δ₁ := ![1 / 100, 1 / 50, 1], δ₂ := ![1 / 200, 1, 1 / 10] }

theorem ringTwo_valid : ringTwo.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringTwo]
  δ₁_pos i := by fin_cases i <;> norm_num [ringTwo]
  δ₂_pos i := by fin_cases i <;> norm_num [ringTwo]

theorem ringTwo_R0 : 1 < ringTwo.R0 := by
  rw [ringTwo_valid.R0_eq]
  by_contra! h
  obtain ⟨v, hv, h1⟩ := (R0_le_one_iff ringTwo_valid.reduced).1 h
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.reduced, ringTwo, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- Above the threshold there is a stable equilibrium with infection that attracts every admissible
solution with infection. -/
theorem ringTwo_stable : ∃ e ∈ admissible (Fin 3), e ∈ infected (Fin 3) ∧
    ringTwo.field e = 0 ∧ StableIn ringTwo.field (admissible (Fin 3)) e ∧
      ∀ u : ℝ → State (Fin 3), Solves ringTwo.field u → u 0 ∈ admissible (Fin 3) →
        u 0 ∈ infected (Fin 3) → Tendsto u atTop (𝓝 e) := by
  obtain ⟨-, -, e, he, hI, hF, -, hs, ht⟩ :=
    (thresholdTheorem 3 ringTwo ringTwo_valid).2.2 ringTwo_R0
  exact ⟨e, he, hI, hF, hs, ht⟩

/-- The same ring with faster recovery, exactly at the threshold. -/
noncomputable def ringTwoCritical : Params (Fin 3) :=
  { W := ringW, γ := ![2, 4, 6], δ₁ := ![1 / 100, 1 / 50, 1], δ₂ := ![1 / 200, 1, 1 / 10] }

theorem ringTwoCritical_valid : ringTwoCritical.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringTwoCritical]
  δ₁_pos i := by fin_cases i <;> norm_num [ringTwoCritical]
  δ₂_pos i := by fin_cases i <;> norm_num [ringTwoCritical]

theorem ringTwoCritical_R0 : ringTwoCritical.R0 = 1 := by
  rw [ringTwoCritical_valid.R0_eq, ← ringCritical_R0]
  rfl

/-- Exactly at the threshold every admissible solution converges to the disease-free state. -/
theorem ringTwoCritical_extinction {u : ℝ → State (Fin 3)}
    (hu : Solves ringTwoCritical.field u) (h0 : u 0 ∈ admissible (Fin 3)) :
    Tendsto u atTop (𝓝 (diseaseFree (Fin 3))) :=
  ((thresholdTheorem 3 _ ringTwoCritical_valid).2.1 ringTwoCritical_R0.le).2.2 u hu h0

end SIRS.ImmuneStages.Examples
