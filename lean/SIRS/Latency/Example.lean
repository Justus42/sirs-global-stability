module

public import SIRS.Latency.Main
public import SIRS.Demography.Example

@[expose] public section

/-!
# Latent period: the hypotheses can be satisfied on both sides of the threshold

The one-way ring of three cities with infection rates `2, 4, 6` (`ringW`).

* `ringLatent`: `α = (1/2, 1, 2)`, `γ = (1, 2, 3)`, `μ = (1/2, 1/50, 0)`; here `1 < R0`.
* `ringLatentCritical`: without births and deaths, `γ = (2, 4, 6)`; here `R0` is exactly `1`.
-/

open Set Filter Topology

namespace SIRS.Latency.Examples

open SIRS.Examples

/-- Three cities in a one-way ring with births and deaths in the first two. -/
noncomputable def ringLatent : Params (Fin 3) :=
  { W := ringW, α := ![1 / 2, 1, 2], γ := ![1, 2, 3], δ := fun _ => 1 / 100,
    μ := ![1 / 2, 1 / 50, 0] }

theorem ringLatent_valid : ringLatent.Valid where
  irreducible := ringW_isIrreducible
  α_pos i := by fin_cases i <;> norm_num [ringLatent]
  γ_pos i := by fin_cases i <;> norm_num [ringLatent]
  δ_pos i := by norm_num [ringLatent]
  μ_nonneg i := by fin_cases i <;> norm_num [ringLatent]

theorem ringLatent_R0 : 1 < ringLatent.R0 := by
  rw [ringLatent_valid.R0_eq]
  by_contra! h
  obtain ⟨v, hv, h1⟩ := (R0_le_one_iff ringLatent_valid.reduced).1 h
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.reduced, Params.g, ringLatent, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- Above the threshold there is a stable equilibrium with infection. -/
theorem ringLatent_stable : ∃ e ∈ admissible (Fin 3), e ∈ infected (Fin 3) ∧
    ringLatent.field e = 0 ∧ StableIn ringLatent.field (admissible (Fin 3)) e := by
  obtain ⟨-, -, e, he, hI, hF, -, hs, -⟩ :=
    (thresholdTheorem 3 ringLatent ringLatent_valid).2.2 ringLatent_R0
  exact ⟨e, he, hI, hF, hs⟩

/-- The same ring without births and deaths, exactly at the threshold. -/
noncomputable def ringLatentCritical : Params (Fin 3) :=
  { W := ringW, α := ![1 / 2, 1, 2], γ := ![2, 4, 6], δ := fun _ => 1 / 100, μ := 0 }

theorem ringLatentCritical_valid : ringLatentCritical.Valid where
  irreducible := ringW_isIrreducible
  α_pos i := by fin_cases i <;> norm_num [ringLatentCritical]
  γ_pos i := by fin_cases i <;> norm_num [ringLatentCritical]
  δ_pos i := by norm_num [ringLatentCritical]
  μ_nonneg i := by norm_num [ringLatentCritical]

theorem ringLatentCritical_R0 : ringLatentCritical.R0 = 1 := by
  rw [ringLatentCritical_valid.R0_eq, ← ringCritical_R0]
  have h : ringLatentCritical.reduced.γ = ringCritical.γ := by
    funext i
    fin_cases i <;> norm_num [Params.reduced, Params.g, ringLatentCritical, ringCritical]
  rw [SIRS.Params.R0, SIRS.Params.R0, h]
  rfl

/-- Exactly at the threshold every admissible solution converges to the disease-free state. -/
theorem ringLatentCritical_extinction {u : ℝ → State (Fin 3)}
    (hu : Solves ringLatentCritical.field u) (h0 : u 0 ∈ admissible (Fin 3)) :
    Tendsto u atTop (𝓝 (diseaseFree (Fin 3))) :=
  ((thresholdTheorem 3 _ ringLatentCritical_valid).2.1 ringLatentCritical_R0.le).2.2 u hu h0

end SIRS.Latency.Examples
