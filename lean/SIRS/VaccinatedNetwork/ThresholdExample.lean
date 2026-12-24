module

public import SIRS.VaccinatedNetwork.Threshold

@[expose] public section

/-!
# Two infectious stages and vaccination in a network: the threshold, two examples

Both networks are one-way rings of three cities, time unit one day.

* `ringRare`: people recover faster from the first stage (3 days) than from the second one (7 days), so none
  of the conditions (d), (e), (e') holds. Few contacts, `R0 ≤ 1`: the disease dies out.
* `ringSlow` of `SIRS/VaccinatedNetwork/Example.lean`, which satisfies (d) and has `1 < R0`: the whole
  threshold behaviour.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork.Examples

open SIRS.Examples Latency

/-- Quick recovery from the first stage, and few contacts. -/
noncomputable def ringRare : Params (Fin 3) :=
  { WA := 0, WI := Matrix.of fun i j => 1 / 28 * ringW i j, α := fun _ => 1 / 5, κ := fun _ => 1 / 3,
    γ := fun _ => 1 / 7, δ := fun _ => 1 / 365, μ := 0, ν := fun _ => 1 / 1825 }

theorem ringRare_valid : ringRare.Valid where
  WA_nonneg _ _ := le_rfl
  WI_nonneg i j := mul_nonneg (by norm_num) (ringW_isIrreducible.nonneg i j)
  irreducible := by
    have : ringRare.WA + ringRare.WI = Matrix.of fun i j => 1 / 28 * ringW i j := zero_add _
    rw [this]
    exact TwoStage.isIrreducible_of_pos ringW_isIrreducible
      (fun i j => mul_nonneg (by norm_num) (ringW_isIrreducible.nonneg i j))
      fun i j h => mul_pos (by norm_num) h
  α_pos _ := by norm_num [ringRare]
  κ_nonneg _ := by norm_num [ringRare]
  γ_nonneg _ := by norm_num [ringRare]
  δ_pos _ := by norm_num [ringRare]
  ν_nonneg _ := by norm_num [ringRare]
  μ_nonneg _ := le_rfl
  γμ_pos _ := by norm_num [ringRare]

/-- None of the conditions holds, in no city. -/
theorem ringRare_not_covered (i : Fin 3) (ξ : ℝ) :
    ¬ ringRare.CondD i ∧ ¬ ringRare.CondE i ξ ∧ ¬ ringRare.CondE' i := by
  have h : ¬ ringRare.κ i ≤ ringRare.γ i := by norm_num [ringRare]
  exact ⟨fun h1 => h h1.1, fun h1 => h h1.1, fun h1 => h h1.1⟩

theorem ringRare_R0 : ringRare.R0 ≤ 1 := by
  rw [ringRare_valid.R0_eq]
  refine (R0_le_one_iff ringRare_valid.reduced_valid).2 ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
  fin_cases i <;> norm_num [Params.reduced, TwoStage.Params.W, Params.x₀, ringRare, ringW,
    Fin.sum_univ_three]

/-- **The disease dies out** in this network. -/
theorem ringRare_extinction {u : ℝ → State (Fin 3)} (hu : Solves ringRare.field u)
    (h0 : u 0 ∈ admissible (Fin 3)) : Tendsto u atTop (𝓝 ringRare.diseaseFree) :=
  ((unconditionalTheorem 3 _ ringRare_valid).2.1 ringRare_R0).2.2 u hu h0

/-- The whole threshold behaviour of `ringSlow`. -/
theorem ringSlow_thresholdLaw : ThresholdLaw ringSlow.field (admissible (Fin 3))
    ringSlow.toParams.infected ringSlow.diseaseFree ringSlow.R0 :=
  thresholdTheorem 3 _ ringSlow_valid fun i => Or.inl (ringSlow_condD i)

end SIRS.VaccinatedNetwork.Examples
