module

public import SIRS.VaccinatedNetwork.Statement
public import SIRS.TwoStage.Example

@[expose] public section

/-!
# Two infectious stages and vaccination in a network: checks of the target statement

* `field_eq_of_no_vaccination`, `nextGen_eq_of_no_vaccination`: for `ν = 0` the model and its
  next-generation matrix are those of `SIRS/TwoStage/Statement.lean`.
* `ringSlow`: a one-way ring of three cities that satisfies all hypotheses of the two target
  statements. Time unit one day: latent for 5 days, infectious for 7 days, immune for a year, vaccination
  every 5 years. `1 < R0`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

variable {ι : Type*}

theorem nextGen_eq_of_no_vaccination {P : Params ι} (hP : P.Valid) (h : ∀ i, P.ν i = 0) :
    P.nextGen = P.toParams.nextGen := by
  ext i j
  have : P.δ i + P.μ i ≠ 0 := by linarith [hP.δ_pos i, hP.μ_nonneg i]
  simp [Params.nextGen, TwoStage.Params.nextGen, Params.x₀, h, div_self this]

theorem field_eq_of_no_vaccination [Fintype ι] {P : Params ι} (h : ∀ i, P.ν i = 0) :
    P.field = P.toParams.field := by
  funext s
  simp [Params.field, TwoStage.Params.field, Params.dz, TwoStage.Params.dz, h, funext_iff]

namespace Examples

open SIRS.Examples

/-- Latent for 5 days, infectious for 7 days, immune for a year, vaccination every 5 years. -/
noncomputable def ringSlow : Params (Fin 3) :=
  { WA := 0, WI := ringW, α := fun _ => 1 / 5, κ := 0, γ := fun _ => 1 / 7, δ := fun _ => 1 / 365,
    μ := 0, ν := fun _ => 1 / 1825 }

theorem ringSlow_valid : ringSlow.Valid where
  WA_nonneg _ _ := le_rfl
  WI_nonneg i j := ringW_isIrreducible.nonneg i j
  irreducible := by
    have : ringSlow.WA + ringSlow.WI = ringW := zero_add _
    rw [this]; exact ringW_isIrreducible
  α_pos _ := by norm_num [ringSlow]
  κ_nonneg _ := le_rfl
  γ_nonneg _ := by norm_num [ringSlow]
  δ_pos _ := by norm_num [ringSlow]
  ν_nonneg _ := by norm_num [ringSlow]
  μ_nonneg _ := le_rfl
  γμ_pos _ := by norm_num [ringSlow]

theorem ringSlow_condD (i : Fin 3) : ringSlow.CondD i := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · norm_num [ringSlow]
  · norm_num [ringSlow, Params.Γ]
  · norm_num [ringSlow, Params.Γ] at h

/-- The infection rates of `ringSlow` in the model with one stage and the same `R0`. -/
noncomputable def ringSlowReduced : SIRS.Params (Fin 3) :=
  ⟨Matrix.of fun i j => 5 / 6 * ringW i j, fun _ => 1 / 7, fun _ => 1⟩

theorem ringSlow_R0 : 1 < ringSlow.R0 := by
  have h1 : ringSlow.nextGen = Matrix.of fun i j => (5 / 6 * ringW i j) / (1 / 7) := by
    ext i j
    norm_num [Params.nextGen, Params.x₀, ringSlow]
    ring
  have h2 : ringSlow.R0 = ringSlowReduced.R0 := by
    rw [Params.R0, h1]
    exact spectralRadius_div_eq_R0 (Matrix.of fun i j => 5 / 6 * ringW i j)
      (g := fun _ => (1 / 7 : ℝ)) (fun _ => by norm_num) _
  have hV : ringSlowReduced.Valid := by
    refine ⟨TwoStage.isIrreducible_of_pos ringW_isIrreducible (fun i j => ?_) fun i j h => ?_,
      fun _ => by norm_num [ringSlowReduced], fun _ => by norm_num [ringSlowReduced]⟩
    · exact mul_nonneg (by norm_num) (ringW_isIrreducible.nonneg i j)
    · exact mul_pos (by norm_num) h
  rw [h2]
  by_contra! h
  obtain ⟨v, hv, h3⟩ := (R0_le_one_iff hV).1 h
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [ringSlowReduced, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

end Examples

end SIRS.VaccinatedNetwork
