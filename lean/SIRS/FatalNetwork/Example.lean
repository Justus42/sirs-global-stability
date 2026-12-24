module

public import SIRS.FatalNetwork.Main
public import SIRS.VaccinatedNetwork.PermanentExample

@[expose] public section

/-!
# The network theorem with deaths from the disease: an example

`ringFatal` is a one-way ring of three different cities with `1 < R0`, time unit one day. In every city people die from
the disease, and half of the newborn are vaccinated. The three cities satisfy different conditions.

* City `0`: lifelong immunity, (C). The susceptible are vaccinated, and the immune also die from the additional causes.
* City `1`: no vaccination of the susceptible, (B). Immunity lasts 180 days.
* City `2`: vaccination of the susceptible, and most people recover from the first stage, (B) with its second inequality.
-/

namespace SIRS.FatalNetwork.Examples

open SIRS.Examples

/-- Three cities with different rates. -/
noncomputable def ringFatal : Params (Fin 3) :=
  { WA := 0, WI := 4 • ringW, α := fun _ => 1 / 5, κ := ![1 / 3, 0, 1 / 3], γ := fun _ => 1 / 7,
    δ := ![0, 1 / 180, 1 / 180], ν := ![1 / 29200, 0, 1 / 1825], μ := fun _ => 1 / 29200, p := fun _ => 1 / 2,
    dA := fun _ => 1 / 1000, dY := fun _ => 1 / 200, dZ := ![1 / 100000, 1 / 100000, 0] }

theorem ringFatal_valid : ringFatal.Valid where
  WA_nonneg _ _ := le_rfl
  WI_nonneg i j := by
    change 0 ≤ 4 • ringW i j
    exact nsmul_nonneg (ringW_isIrreducible.nonneg i j) 4
  irreducible := TwoStage.isIrreducible_of_pos ringW_isIrreducible (fun i j => by
      change 0 ≤ 0 + 4 • ringW i j
      rw [zero_add]; exact nsmul_nonneg (ringW_isIrreducible.nonneg i j) 4) fun i j h => by
      change 0 < 0 + 4 • ringW i j
      rw [zero_add]; exact nsmul_pos h (by norm_num)
  α_pos _ := by norm_num [ringFatal]
  κ_nonneg i := by fin_cases i <;> norm_num [ringFatal]
  γ_nonneg _ := by norm_num [ringFatal]
  δ_nonneg i := by fin_cases i <;> norm_num [ringFatal]
  ν_nonneg i := by fin_cases i <;> norm_num [ringFatal]
  μ_nonneg _ := by norm_num [ringFatal]
  p_nonneg _ := by norm_num [ringFatal]
  p_le_one _ := by norm_num [ringFatal]
  dA_nonneg _ := by norm_num [ringFatal]
  dY_nonneg _ := by norm_num [ringFatal]
  dZ_nonneg i := by fin_cases i <;> norm_num [ringFatal]
  γμ_pos _ := by norm_num [ringFatal]
  δμ_pos i := by fin_cases i <;> norm_num [ringFatal]
  closed _ h := by norm_num [ringFatal] at h

/-- Every city satisfies (B) or (C), and none satisfies (A). -/
theorem ringFatal_cond : (∀ i, ringFatal.CondA i ∨ ringFatal.CondB i ∨ ringFatal.CondC i) ∧
    ∀ i, ¬ ringFatal.CondA i := by
  refine ⟨fun i => ?_, fun i h => by have := h.1; norm_num [ringFatal] at this⟩
  fin_cases i
  · exact Or.inr (Or.inr (by norm_num [ringFatal, Params.CondC]))
  · exact Or.inr (Or.inl ⟨by norm_num [ringFatal], Or.inl (by norm_num [ringFatal])⟩)
  · exact Or.inr (Or.inl ⟨by norm_num [ringFatal], Or.inr ⟨by norm_num [ringFatal], Or.inr (by norm_num [ringFatal])⟩⟩)

theorem ringFatal_R0 : 1 < ringFatal.R0 := by
  have hP := ringFatal_valid
  have hN := hP.toNet_valid
  by_contra! h
  rw [← hP.R0_eq] at h
  obtain ⟨v, hv, h3⟩ := exists_subinvariant_vector hN.reduced_valid (hN.R0_eq ▸ h)
  replace h3 : ∀ i, ∑ j, ringFatal.x₀ i / ringFatal.σ i * (0 * ringFatal.σ j + 4 • ringW i j * ringFatal.σ j
      * (ringFatal.α j / (ringFatal.γ j + ringFatal.μ j + ringFatal.dY j))) * v j
      ≤ (ringFatal.α i + ringFatal.κ i + ringFatal.μ i + ringFatal.dA i) * v i := fun i => by
    rw [← hP.x₀_eq i]; exact h3 i
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.x₀, Params.σ, Params.e, ringFatal, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- The whole threshold behaviour of `ringFatal`. Since `1 < R0`, all solutions with infection converge to the only
equilibrium with infection. -/
theorem ringFatal_thresholdLaw :
    ThresholdLaw ringFatal.field ringFatal.admissible ringFatal.infected ringFatal.diseaseFree ringFatal.R0 :=
  fatalTheorem 3 _ ringFatal_valid ringFatal_cond.1

end SIRS.FatalNetwork.Examples
