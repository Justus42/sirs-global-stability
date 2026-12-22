module

public import SIRS.TwoCity.Classical
public import SIRS.Examples

@[expose] public section

/-!
# Two different cities that satisfy all hypotheses of the two-city theorem

`W = [[1, 2], [1, 4]]`, `γ = (1, 3)`, `δ = (1, 1)`, with equilibrium `x* = (1/2, 1/2)`,
`y* = (1/4, 1/8)`, `z* = (1/4, 3/8)` and `R0 = 2`. The cities differ in all rates, `W` does not have
rank one, city 0 alone is not endemic (`W 0 0 = γ 0`), and `δ 1 < 3 / 4 * γ 1`, so
`ClassicalCondition` is checked directly and not through the condition on the rates.
-/

namespace SIRS.Examples

/-- Two different cities. -/
def mixed : Params (Fin 2) := ⟨!![1, 2; 1, 4], ![1, 3], ![1, 1]⟩

/-- Its endemic equilibrium. -/
noncomputable def mixedEq : State (Fin 2) := (![1 / 4, 1 / 8], ![1 / 4, 3 / 8])

theorem mixed_valid : mixed.Valid where
  irreducible := isIrreducible_of_pos fun i j => by fin_cases i <;> fin_cases j <;> norm_num [mixed]
  γ_pos i := by fin_cases i <;> norm_num [mixed]
  δ_pos i := by fin_cases i <;> norm_num [mixed]

theorem mixedEq_isEndemic : mixed.IsEndemic mixedEq where
  admissible := by
    constructor <;> intro i <;> fin_cases i <;> norm_num [mixedEq, State.x, State.y, State.z]
  y_ne_zero h := by simpa [mixedEq, State.y] using congrFun h 0
  stationary := by
    ext i <;> fin_cases i <;>
      norm_num [Params.field, Params.dy, Params.dz, mixed, mixedEq, State.x, State.y, State.z,
        Fin.sum_univ_two]

/-- `Q 0 = 1/12` and `Q 1 = 3/20`. -/
theorem mixed_condition : ClassicalCondition mixed mixedEq := by
  intro i
  fin_cases i <;>
    norm_num [couplingRatio, other, mixed, mixedEq, State.x, State.y, State.z]

/-- `W` does not have rank one. -/
theorem mixed_det : mixed.W.det ≠ 0 := by
  norm_num [mixed, Matrix.det_fin_two]

/-- The condition on the rates alone fails here. -/
theorem mixed_not_rates : ¬∀ i, 3 / 4 * mixed.γ i ≤ mixed.δ i := fun h => by
  have := h 1
  norm_num [mixed] at this

/-- The hypothesis `1 < R0` of the conjecture holds as well. -/
theorem mixed_one_lt_R0 : 1 < mixed.R0 := by
  have hmem : (2 : ℂ) ∈
      spectrum ℂ ((Matrix.diagonal (fun i => (mixed.γ i)⁻¹) * mixed.W).map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_two]
    norm_num [mixed, Matrix.algebraMap_matrix_apply]
  have hle : ‖(2 : ℂ)‖ₑ ≤ mixed.R0 := by
    rw [Params.R0, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) (2 : ℂ) hmem
  refine lt_of_lt_of_le ?_ hle
  rw [← ofReal_norm]
  norm_num

/-- The two-city theorem applies: positive weights and strict decrease. -/
theorem mixed_decreasing : (twoCityWeights mixed mixedEq).Pos ∧
    VStrictlyDecreasing mixed (twoCityWeights mixed mixedEq) mixedEq :=
  ⟨twoCityWeights_pos mixed_valid mixedEq_isEndemic,
    twoCity_strictlyDecreasing mixed_valid mixedEq_isEndemic mixed_condition⟩

end SIRS.Examples
