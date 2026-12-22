module

public import SIRS.TwoCity.ClassicalExample
public import SIRS.Dynamics.ClassicalV

@[expose] public section

/-!
# Two cities: every solution converges to the endemic equilibrium

Under `ClassicalCondition`, or under `3 / 4 * γ i ≤ δ i` in both cities. As a control, the known case
of one city follows in the same way.
-/

open Filter Topology

namespace SIRS

variable {P : Params (Fin 2)} {e : State (Fin 2)}

/-- **Two cities, `ClassicalCondition`:** every solution with an admissible start and `y ≠ 0`
converges to `e`. The start may have a single infected city. -/
theorem twoCity_tendsto (hP : P.Valid) (he : P.IsEndemic e) (hB : ClassicalCondition P e)
    {u : ℝ → State (Fin 2)} (hu : P.IsSolution u) (h0 : (u 0).Admissible) (hy : (u 0).y ≠ 0) :
    Tendsto u atTop (𝓝 e) :=
  tendsto_of_VStrictlyDecreasing hP he (twoCityWeights_pos hP he)
    (twoCity_strictlyDecreasing hP he hB) hu h0 hy

/-- **Two cities, `ClassicalCondition`:** the statement of the conjecture for these rates. The
condition contains the equilibrium `e`, so `e` is given here. -/
theorem twoCity_globallyStable (hP : P.Valid) (he : P.IsEndemic e)
    (hB : ClassicalCondition P e) : GloballyStable P :=
  globallyStable_of_VStrictlyDecreasing hP he (twoCityWeights_pos hP he)
    (twoCity_strictlyDecreasing hP he hB)

/-- **Two cities, condition on the rates only:** if `1 < R0` and `3 / 4 * γ i ≤ δ i` in both cities,
then there is exactly one endemic equilibrium, every solution with an admissible start and `y ≠ 0`
converges to it, and every admissible start does have a solution for all times. Nothing about the
equilibrium or about solutions is assumed. -/
theorem twoCity_globallyStable_of_rates (hP : P.Valid) (hR : 1 < P.R0)
    (h : ∀ i, 3 / 4 * P.γ i ≤ P.δ i) : GloballyStable P ∧ GlobalExistence P := by
  obtain ⟨e, he⟩ := exists_isEndemic hP hR
  exact ⟨twoCity_globallyStable hP he (classicalCondition_of_rates hP he h),
    Params.globalExistence hP.nonneg⟩

/-- **Control, one city:** the known case of the conjecture. -/
theorem oneCity_conjecture : GlobalStabilityConjectureFor 1 := fun P hP hR => by
  obtain ⟨e, he⟩ := exists_isEndemic hP hR
  exact globallyStable_of_VStrictlyDecreasing hP he (oneCityWeights_pos hP he)
    (oneCity_strictlyDecreasing hP he)

namespace Examples

/-- The two different cities of `ClassicalExample.lean` satisfy all hypotheses of
`twoCity_globallyStable`. -/
theorem mixed_globallyStable : GloballyStable mixed ∧ GlobalExistence mixed :=
  ⟨twoCity_globallyStable mixed_valid mixedEq_isEndemic mixed_condition,
    Params.globalExistence mixed_valid.nonneg⟩

/-- Two different cities with fast loss of immunity: `W = [[1, 2], [3, 1]]`, `γ = δ = (3/2, 2)`. -/
noncomputable def fast : Params (Fin 2) := ⟨!![1, 2; 3, 1], ![3 / 2, 2], ![3 / 2, 2]⟩

theorem fast_valid : fast.Valid where
  irreducible := isIrreducible_of_pos fun i j => by fin_cases i <;> fin_cases j <;> norm_num [fast]
  γ_pos i := by fin_cases i <;> norm_num [fast]
  δ_pos i := by fin_cases i <;> norm_num [fast]

theorem fast_one_lt_R0 : 1 < fast.R0 := by
  have hmem : (2 : ℂ) ∈
      spectrum ℂ ((Matrix.diagonal (fun i => (fast.γ i)⁻¹) * fast.W).map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_two]
    norm_num [fast, Matrix.algebraMap_matrix_apply]
  have hle : ‖(2 : ℂ)‖ₑ ≤ fast.R0 := by
    rw [Params.R0, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) (2 : ℂ) hmem
  refine lt_of_lt_of_le ?_ hle
  rw [← ofReal_norm]
  norm_num

/-- These rates satisfy all hypotheses of `twoCity_globallyStable_of_rates`. -/
theorem fast_globallyStable : GloballyStable fast ∧ GlobalExistence fast :=
  twoCity_globallyStable_of_rates fast_valid fast_one_lt_R0 fun i => by
    fin_cases i <;> norm_num [fast]

end Examples

end SIRS
