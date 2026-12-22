import SIRS.TwoCity.ClassicalExample
import SIRS.Dynamics.ClassicalV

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

end Examples

end SIRS
