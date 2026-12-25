module

public import SIRS.AgeStructure.Reproduction

@[expose] public section

/-!
# SIRS with age structure: several equilibria with infection

`counterexample` proves `CounterexampleTheorem` of `SIRS/AgeStructure/Statement.lean`: an SIRS model with age
structure and separable mixing, `R0` about 10 and at least three equilibria with infection. By
`not_uniquenessClaim` the equilibrium with infection is therefore not always unique.
-/

open Set MeasureTheory

namespace SIRS.AgeStructure

theorem counterexample : CounterexampleTheorem := fun _ hB =>
  ⟨valid hB, separable hB, ⟨r0, hasR0 hB, lt_r0, r0_lt⟩, threeEndemic hB⟩

/-- The force of infection only depends on the infected at the ages up to `ω`. -/
theorem force_congr (P : Params) (hω : 0 ≤ P.ω) {I I' : ℝ → ℝ} (h : EqOn I I' (Icc 0 P.ω)) (a : ℝ) :
    P.force I a = P.force I' a :=
  intervalIntegral.integral_congr fun σ hσ => by
    rw [uIcc_of_le hω] at hσ
    simp only [h hσ]

theorem not_uniquenessClaim : ¬ UniquenessClaim := by
  intro hU
  obtain ⟨hV, hS, ⟨r, hr, h10, -⟩, S₁, I₁, R₁, S₂, I₂, R₂, S₃, I₃, R₃, e₁, e₂, -, hlt⟩ :=
    counterexample 1 one_pos
  have h12 := (hU _ hV hS ⟨r, hr, by linarith⟩ _ _ _ _ _ _ e₁ e₂).2.1
  exact absurd (force_congr _ hV.ω_pos.le h12 0) (hlt 0 ⟨le_rfl, hV.ω_pos⟩).2.1.ne

end SIRS.AgeStructure
