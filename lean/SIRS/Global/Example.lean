module

public import SIRS.Global.Main
public import SIRS.FastWaning.Example

@[expose] public section

/-!
# The hypotheses can be satisfied where the earlier theorems do not apply

`ringSlow`: the one-way ring of `FastWaning/Example.lean`, but immunity lasts 100 to 300 times longer
than the infection.
-/

namespace SIRS.Examples

/-- The one-way ring with very slow loss of immunity. -/
noncomputable def ringSlow : Params (Fin 3) := ⟨ringW, ![1, 2, 3], fun _ => 1 / 100⟩

theorem ringSlow_valid : ringSlow.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringSlow]
  δ_pos i := by norm_num [ringSlow]

/-- The condition of the theorem on fast loss of immunity fails here. -/
theorem ringSlow_not_fastWaning : ¬ FastWaning ringSlow := fun h => by
  have := h 0
  norm_num [ringSlow, ringW, Fin.sum_univ_three] at this

/-- The general theorem applies. -/
theorem ringSlow_globallyStable : GloballyStable ringSlow :=
  globalStabilityConjecture 3 ringSlow ringSlow_valid (one_lt_R0_of_ringW rfl rfl)

end SIRS.Examples
