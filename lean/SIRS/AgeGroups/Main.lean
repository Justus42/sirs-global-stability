module

public import SIRS.AgeGroups.Instability

@[expose] public section

/-!
# Tudor's conjecture of 1985 fails

The parts are `at_most_three` (`Unique.lean`), `fourGroups_theorem` (`Examples.lean`) and `threeGroups_theorem`
(`Instability.lean`).
-/

namespace SIRS.AgeGroups

/-- **The conjecture fails**, also for positive rates and contacts: its first half with four groups, its second
half with three. -/
theorem conjecture_fails : ConjectureFailsTheorem := by
  obtain ⟨h₁, h₂, s₁, hs₁, s₂, hs₂, -, -, h, -, -⟩ := fourGroups_theorem
  obtain ⟨k₁, k₂, e, he, hn⟩ := threeGroups_theorem
  exact ⟨fun H => h (H _ h₁ h₂ hs₁ hs₂), fun H => hn (H _ k₁ k₂ e (he ▸ rfl)).1⟩

/-- So `TudorConjecture` is false for three and for four groups. -/
theorem not_tudorConjecture : ¬ TudorConjecture 3 ∧ ¬ TudorConjecture 4 :=
  ⟨fun h => conjecture_fails.2 h.2, fun h => conjecture_fails.1 h.1⟩

/-- With at most three groups the first half of the conjecture is true. -/
theorem uniqueHalf_of_le_three {n : ℕ} (hn : n ≤ 3) : UniqueHalf n := fun P h _ s hs s' hs' =>
  at_most_three n hn P h.valid h.lifelong s s' hs.2 hs'.2 (fun i => (hs.1 i).2.1) fun i => (hs'.1 i).2.1

end SIRS.AgeGroups
