module

public import SIRS.FatalNetwork.Counterexample.Final
public import SIRS.FatalNetwork.WiderMain

/-!
Reviewer's check for pull request 252, no part of the project: how the new condition fits with the counterexample.
Needs a finished `lake build SIRS.FatalNetwork.Counterexample.Final SIRS.FatalNetwork.WiderMain`.
-/

@[expose] public section

open Set Filter Topology

namespace Review

open SIRS.FatalNetwork
open SIRS (Solves ThresholdLaw)

/-- `WiderFatalTheorem` without the comparison of the death rates (`Milder`). -/
def WithoutMilder : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → (∀ i, P.CondA i ∨ (0 < P.γ i ∧ (P.ν i = 0 ∨
    (P.κ i * (P.α i + P.κ i + P.dA i) ≤ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i ∨
      P.κ i * (P.δ i + P.dZ i) ≤ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i))) ∨ P.CondC i) →
    ThresholdLaw P.field P.admissible P.infected P.diseaseFree P.R0

/-- **Without `Milder` the theorem is false.** So the condition is not decoration. -/
theorem not_withoutMilder : ¬ WithoutMilder := fun h => by
  obtain ⟨n, P, hP, hR, hr, -, -, u, hu, h0, hI, hn⟩ := Counterexample.counterexample
  obtain ⟨-, -, e, -, -, -, -, -, he⟩ := (h n P hP fun i => by
    obtain ⟨-, -, h1, h2, h3, h4⟩ := hr i
    exact Or.inr (Or.inl ⟨h3, Or.inr (Or.inl (by rw [h1, h2, h4]; linarith))⟩)).2.2 hR
  exact hn e (he u hu h0 hI)

/-- In every network as in `CounterexampleStatement`, a city violates the new condition exactly if it is of the first
kind, and then it violates both comparisons of death rates. No contradiction to `widerFatalTheorem`. -/
theorem kinds {n : ℕ} {P : Params (Fin n)} (hr : ∀ i, P.dA i = 0 ∧ P.dY i = 0)
    (hk : ∀ i, (0 < P.δ i ∧ 0 < P.ν i ∧ 0 < P.dZ i) ∨ (P.δ i = 0 ∧ P.ν i = 0 ∧ P.dZ i = 0)) (i : Fin n) :
    (¬ (P.CondA i ∨ P.WiderB i ∨ P.CondC i) ↔ 0 < P.dZ i) ∧ (0 < P.dZ i → P.dA i < P.dZ i ∧ P.dY i < P.dZ i) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => by rw [(hr i).1, (hr i).2]; exact ⟨h, h⟩⟩
  · rcases hk i with h1 | h1
    · exact h1.2.2
    · exact (h (Or.inr (Or.inr h1.1))).elim
  · obtain ⟨h1, h2, -⟩ := (hk i).resolve_right fun h1 => h.ne' h1.2.2
    rintro (h3 | h3 | h3)
    · exact h.ne' h3.2.2
    · rcases h3.2 with h4 | h4
      · exact h2.ne' h4
      · have h5 := h4.1.1
        rw [(hr i).1] at h5
        exact h5.not_gt h
    · exact h1.ne' h3

end Review

#print axioms Review.not_withoutMilder
#print axioms Review.kinds
