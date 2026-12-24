module
public import SIRS.FatalNetwork.Counterexample.Statement
public import SIRS.FatalNetwork.Main
/-! Reviewer's check: consequences of `CounterexampleStatement`, no part of the project. -/
open Set Filter Topology

namespace SIRS.FatalNetwork.Review

/-- With the proved theorems the network must contain a city with waning immunity, vaccination and deaths of the
immune, there is exactly one equilibrium with infection, and the solution misses it. -/
theorem consequences (h : CounterexampleStatement) :
    ∃ (n : ℕ) (P : Params (Fin n)), P.Valid ∧ 1 < P.R0 ∧
      (∃ i, 0 < P.δ i ∧ 0 < P.ν i ∧ 0 < P.dZ i) ∧
      (∀ i, 0 < P.δ i → ¬ (P.CondA i ∨ P.CondB i ∨ P.CondC i)) ∧
      (∀ i, P.δ i = 0 → P.CondA i ∧ P.CondB i ∧ P.CondC i) ∧
      ∃ e, (e ∈ P.admissible ∧ e ∈ P.infected ∧ P.field e = 0) ∧
        ∃ u : ℝ → State (Fin n), Solves P.field u ∧ u 0 ∈ P.infected ∧ (∀ t, 0 ≤ t → u t ∈ P.admissible) ∧
          ¬ Tendsto u atTop (𝓝 e) ∧ ¬ Tendsto u atTop (𝓝 P.diseaseFree) := by
  obtain ⟨n, P, hV, hR, hr, hW, hk, u, hu, ha, hi, hn⟩ := h
  have hU := unconditionalTheorem n P hV
  have hk2 : ∀ i, P.δ i = 0 → P.CondA i ∧ P.CondB i ∧ P.CondC i := fun i hi => by
    rcases hk i with h | h
    · exact absurd hi h.1.ne'
    · exact ⟨⟨(hr i).2.2.1, (hr i).2.2.2.1, h.2.2⟩, ⟨(hr i).2.2.2.2.1, .inl h.2.1⟩, hi⟩
  have hk1 : ∀ i, 0 < P.δ i → ¬ (P.CondA i ∨ P.CondB i ∨ P.CondC i) := fun i hi => by
    rcases hk i with h | h
    · rintro (c | c | c)
      · exact h.2.2.ne' c.2.2
      · rcases c.2 with c | c
        · exact h.2.1.ne' c
        · exact h.2.2.ne' c.1
      · exact h.1.ne' c
    · exact absurd h.1 hi.ne'
  obtain ⟨e, he, -⟩ := (hU.2.2 hR).1
  obtain ⟨w, hw0, hw, hwa, hwu⟩ := hU.1 (u 0) ha
  refine ⟨n, P, hV, hR, ?_, hk1, hk2, e, he, u, hu, hi, fun t ht => hwu u rfl hu t ht ▸ hwa t ht, hn _, hn _⟩
  · by_contra hc
    have hall : ∀ i, P.δ i = 0 := fun i => (hk i).elim (fun h => absurd ⟨i, h⟩ hc) fun h => h.1
    obtain ⟨-, -, e', -, -, -, -, -, h5⟩ := (fatalTheorem n P hV fun i => .inl (hk2 i (hall i)).1).2.2 hR
    exact hn e' (h5 u hu ha hi)

/-- The first inequality of (B) holds with equality in every city. -/
theorem first_ineq {n : ℕ} {P : Params (Fin n)} {i} (h : P.dA i = 0 ∧ P.dY i = 0 ∧ P.κ i = P.γ i) :
    P.κ i * (P.α i + P.κ i + P.dA i) = P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i := by
  rw [h.1, h.2.1, h.2.2]; ring

/-- `FatalTheorem` without its condition on the cities is refuted. -/
theorem refutes (h : CounterexampleStatement) : ¬ ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field P.admissible P.infected P.diseaseFree P.R0 := fun hc => by
  obtain ⟨n, P, hV, hR, -, -, -, u, hu, ha, hi, hn⟩ := h
  obtain ⟨-, -, e, -, -, -, -, -, h5⟩ := (hc n P hV).2.2 hR
  exact hn e (h5 u hu ha hi)

end SIRS.FatalNetwork.Review

open SIRS.FatalNetwork.Review
#print axioms consequences
#print axioms refutes
#print SIRS.FatalNetwork.CounterexampleStatement
