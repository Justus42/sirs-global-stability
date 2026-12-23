module

public import SIRS.Unified.SpecialCases
public import SIRS.Unordered.Main

@[expose] public section

/-!
# Two cities in which the susceptible die faster than the infected

`pair`: the susceptible die at the rate `2`, the infected and the immune at the rate `1`. So the order that
`Unified.Params.Valid` demands is violated, and condition (K) is violated as well. Condition (B) holds, and
`pair_tendsto` is an instance of the new theorem that the earlier one does not cover.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered.Examples

/-- Two cities with infection within and between them. -/
noncomputable def pair : Params (Fin 2) where
  W := !![1, 3; 3, 1]
  g _ _ := fun y => y
  γ _ := 1
  δ _ := 1
  ν _ := 0
  μS _ := 2
  μI _ := 1
  μR _ := 1

theorem pair_valid : Valid pair where
  irreducible := by
    have h : ∀ i j, 0 < pair.W i j := fun i j => by
      fin_cases i <;> fin_cases j <;> norm_num [pair]
    refine ⟨fun i j => (h i j).le, ?_⟩
    let _ := Matrix.toQuiver pair.W
    intro i j
    have e : i ⟶ j := ⟨h i j⟩
    exact ⟨e.toPath, by simp⟩
  saturating _ _ := isSaturating_id
  γ_pos _ := one_pos
  δ_pos _ := one_pos
  ν_nonneg _ := le_rfl
  deaths _ := Or.inl ⟨two_pos, one_pos, one_pos⟩

/-- The earlier theorem does not apply. -/
theorem pair_not_ordered : ¬ pair.Valid := fun h => by
  have := h.μS_le_μI 0
  norm_num [pair] at this

/-- Condition (K) is violated in both cities. -/
theorem pair_not_conditionK (i : Fin 2) : ¬ ConditionK pair i := fun h => by
  have := h 1 one_pos (by norm_num [pair])
  norm_num [pair] at this

/-- The equilibrium with infection. -/
noncomputable def pairE : State (Fin 2) := (fun _ => 1 / 2, fun _ => 2 / 3, fun _ => 1 / 3)

theorem pairE_mem : pairE ∈ pair.admissible := fun _ =>
  ⟨by norm_num [pairE, State.x], by norm_num [pairE, State.y], by norm_num [pairE, State.z],
    fun h => absurd h two_ne_zero⟩

theorem pairE_infected : pairE ∈ infected (Fin 2) := ⟨0, by norm_num [pairE, State.y]⟩

theorem pairE_field : pair.field pairE = 0 := by
  refine State.ext fun i => ⟨?_, ?_, ?_⟩ <;> fin_cases i <;>
    norm_num [Params.field, Params.newInfections, pair, pairE, State.x, State.y, State.z,
      Fin.sum_univ_two]

theorem pair_R0 : 1 < pair.R0 := by
  by_contra! h
  exact ((thresholdTheorem 2 pair pair_valid).2.1 h).1 pairE pairE_mem pairE_infected pairE_field

theorem pair_conditionB (i : Fin 2) : ConditionB pair pairE i :=
  conditionB_of_no_vaccination pair_valid pairE_mem pairE_infected pairE_field two_pos rfl
    (by norm_num [pair]) (by norm_num [pair, pairE, State.x, State.z])

/-- **Every solution with infection converges**, although the susceptible die twice as fast as the infected
and the immune. -/
theorem pair_tendsto {u : ℝ → State (Fin 2)} (hu : Solves pair.field u) (h0 : u 0 ∈ pair.admissible)
    (h1 : u 0 ∈ infected (Fin 2)) : Tendsto u atTop (𝓝 pairE) := by
  obtain ⟨-, -, e, -, -, -, huniq, -, hc⟩ := (thresholdTheorem 2 pair pair_valid).2.2 pair_R0
  obtain rfl := huniq pairE pairE_mem pairE_infected pairE_field
  exact hc (fun i => Or.inr (pair_conditionB i)) u hu h0 h1

end SIRS.Unified.Unordered.Examples
