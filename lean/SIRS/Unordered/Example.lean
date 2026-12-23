module

public import SIRS.Unified.SpecialCases
public import SIRS.Unordered.Main

@[expose] public section

/-!
# Two cities in which the susceptible die faster than the infected

`pair`: in city `0` the susceptible die twice as fast as the infected and the immune, in city `1` three times
as fast. So the order that `Unified.Params.Valid` demands is violated in both cities. City `0` satisfies
condition (Z), but neither (K) nor (B). City `1` satisfies condition (B), but not (Z). So `pair_tendsto` is an
instance of the new theorem that needs both conditions and that the earlier theorem does not cover.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered.Examples

/-- Two cities with infection within and between them. -/
noncomputable def pair : Params (Fin 2) where
  W := !![3, 6; 3, 1]
  g _ _ := fun y => y
  γ _ := 1
  δ _ := 1
  ν _ := 0
  μS := ![1, 3]
  μI := ![1 / 2, 1]
  μR := ![1 / 2, 1]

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
  deaths i := Or.inl (by fin_cases i <;> norm_num [pair])

/-- The earlier theorem does not apply: the order is violated in both cities. -/
theorem pair_not_ordered (i : Fin 2) : pair.μI i < pair.μS i := by
  fin_cases i <;> norm_num [pair]

/-- The equilibrium with infection. -/
noncomputable def pairE : State (Fin 2) := (![1 / 6, 1 / 2], fun _ => 1, ![2 / 3, 1 / 2])

theorem pairE_mem : pairE ∈ pair.admissible := fun i => by
  refine ⟨?_, ?_, ?_, fun h => absurd h ?_⟩ <;> fin_cases i <;>
    norm_num [pair, pairE, State.x, State.y, State.z]

theorem pairE_infected : pairE ∈ infected (Fin 2) := ⟨0, by norm_num [pairE, State.y]⟩

theorem pairE_field : pair.field pairE = 0 := by
  refine State.ext fun i => ⟨?_, ?_, ?_⟩ <;> fin_cases i <;>
    norm_num [Params.field, Params.newInfections, pair, pairE, State.x, State.y, State.z,
      Fin.sum_univ_two]

theorem pair_R0 : 1 < pair.R0 := by
  by_contra! h
  exact ((thresholdTheorem 2 pair pair_valid).2.1 h).1 pairE pairE_mem pairE_infected pairE_field

/-! ### City `0` -/

theorem pair_conditionZ : ConditionZ pair 0 :=
  conditionZ_of_double pair_valid (by norm_num [pair]) (by norm_num [pair]) (by norm_num [pair])

theorem pair_not_conditionK : ¬ ConditionK pair 0 := fun h => by
  have := h 1 one_pos (by norm_num [pair])
  norm_num [pair] at this

theorem pair_not_conditionB_zero : ¬ ConditionB pair pairE 0 := fun h => by
  have h1 := (h.2.1 (by norm_num [pair, pairE, State.x])).1
  have h2 : margin (pair.μS 0 + pair.ν 0) (pair.γ 0 + pair.μI 0) (pair.δ 0 + pair.μR 0) (pair.γ 0)
      (pair.δ 0) (pair.ν 0) ≤ 1 := (min_le_left _ _).trans (by norm_num [pair])
  generalize margin _ _ _ _ _ _ = ε at h1 h2
  norm_num [pair, pairE, State.x, State.y, Fin.sum_univ_two] at h1
  linarith

/-! ### City `1` -/

theorem pair_conditionB : ConditionB pair pairE 1 :=
  conditionB_of_no_vaccination pair_valid pairE_mem pairE_infected pairE_field (by norm_num [pair]) rfl
    (by norm_num [pair]) (by norm_num [pair, pairE, State.x, State.z])

theorem pair_not_conditionZ : ¬ ConditionZ pair 1 := fun h => by
  have := h 1 one_pos (by norm_num [pair])
  norm_num [pair] at this

/-- **Every solution with infection converges**, although the susceptible die twice and three times as fast
as the infected and the immune. -/
theorem pair_tendsto {u : ℝ → State (Fin 2)} (hu : Solves pair.field u) (h0 : u 0 ∈ pair.admissible)
    (h1 : u 0 ∈ infected (Fin 2)) : Tendsto u atTop (𝓝 pairE) := by
  obtain ⟨-, -, e, -, -, -, huniq, -, hc⟩ := (thresholdTheorem 2 pair pair_valid).2.2 pair_R0
  obtain rfl := huniq pairE pairE_mem pairE_infected pairE_field
  refine hc (fun i => ?_) u hu h0 h1
  fin_cases i
  · exact Or.inl pair_conditionZ
  · exact Or.inr pair_conditionB

end SIRS.Unified.Unordered.Examples
