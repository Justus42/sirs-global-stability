module

public import SIRS.FatalNetwork.CityMain
public import SIRS.FatalNetwork.FastRecovery.Main
public import SIRS.FatalNetwork.NetConverge
public import SIRS.FatalNetwork.NetExtinction
public import SIRS.FatalNetwork.Newborn

@[expose] public section

/-!
# The network theorem with deaths from the disease: the proof

* `Params.Valid.solutions`, `Params.Valid.of_R0_le_one`, `Params.Valid.of_one_lt_R0`: what holds without (A), (B), (C).
* `Params.Valid.globallyStable`: the equilibrium with infection is stable and attracts all solutions with infection, if
  every city is good (`City.Good`).
* `fatalTheorem`, `unconditionalTheorem`: the two statements.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.Params

variable {ι : Type*} [Fintype ι] {P : Params ι}

namespace Valid

variable (hP : P.Valid)

include hP

/-- **Existence and uniqueness of solutions.** -/
theorem solutions {s : State ι} (hs : s ∈ P.admissible) : ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧
    (∀ t, 0 ≤ t → u t ∈ P.admissible) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t :=
  hP.conj.solutions (hP.toNet_valid.exists_unique_solution ((hP.conj.adm s).2 hs))

/-- An equilibrium with infection in the new coordinates. -/
theorem isEndemic_iff {s : State ι} : P.toNet.IsEndemic (P.toState s) ↔
    s ∈ P.admissible ∧ s ∈ P.infected ∧ P.field s = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(hP.conj.adm s).1 h1, (hP.conj.inf s).1 h2, ?_⟩
    have := hP.conj.symm.zero h3
    rwa [hP.ofState_toState] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(hP.conj.adm s).2 h1, (hP.conj.inf s).2 h2, hP.conj.zero h3⟩

variable [DecidableEq ι]

theorem not_endemic (hR : P.R0 ≤ 1) : ∀ e ∈ P.admissible, e ∈ P.infected → P.field e ≠ 0 := fun _ h1 h2 h3 =>
  hP.toNet_valid.not_isEndemic (by rw [hP.R0_eq]; exact hR) _ (hP.isEndemic_iff.2 ⟨h1, h2, h3⟩)

/-- **The infection dies out if `R0 ≤ 1`.** -/
theorem of_R0_le_one (hR : P.R0 ≤ 1) (hc : ∀ i, P.ν i = 0 ∨ P.dZ i = 0 ∨ P.δ i = 0) :
    StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ P.admissible → Tendsto u atTop (𝓝 P.diseaseFree) := by
  rw [← hP.R0_eq] at hR
  refine ⟨hP.conj.stable ?_, fun u hu h0 => hP.conj.tendsto ?_⟩
  · rw [hP.toState_free]
    exact hP.toNet_valid.stable_free hR hc
  · rw [hP.toState_free]
    exact hP.toNet_valid.tendsto_of_R0_le_one hR hc (hP.conj.solves u hu) ((hP.conj.adm _).2 h0)

/-- **What holds for `1 < R0` without further conditions.** -/
theorem of_one_lt_R0 (hR : 1 < P.R0) :
    (∃! e, e ∈ P.admissible ∧ e ∈ P.infected ∧ P.field e = 0) ∧ ¬ StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ P.admissible → u 0 ∉ P.infected →
        Tendsto u atTop (𝓝 P.diseaseFree) := by
  rw [← hP.R0_eq] at hR
  obtain ⟨s, hs⟩ := hP.toNet_valid.exists_isEndemic hR
  refine ⟨⟨P.ofState s, hP.isEndemic_iff.1 (by rwa [hP.toState_ofState]), fun e he => ?_⟩, fun h => ?_, fun u hu h0 hI => ?_⟩
  · rw [← hP.toNet_valid.isEndemic_unique hs (hP.isEndemic_iff.2 he), hP.ofState_toState]
  · refine hP.toNet_valid.not_stable_free hs (hP.conj.symm.stable ?_)
    rwa [← hP.toState_free, hP.ofState_toState]
  · refine hP.conj.tendsto ?_
    rw [hP.toState_free]
    exact hP.toNet_valid.tendsto_of_not_infected (hP.conj.solves u hu) ((hP.conj.adm _).2 h0)
      fun h => hI ((hP.conj.inf _).1 h)

omit [DecidableEq ι] in
/-- **Global stability of the equilibrium with infection**, if every city is good. -/
theorem globallyStable {e : State ι} (he : e ∈ P.admissible ∧ e ∈ P.infected ∧ P.field e = 0)
    (hg : ∀ i, (P.toNet.cityAt (P.toState e) i).Good) : StableIn P.field P.admissible e ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ P.infected → Tendsto u atTop (𝓝 e) := by
  have hs := hP.isEndemic_iff.2 he
  obtain ⟨p₁, p₂, ρ, D, E, hc⟩ := Net.exists_choice hg
  exact ⟨hP.conj.stable (hP.toNet_valid.stable_endemic hs hc), fun u hu h0 hI => hP.conj.tendsto
    (hP.toNet_valid.tendsto_endemic hs hc (hP.conj.solves u hu) ((hP.conj.adm _).2 h0) ((hP.conj.inf _).2 hI))⟩

/-- **The whole threshold behaviour**, if every city is good. -/
theorem thresholdLaw (hc : ∀ i, P.ν i = 0 ∨ P.dZ i = 0 ∨ P.δ i = 0)
    (hg : ∀ e, P.toNet.IsEndemic e → ∀ i, (P.toNet.cityAt e i).Good) :
    ThresholdLaw P.field P.admissible P.infected P.diseaseFree P.R0 := by
  refine ⟨fun s hs => hP.solutions hs, fun hR => ⟨hP.not_endemic hR, hP.of_R0_le_one hR hc⟩, fun hR => ?_⟩
  obtain ⟨⟨e, he, huniq⟩, h1, h2⟩ := hP.of_one_lt_R0 hR
  obtain ⟨h3, h4⟩ := hP.globallyStable he (hg _ (hP.isEndemic_iff.2 he))
  exact ⟨h1, h2, e, he.1, he.2.1, he.2.2, fun e' h5 h6 h7 => huniq e' ⟨h5, h6, h7⟩, h3, h4⟩

end Valid

end Params

/-- **A city with (A), (B) or (C) is good.** -/
theorem Params.Valid.good {ι : Type*} [Fintype ι] {P : Params ι} (hP : P.Valid) {e : State ι} (he : P.toNet.IsEndemic e)
    {i : ι} (hc : P.CondA i ∨ P.CondB i ∨ P.CondC i) : (P.toNet.cityAt e i).Good := by
  have h := hP.toNet_valid.cityAt_ok he i
  by_cases hA : P.CondA i
  · exact h.good (Or.inl hA)
  rcases (hP.δ_nonneg i).eq_or_lt with hδ | hδ
  · exact h.good (Or.inr (Or.inr hδ.symm))
  obtain ⟨hγ, hB⟩ := (hc.resolve_left hA).resolve_right hδ.ne'
  rcases le_or_gt (P.κ i * (P.α i + P.κ i + P.dA i)) (P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i) with h1 | h1
  · exact h.good (Or.inr (Or.inl ⟨hγ, h1, hB.imp_right And.left⟩))
  · exact h.good_fast ⟨hγ, h1, hB.imp_right fun h2 => ⟨h2.1, by
      have h3 := h2.2.resolve_left h1.not_ge
      change P.κ i * (P.δ i - (P.γ i + P.dY i)) ≤ P.α i * P.γ i
      linarith⟩⟩ hδ hA

/-- **The theorem**, exactly as stated in `SIRS/FatalNetwork/Statement.lean`. -/
theorem fatalTheorem : FatalTheorem := fun _ _ hP hc =>
  hP.thresholdLaw (fun i => by
    rcases hc i with h | h | h
    · exact Or.inr (Or.inl h.2.2)
    · exact h.2.imp_right fun h1 => Or.inl h1.1
    · exact Or.inr (Or.inr h)) fun _ he i => hP.good he (hc i)

/-- **What holds without (A), (B), (C)**, exactly as stated in `SIRS/FatalNetwork/Statement.lean`. -/
theorem unconditionalTheorem : UnconditionalTheorem := fun _ _ hP =>
  ⟨fun _ hs => hP.solutions hs, fun hR => ⟨hP.not_endemic hR, hP.of_R0_le_one hR⟩, hP.of_one_lt_R0⟩

end SIRS.FatalNetwork
