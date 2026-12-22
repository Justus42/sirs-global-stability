module

public import SIRS.Unified.Extinction
public import SIRS.Unified.LyapunovV

@[expose] public section

/-!
# The unified threshold theorem

`Unified.thresholdTheorem`: a proof of `Unified.ThresholdTheorem` as stated in
`SIRS/Unified/Statement.lean`. The earlier theorems follow from it in
`SIRS/Unified/SpecialCases.lean`.
-/

open Set Filter Topology

namespace SIRS.Unified

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- If there is an equilibrium with infection, the disease-free state is not stable. -/
theorem not_stable_diseaseFree (hP : P.Valid) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : ¬ StableIn P.field P.admissible P.diseaseFree := by
  have hin := inner_of_equilibrium hP he hI hF
  obtain ⟨i₀, hi₀⟩ := id hI
  refine not_stableIn (e := e) (fun h => hi₀ (by rw [h]; rfl)) fun η hη => ?_
  -- a state between the disease-free state and `e`, close to the former
  let s : ℝ → State ι := fun a => (1 - a) • P.diseaseFree + a • e
  have hs : Continuous s := by fun_prop
  have h0 : s 0 = P.diseaseFree := by simp [s]
  obtain ⟨a, ⟨ha, ha1⟩, ha0⟩ : ∃ a, (dist (s a) P.diseaseFree < η ∧ a < 1) ∧ 0 < a := by
    have h1 : ∀ᶠ a in 𝓝 (0 : ℝ), dist (s a) P.diseaseFree < η := by
      have h2 : Tendsto (fun a => dist (s a) P.diseaseFree) (𝓝 0) (𝓝 (dist (s 0) P.diseaseFree)) :=
        (hs.dist continuous_const).tendsto 0
      rw [h0, dist_self] at h2
      exact h2.eventually_lt_const hη
    have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), dist (s a) P.diseaseFree < η ∧ a < 1 :=
      nhdsWithin_le_nhds (h1.and (eventually_lt_nhds one_pos))
    exact (h2.and self_mem_nhdsWithin).exists
  have hsa : s a ∈ P.admissible := fun i => by
    obtain ⟨a1, a2, a3, a4⟩ := he i
    obtain ⟨b1, b2, b3, b4⟩ := hP.diseaseFree_mem i
    have ha2 : 0 ≤ 1 - a := by linarith
    refine ⟨add_nonneg (mul_nonneg ha2 b1) (mul_nonneg ha0.le a1),
      add_nonneg (mul_nonneg ha2 b2) (mul_nonneg ha0.le a2),
      add_nonneg (mul_nonneg ha2 b3) (mul_nonneg ha0.le a3), fun h => ?_⟩
    change (1 - a) * P.diseaseFree.x i + a * e.x i + ((1 - a) * P.diseaseFree.y i + a * e.y i)
      + ((1 - a) * P.diseaseFree.z i + a * e.z i) = 1
    linear_combination (1 - a) * b4 h + a * a4 h
  have hsI : s a ∈ infected ι := ⟨i₀, by
    change (1 - a) * 0 + a * e.y i₀ ≠ 0
    rw [mul_zero, zero_add]
    exact (mul_pos ha0 (hin i₀).2.1).ne'⟩
  obtain ⟨u, hu0, hu, -⟩ := exists_unique_solution hP hsa
  exact ⟨u, hu, hu0 ▸ hsa, hu0 ▸ ha, (stable_and_tendsto hP he hI hF).2 u hu (hu0 ▸ hsa)
    (hu0 ▸ hsI)⟩

/-- **The full threshold behaviour**, for any finite set of cities and all valid rates. -/
theorem thresholdLaw [DecidableEq ι] (hP : P.Valid) :
    ThresholdLaw P.field P.admissible (infected ι) P.diseaseFree P.R0 := by
  refine ⟨fun s hs => exists_unique_solution hP hs, fun hR => ⟨fun e he hI hF => ?_,
    extinction_of_R0_le_one hP hR⟩, fun hR => ?_⟩
  · have h1 := (extinction_of_R0_le_one hP hR).2 _ (solves_const hF) he
    obtain ⟨i, hi⟩ := hI
    rw [tendsto_nhds_unique tendsto_const_nhds h1] at hi
    exact hi rfl
  · obtain ⟨e, he, hI, hF⟩ := hP.exists_equilibrium hR
    obtain ⟨hstab, hconv⟩ := stable_and_tendsto hP he hI hF
    exact ⟨not_stable_diseaseFree hP he hI hF,
      fun u hu h0 h1 => tendsto_of_not_infected hP hu h0 h1,
      e, he, hI, hF, fun e' he' hI' hF' => tendsto_nhds_unique tendsto_const_nhds
        (hconv _ (solves_const hF') he' hI'), hstab, hconv⟩

/-- **The unified threshold theorem**, exactly as stated in `SIRS/Unified/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdLaw hP

end SIRS.Unified
