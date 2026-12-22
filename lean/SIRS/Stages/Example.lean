module

public import SIRS.Stages.OneStage
public import SIRS.Threshold.Example

@[expose] public section

/-!
# Any number of stages: the hypotheses can be satisfied on both sides of the threshold

Two cities with three stages each, and no infection inside a city.

* City 0: a chain. Everybody starts in stage 0 (latent, not infectious), moves to stage 1 (infectious)
  and then to stage 2 (not infectious any more). `r = 1`, no births and deaths.
* City 1: half of the infected start in stage 0, half in stage 1, and they move back and forth. Nobody
  who gets infected ever reaches stage 2, but people in stage 2 would be infectious. `r = 1`, `μ = 1`.

Stages 0 and 1 of city 1 infect city 0 at the rate `β`. The next-generation matrix is
`!![0, β / 2; 2, 0]`, so `R0 = sqrt β`. For `β = 2` it is above the threshold, for `β = 1` exactly at
the threshold.
-/

open Set Filter Topology

namespace SIRS.Stages.Examples

/-- The rates of the example. -/
noncomputable def twoCities (β : ℝ) : Params fun _ : Fin 2 => Fin 3 where
  W := ![![![0, 0, 0], ![β, β, 5]], ![![0, 8, 0], ![0, 0, 0]]]
  b := ![![1, 0, 0], ![1 / 2, 1 / 2, 0]]
  T := ![!![0, 1, 0; 0, 0, 1; 0, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 0]]
  r := ![1, 1]
  δ := ![1 / 100, 3]
  μ := ![0, 1]

/-- The expected times, by hand. -/
theorem twoCities_time (β : ℝ) : (twoCities β).time
    = ![!![1 / 2, 1 / 4, 1 / 4; 0, 1 / 2, 1 / 2; 0, 0, 1],
        !![3 / 8, 1 / 8, 0; 1 / 8, 3 / 8, 0; 0, 0, 1 / 2]] := by
  funext i
  refine Matrix.inv_eq_right_inv ?_
  ext p q
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
    norm_num [twoCities, Params.outRate, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.diagonal_apply, Fin.ext_iff]

theorem twoCities_nextGen (β : ℝ) : (twoCities β).nextGen = !![0, β / 2; 2, 0] := by
  ext i j
  simp only [Params.nextGen, Params.offspring, Matrix.of_apply, twoCities_time]
  fin_cases i <;> fin_cases j <;> simp [twoCities, Fin.sum_univ_three] <;> ring

theorem twoCities_valid {β : ℝ} (hβ : 0 < β) : (twoCities β).Valid where
  W_nonneg i j q := by
    fin_cases i <;> fin_cases j <;> fin_cases q <;> simp [twoCities, hβ.le]
  b_nonneg i q := by fin_cases i <;> fin_cases q <;> simp [twoCities]
  b_sum i := by fin_cases i <;> norm_num [twoCities, Fin.sum_univ_three]
  T_nonneg i p q := by fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [twoCities]
  r_pos i := by fin_cases i <;> simp [twoCities]
  δ_pos i := by fin_cases i <;> norm_num [twoCities]
  μ_nonneg i := by fin_cases i <;> simp [twoCities]
  irreducible := by
    rw [twoCities_nextGen, Matrix.isIrreducible_iff_exists_pow_pos (fun i j => by
      fin_cases i <;> fin_cases j <;> simp; positivity)]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, two_pos, by simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hβ]⟩
    · exact ⟨1, one_pos, by simp [hβ]⟩
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨2, two_pos, by simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hβ]⟩

/-- For `β = 2` the example is above the threshold. -/
theorem twoCities_R0 : 1 < (twoCities 2).R0 := by
  by_contra! h
  obtain ⟨a, ha, h1⟩ := exists_subinvariant_weights (twoCities_valid two_pos) h
  have a0 := h1 0
  have a1 := h1 1
  have b0 := ha 0
  simp [twoCities_nextGen, Fin.sum_univ_two] at a0 a1
  linarith

/-- Above the threshold there is a stable equilibrium with infection. -/
theorem twoCities_stable : ∃ e ∈ admissible (fun _ : Fin 2 => Fin 3), e ∈ (twoCities 2).infected ∧
    (twoCities 2).field e = 0 ∧ StableIn (twoCities 2).field (admissible _) e := by
  obtain ⟨-, -, e, he, hI, hF, -, hs, -⟩ :=
    (thresholdTheorem 2 (fun _ => 3) _ (twoCities_valid two_pos)).2.2 twoCities_R0
  exact ⟨e, he, hI, hF, hs⟩

/-- For `β = 1` the example is exactly at the threshold. -/
theorem twoCities_critical_R0 : (twoCities 1).R0 = 1 := by
  have hP := twoCities_valid one_pos
  refine le_antisymm ?_ ?_
  · rw [hP.R0_eq, hP.lumped.R0_eq, R0_le_one_iff hP.lumped.reduced]
    refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
    change ∑ j, (twoCities 1).nextGen i j * ((twoCities 1).r j + (twoCities 1).μ j) * 1
      ≤ ((twoCities 1).r i + (twoCities 1).μ i) * 1
    rw [twoCities_nextGen]
    fin_cases i <;> norm_num [twoCities, Fin.sum_univ_two]
  · have hmem : (1 : ℂ) ∈ spectrum ℂ ((twoCities 1).nextGen.map (algebraMap ℝ ℂ)) := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Matrix.det_fin_two, twoCities_nextGen]
      simp
    rw [Params.R0, spectralRadius_eq_of_unital]
    have h := le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) (1 : ℂ) hmem
    simpa using h

/-- Exactly at the threshold every admissible solution converges to the disease-free state. -/
theorem twoCities_critical_extinction {u : ℝ → State fun _ : Fin 2 => Fin 3}
    (hu : Solves (twoCities 1).field u) (h0 : u 0 ∈ admissible _) :
    Tendsto u atTop (𝓝 (diseaseFree _)) :=
  ((thresholdTheorem 2 (fun _ => 3) _ (twoCities_valid one_pos)).2.1
    twoCities_critical_R0.le).2.2 u hu h0

end SIRS.Stages.Examples
