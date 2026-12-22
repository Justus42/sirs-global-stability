module

public import SIRS.FastWaning.Main
public import SIRS.Examples

@[expose] public section

/-!
# Three cities in a one-way ring

City `0` is infected only by city `1`, city `1` only by city `2`, city `2` only by city `0`, and
nobody is infected inside the own city: `W i i = 0`. The matrix is irreducible but far from
symmetric, and all recovery rates differ.

* `ring`: immunity is lost faster than people recover, in every city.
* `ringMixed`: faster in city `0`, equally fast in city `1`, slower in city `2`.
-/

open Set Filter Topology

namespace SIRS.Examples

/-- The one-way ring with recovery rates `1, 2, 3`. -/
def ringW : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 0; 0, 0, 4; 6, 0, 0]

/-- Rates with `γ i < δ i` in every city. -/
noncomputable def ring : Params (Fin 3) := ⟨ringW, ![1, 2, 3], ![2, 3, 4]⟩

/-- Rates with `γ 0 < δ 0`, `γ 1 = δ 1` and `δ 2 < γ 2`. -/
noncomputable def ringMixed : Params (Fin 3) := ⟨ringW, ![1, 2, 3], ![2, 2, 5 / 2]⟩

theorem ringW_isIrreducible : ringW.IsIrreducible where
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [ringW]
  connected := by
    let _ := Matrix.toQuiver ringW
    have e0 : (0 : Fin 3) ⟶ 1 := ⟨by norm_num [ringW]⟩
    have e1 : (1 : Fin 3) ⟶ 2 := ⟨by norm_num [ringW]⟩
    have e2 : (2 : Fin 3) ⟶ 0 := ⟨by norm_num [ringW]⟩
    have p0 : Quiver.Path (0 : Fin 3) 0 := ((e0.toPath).cons e1).cons e2
    -- from any city to city `0`, and from there with at least one step to any city
    have to0 : ∀ i : Fin 3, Nonempty (Quiver.Path i 0) := by
      intro i
      fin_cases i
      · exact ⟨Quiver.Path.nil⟩
      · exact ⟨(e1.toPath).cons e2⟩
      · exact ⟨e2.toPath⟩
    have from0 : ∀ j : Fin 3, ∃ p : Quiver.Path (0 : Fin 3) j, 0 < p.length := by
      intro j
      fin_cases j
      · exact ⟨((e0.toPath).cons e1).cons e2, by simp⟩
      · exact ⟨e0.toPath, by simp⟩
      · exact ⟨(e0.toPath).cons e1, by simp⟩
    intro i j
    obtain ⟨p⟩ := to0 i
    obtain ⟨q, hq⟩ := from0 j
    exact ⟨p.comp q, by rw [Quiver.Path.length_comp]; omega⟩

theorem ring_valid : ring.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ring]
  δ_pos i := by fin_cases i <;> norm_num [ring]

theorem ringMixed_valid : ringMixed.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringMixed]
  δ_pos i := by fin_cases i <;> norm_num [ringMixed]

/-- `2` is an eigenvalue of `diag(γ)⁻¹ * W`, so `1 < R0`. -/
theorem one_lt_R0_of_ringW {P : Params (Fin 3)} (hW : P.W = ringW) (hγ : P.γ = ![1, 2, 3]) :
    1 < P.R0 := by
  have hmem : (2 : ℂ) ∈
      spectrum ℂ ((Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_three, hW, hγ]
    simp [ringW, Matrix.algebraMap_matrix_apply]
    norm_num
  have hle : ‖(2 : ℂ)‖ₑ ≤ P.R0 := by
    rw [Params.R0, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) (2 : ℂ) hmem
  refine lt_of_lt_of_le ?_ hle
  rw [← ofReal_norm]
  norm_num

/-- The theorem applies to `ring`. -/
theorem ring_globallyStable : GloballyStable ring :=
  globallyStable_of_le ring_valid (one_lt_R0_of_ringW rfl rfl)
    fun i => by fin_cases i <;> norm_num [ring]

/-- The general theorem applies to `ringMixed`, where immunity lasts longer than the infection in
one city. -/
theorem ringMixed_globallyStable : GloballyStable ringMixed :=
  globallyStable_of_waning ringMixed_valid (one_lt_R0_of_ringW rfl rfl)
    fun i => by fin_cases i <;> norm_num [ringMixed, ringW, Fin.sum_univ_three]

end SIRS.Examples
