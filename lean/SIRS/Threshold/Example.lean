module

public import SIRS.Threshold.Main
public import SIRS.Global.Example

@[expose] public section

/-!
# The hypotheses can be satisfied on both sides of the threshold and exactly on it

* `ringSlow` (from `Global/Example.lean`): `1 < R0`.
* `ringCritical`: the same one-way ring of three cities with twice the recovery rates; here `R0 = 1`.
* `R0_le_one_iff`: a criterion for `R0 ≤ 1` without eigenvalues.
-/

open Set Filter Topology

namespace SIRS

/-- `R0 ≤ 1` holds exactly if there are `v i > 0` with `∑ j, W i j * v j ≤ γ i * v i`. -/
theorem R0_le_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Params ι} (hP : P.Valid) :
    P.R0 ≤ 1 ↔ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i := by
  refine ⟨exists_subinvariant_vector hP, fun ⟨v, hv, hvW⟩ => ?_⟩
  by_contra! hR
  obtain ⟨r, w, hr, hw, hw0, hrw⟩ := exists_growing_vector hP hR
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hw0
  -- the city where `w i / v i` is largest
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => w i / v i)
    ⟨i₀, Finset.mem_univ i₀⟩
  have hpos : 0 < w k / v k := (div_pos ((hw i₀).lt_of_ne' hi₀) (hv i₀)).trans_le
    (hk i₀ (Finset.mem_univ i₀))
  have hwk : 0 < w k := (div_pos_iff_of_pos_right (hv k)).1 hpos
  have h1 : ∑ j, P.W k j * w j ≤ P.γ k * w k := by
    calc ∑ j, P.W k j * w j ≤ ∑ j, w k / v k * (P.W k j * v j) := Finset.sum_le_sum fun j _ => by
          have h2 := (div_le_iff₀ (hv j)).1 (hk j (Finset.mem_univ j))
          have h3 := mul_le_mul_of_nonneg_left h2 (hP.irreducible.nonneg k j)
          linarith
      _ = w k / v k * ∑ j, P.W k j * v j := (Finset.mul_sum _ _ _).symm
      _ ≤ w k / v k * (P.γ k * v k) := mul_le_mul_of_nonneg_left (hvW k) hpos.le
      _ = P.γ k * w k := by have := (hv k).ne'; field_simp
  have h4 := mul_pos (hP.γ_pos k) hwk
  have h5 := mul_pos (sub_pos.2 hr) h4
  linarith [hrw k]

namespace Examples

/-- The one-way ring with infection rates `2, 4, 6` and recovery rates `2, 4, 6`. -/
noncomputable def ringCritical : Params (Fin 3) := ⟨ringW, ![2, 4, 6], fun _ => 1 / 100⟩

theorem ringCritical_valid : ringCritical.Valid where
  irreducible := ringW_isIrreducible
  γ_pos i := by fin_cases i <;> norm_num [ringCritical]
  δ_pos i := by norm_num [ringCritical]

/-- The boundary case is not empty: here `R0` is exactly `1`. -/
theorem ringCritical_R0 : ringCritical.R0 = 1 := by
  refine le_antisymm ((R0_le_one_iff ringCritical_valid).2 ⟨fun _ => 1, fun _ => one_pos,
    fun i => ?_⟩) ?_
  · fin_cases i <;> norm_num [ringCritical, ringW, Fin.sum_univ_three]
  · have hmem : (1 : ℂ) ∈ spectrum ℂ ((Matrix.diagonal (fun i => (ringCritical.γ i)⁻¹)
        * ringCritical.W).map (algebraMap ℝ ℂ)) := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Matrix.det_fin_three]
      simp [ringCritical, ringW]
    rw [Params.R0, spectralRadius_eq_of_unital]
    have h := le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) (1 : ℂ) hmem
    simpa using h

/-- Exactly at the threshold every admissible solution converges to the disease-free state. -/
theorem ringCritical_extinction {u : ℝ → State (Fin 3)} (hu : ringCritical.IsSolution u)
    (h0 : (u 0).Admissible) : Tendsto u atTop (𝓝 (diseaseFree (Fin 3))) :=
  ((thresholdTheorem 3 ringCritical ringCritical_valid).2.1 ringCritical_R0.le).2.2 u hu h0

/-- Above the threshold there is a stable endemic equilibrium. -/
theorem ringSlow_stable : ∃ e, ringSlow.IsEndemic e ∧ LyapunovStable ringSlow e := by
  obtain ⟨-, -, e, he, -, hs, -⟩ := (thresholdTheorem 3 ringSlow ringSlow_valid).2.2
    (one_lt_R0_of_ringW rfl rfl)
  exact ⟨e, he, hs⟩

end Examples

end SIRS
