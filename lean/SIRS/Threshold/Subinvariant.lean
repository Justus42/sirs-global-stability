module

public import SIRS.Model

@[expose] public section

/-!
# If `R0 ≤ 1`, some positive vector is not enlarged by the infection

`exists_subinvariant_vector`: there are `v i > 0` with `∑ j, W i j * v j ≤ γ i * v i`.

This is a fact of Perron-Frobenius type, which Mathlib does not contain. The proof:

1. for `r > 1` some power satisfies `‖A ^ N‖ ≤ r ^ N` (Gelfand's formula), `A = diag(γ)⁻¹ W`;
2. then `v = ∑ k < N, r⁻¹ ^ k * A ^ k * 1` satisfies `A v ≤ r v`;
3. by compactness of the simplex this survives the limit `r → 1`;
4. irreducibility makes the limit positive.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι]

/-- A power of `A` is small if the spectral radius is at most `1 < r`. -/
theorem exists_pow_row_sum_le [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hR : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≤ 1) {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∑ j, (A ^ N) i j ≤ r ^ N := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  have h1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius
    (A.map (algebraMap ℝ ℂ))
  have h2 : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < ENNReal.ofReal r :=
    hR.trans_lt (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hr)
  obtain ⟨N, hN, hN0⟩ :=
    ((h1.eventually (eventually_lt_nhds h2)).and (eventually_gt_atTop 0)).exists
  refine ⟨N, hN0, fun i => ?_⟩
  have h3 : ‖A.map (algebraMap ℝ ℂ) ^ N‖ ≤ r ^ N := by
    have h4 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hN
    have h5 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h4.le
      (Nat.cast_nonneg N)
    rwa [← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ (by exact_mod_cast hN0.ne'),
      Real.rpow_one, Real.rpow_natCast] at h5
  refine le_trans ?_ h3
  have h6 : A.map (algebraMap ℝ ℂ) ^ N = (A ^ N).map (algebraMap ℝ ℂ) :=
    (map_pow (algebraMap ℝ ℂ).mapMatrix A N).symm
  have hpow : ∀ i j, 0 ≤ (A ^ N) i j := Matrix.pow_apply_nonneg hA N
  rw [h6, Matrix.linfty_opNorm_def]
  have h7 := Finset.le_sup (f := fun i => ∑ j, ‖(A ^ N).map (algebraMap ℝ ℂ) i j‖₊)
    (Finset.mem_univ i)
  refine le_trans (le_of_eq ?_) (NNReal.coe_le_coe.2 h7)
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [abs_of_nonneg (hpow i j)]

/-- For every `r > 1` there is a vector with entries `≥ 1` that `A` enlarges at most by `r`. -/
theorem exists_almost_subinvariant [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hR : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≤ 1) {r : ℝ} (hr : 1 < r) :
    ∃ v : ι → ℝ, (∀ i, 1 ≤ v i) ∧ ∀ i, ∑ j, A i j * v j ≤ r * v i := by
  obtain ⟨N, hN0, hN⟩ := exists_pow_row_sum_le hA hR hr
  have hr0 : 0 < r := one_pos.trans hr
  let g : ℕ → ι → ℝ := fun k i => r⁻¹ ^ k * ∑ j, (A ^ k) i j
  have hg0 : ∀ k i, 0 ≤ g k i := fun k i => mul_nonneg (pow_nonneg (inv_nonneg.2 hr0.le) k)
    (Finset.sum_nonneg fun j _ => Matrix.pow_apply_nonneg hA k i j)
  have hg1 : ∀ i, g 0 i = 1 := fun i => by simp [g, Matrix.one_apply]
  have hgN : ∀ i, g N i ≤ 1 := fun i => by
    have h := mul_le_mul_of_nonneg_left (hN i) (pow_nonneg (inv_nonneg.2 hr0.le) N)
    rwa [← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow] at h
  have hstep : ∀ k i, ∑ j, A i j * g k j = r * g (k + 1) i := fun k i => by
    simp only [g, pow_succ' A, Matrix.mul_apply]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, pow_succ']
    field_simp
  refine ⟨fun i => ∑ k ∈ Finset.range N, g k i, fun i => ?_, fun i => ?_⟩
  · rw [← hg1 i]
    exact Finset.single_le_sum (f := fun k => g k i) (fun k _ => hg0 k i) (Finset.mem_range.2 hN0)
  · have h1 : ∑ j, A i j * ∑ k ∈ Finset.range N, g k j
        = r * ∑ k ∈ Finset.range N, g (k + 1) i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hstep k i]
    have h2 := Finset.sum_range_succ (fun k => g k i) N
    have h3 := Finset.sum_range_succ' (fun k => g k i) N
    have h4 := hgN i
    have h5 := hg1 i
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) hr0.le

/-- **If `R0 ≤ 1`, there are `v i > 0` with `∑ j, W i j * v j ≤ γ i * v i`.** -/
theorem exists_subinvariant_vector [DecidableEq ι] {P : Params ι} (hP : P.Valid)
    (hR : P.R0 ≤ 1) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => 1, fun i => (hι.false i).elim, fun i => (hι.false i).elim⟩
  set A : Matrix ι ι ℝ := Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W with hAdef
  have hAij : ∀ i j, A i j = (P.γ i)⁻¹ * P.W i j := fun i j => by rw [hAdef, Matrix.diagonal_mul]
  have hA : ∀ i j, 0 ≤ A i j := fun i j => by
    rw [hAij]
    exact mul_nonneg (inv_nonneg.2 (hP.γ_pos i).le) (hP.irreducible.nonneg i j)
  -- vectors in the simplex that `A` enlarges at most by `1 + 1 / (n + 1)`
  let S : Set (ι → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
  have hS : IsCompact S := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ fun v hv =>
      ⟨hv.1, fun i => ?_⟩
    · have : S = (⋂ i, {v | 0 ≤ v i}) ∩ {v | ∑ i, v i = 1} := by
        ext v
        simp [S]
      rw [this]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · change v i ≤ 1
      rw [← hv.2]
      exact Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)
  let K : ℕ → Set (ι → ℝ) := fun n =>
    S ∩ ⋂ i, {v | ∑ j, A i j * v j ≤ (1 + 1 / ((n : ℝ) + 1)) * v i}
  have hcl : ∀ n, IsClosed (⋂ i, {v : ι → ℝ | ∑ j, A i j * v j ≤ (1 + 1 / ((n : ℝ) + 1)) * v i}) :=
    fun n => isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  have hKc : ∀ n, IsCompact (K n) := fun n => hS.inter_right (hcl n)
  obtain ⟨v, hv⟩ : (⋂ n, K n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K (fun n v hv => ?_)
      (fun n => ?_) (hKc 0) fun n => (hKc n).isClosed
    · refine ⟨hv.1, mem_iInter.2 fun i => ?_⟩
      have h0 : ∑ j, A i j * v j ≤ (1 + 1 / (((n + 1 : ℕ) : ℝ) + 1)) * v i := mem_iInter.1 hv.2 i
      have h1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (hv.1.1 i))
    · have h1 : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
      obtain ⟨w, hw1, hw⟩ := exists_almost_subinvariant hA hR h1
      have hw0 : 0 < ∑ i, w i :=
        Finset.sum_pos (fun i _ => one_pos.trans_le (hw1 i)) Finset.univ_nonempty
      refine ⟨fun i => (∑ i, w i)⁻¹ * w i, ⟨fun i => mul_nonneg (inv_nonneg.2 hw0.le)
        (zero_le_one.trans (hw1 i)), ?_⟩, mem_iInter.2 fun i => ?_⟩
      · rw [← Finset.mul_sum, inv_mul_cancel₀ hw0.ne']
      · have h2 := mul_le_mul_of_nonneg_left (hw i) (inv_nonneg.2 hw0.le)
        rw [Finset.mul_sum] at h2
        calc ∑ j, A i j * ((∑ i, w i)⁻¹ * w j) = ∑ j, (∑ i, w i)⁻¹ * (A i j * w j) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ ≤ _ := h2
          _ = _ := by ring
  have hv0 : ∀ i, 0 ≤ v i := (mem_iInter.1 hv 0).1.1
  have hv1 : ∑ i, v i = 1 := (mem_iInter.1 hv 0).1.2
  have hsub : ∀ i, ∑ j, A i j * v j ≤ v i := fun i => by
    have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) * v i) atTop (𝓝 ((1 + 0) * v i)) :=
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
    have h2 := ge_of_tendsto' h1 fun n => mem_iInter.1 (mem_iInter.1 hv n).2 i
    linarith
  have hW : ∀ i, ∑ j, P.W i j * v j ≤ P.γ i * v i := fun i => by
    have h1 := mul_le_mul_of_nonneg_left (hsub i) (hP.γ_pos i).le
    rw [Finset.mul_sum] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h1
    rw [hAij]
    have := (hP.γ_pos i).ne'
    field_simp
  -- a zero of `v` would spread to all cities
  refine ⟨v, fun i => (hv0 i).lt_of_ne' fun hi => ?_, hW⟩
  have step : ∀ i j, 0 < P.W i j → v i = 0 → v j = 0 := by
    intro i j hWij hi
    have h1 := hW i
    rw [hi, mul_zero] at h1
    have h2 : ∀ k ∈ Finset.univ, 0 ≤ P.W i k * v k := fun k _ =>
      mul_nonneg (hP.irreducible.nonneg i k) (hv0 k)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (le_antisymm h1 (Finset.sum_nonneg h2)) j
      (Finset.mem_univ j)
    exact (mul_eq_zero.1 h3).resolve_left hWij.ne'
  have hall : ∀ j, v j = 0 := by
    intro j
    let _ := Matrix.toQuiver P.W
    obtain ⟨p, -⟩ := hP.irreducible.connected i j
    induction p with
    | nil => exact hi
    | cons _ a ih => exact step _ _ a.down ih
  simp [hall] at hv1

end SIRS
