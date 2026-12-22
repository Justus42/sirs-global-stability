module

public import Mathlib

@[expose] public section

/-!
# Weights that balance an irreducible matrix

`exists_balancing_weights`: if `A` is nonnegative and positive wherever the irreducible matrix `W`
is, there are `c i > 0` such that the matrix `c i * A i j` has equal row and column sums.

This is the only place where a fact of Perron-Frobenius type is used. It is proved directly: the
matrix `diag(row sums) - A` kills the constant vector, so it also has a left null vector, and the
absolute values of that vector are the weights.
-/

namespace SIRS

variable {ι : Type*} [Fintype ι]

theorem exists_balancing_weights [Nonempty ι] {W A : Matrix ι ι ℝ} (hW : W.IsIrreducible)
    (hA : ∀ i j, 0 ≤ A i j) (hWA : ∀ i j, 0 < W i j → 0 < A i j) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ i, ∑ j, c i * A i j = ∑ j, c j * A j i := by
  classical
  set R : ι → ℝ := fun i => ∑ j, A i j with hR
  have hdet : (Matrix.diagonal R - A).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h => ?_, funext fun i => ?_⟩
    · exact one_ne_zero (congrFun h (Classical.arbitrary ι))
    · rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
      simp [Matrix.mulVec, dotProduct, hR]
  obtain ⟨d, hd0, hd⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hd' : ∀ i, d i * R i = ∑ j, d j * A j i := fun i => by
    have h := congrFun hd i
    rw [Matrix.vecMul_sub, Pi.sub_apply, Matrix.vecMul_diagonal, Pi.zero_apply, sub_eq_zero] at h
    simpa [Matrix.vecMul, dotProduct] using h
  have hR0 : ∀ i, 0 ≤ R i := fun i => Finset.sum_nonneg fun j _ => hA i j
  -- the absolute values satisfy an inequality in every coordinate, and the sums over `i` agree
  have hle : ∀ i, |d i| * R i ≤ ∑ j, |d j| * A j i := fun i => by
    calc |d i| * R i = |∑ j, d j * A j i| := by rw [← hd' i, abs_mul, abs_of_nonneg (hR0 i)]
      _ ≤ ∑ j, |d j * A j i| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hA j i)]
  have hsum : ∑ i, |d i| * R i = ∑ i, ∑ j, |d j| * A j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [hR, Finset.mul_sum]
  have heq : ∀ i, |d i| * R i = ∑ j, |d j| * A j i := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 hsum i (Finset.mem_univ i)
  refine ⟨fun i => |d i|, fun i => ?_, fun i => by rw [← Finset.mul_sum]; exact heq i⟩
  -- a zero spreads backwards along the edges, hence to all of `ι`
  refine (abs_nonneg (d i)).lt_of_ne' fun hi => hd0 (funext fun j => ?_)
  have step : ∀ k l, 0 < W k l → |d l| = 0 → |d k| = 0 := fun k l hkl hl => by
    have h1 := heq l
    rw [hl, zero_mul] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
      mul_nonneg (abs_nonneg (d m)) (hA m l)).1 h1.symm k (Finset.mem_univ k)
    exact (mul_eq_zero.1 h2).resolve_right (hWA k l hkl).ne'
  let _ := Matrix.toQuiver W
  obtain ⟨p, -⟩ := hW.connected j i
  have hall : ∀ {b : ι} (_ : Quiver.Path j b), |d b| = 0 → |d j| = 0 := by
    intro b p
    induction p with
    | nil => exact id
    | cons _ a ih => exact fun h => ih (step _ _ a.down h)
  exact abs_eq_zero.1 (hall p hi)

end SIRS
