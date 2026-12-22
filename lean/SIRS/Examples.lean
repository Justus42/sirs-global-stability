module

public import SIRS.OneCity

@[expose] public section

/-!
# Examples: the hypotheses can be satisfied
-/

namespace SIRS.Examples

/-- One city with `W = 2`, `γ = δ = 1`. -/
def one : Params (Fin 1) := ⟨!![2], fun _ => 1, fun _ => 1⟩

/-- Its endemic equilibrium `x* = 1/2`, `y* = z* = 1/4`. -/
noncomputable def oneEq : State (Fin 1) := (fun _ => 1 / 4, fun _ => 1 / 4)

/-- Two identical cities with all `W i j = 1` and `γ = δ = 1`. -/
def two : Params (Fin 2) := ⟨!![1, 1; 1, 1], fun _ => 1, fun _ => 1⟩

/-- Its endemic equilibrium. -/
noncomputable def twoEq : State (Fin 2) := (fun _ => 1 / 4, fun _ => 1 / 4)

/-- A matrix with positive entries is irreducible. -/
theorem isIrreducible_of_pos {ι : Type*} {A : Matrix ι ι ℝ} (h : ∀ i j, 0 < A i j) :
    A.IsIrreducible where
  nonneg i j := (h i j).le
  connected i j := by
    let _ := Matrix.toQuiver A
    exact ⟨Quiver.Hom.toPath ⟨h i j⟩, Nat.one_pos⟩

theorem one_valid : one.Valid where
  irreducible := isIrreducible_of_pos fun i j => by fin_cases i; fin_cases j; norm_num [one]
  γ_pos _ := one_pos
  δ_pos _ := one_pos

theorem one_R0 : one.R0 = 2 := by
  rw [oneCity_R0 one_valid]
  norm_num [one]

theorem oneEq_isEndemic : one.IsEndemic oneEq where
  admissible := by constructor <;> intro i <;> norm_num [oneEq, State.x, State.y, State.z]
  y_ne_zero h := by simpa [oneEq, State.y] using congrFun h 0
  stationary := by
    ext i <;> fin_cases i <;>
      norm_num [Params.field, Params.dy, Params.dz, one, oneEq, State.x, State.y, State.z]

/-- The one-city theorem applied to a concrete state away from equilibrium
(`x = y = 1/2`, `z = 0`): all hypotheses hold and `V' < 0`. -/
theorem one_Vdot_neg :
    Vdot one (oneCityWeights one oneEq) oneEq (fun _ => 1 / 2, fun _ => 0) < 0 := by
  refine oneCity_strictlyDecreasing one_valid oneEq_isEndemic _ ?_ ?_ ?_
  · constructor <;> intro i <;> norm_num [State.x, State.y, State.z]
  · intro i; norm_num [State.y]
  · intro h
    have := congrFun (congrArg Prod.snd h) 0
    norm_num [oneEq] at this

theorem two_valid : two.Valid where
  irreducible := isIrreducible_of_pos fun i j => by fin_cases i <;> fin_cases j <;> norm_num [two]
  γ_pos _ := one_pos
  δ_pos _ := one_pos

theorem twoEq_isEndemic : two.IsEndemic twoEq where
  admissible := by constructor <;> intro i <;> norm_num [twoEq, State.x, State.y, State.z]
  y_ne_zero h := by simpa [twoEq, State.y] using congrFun h 0
  stationary := by
    ext i <;> fin_cases i <;>
      norm_num [Params.field, Params.dy, Params.dz, two, twoEq, State.x, State.y, State.z,
        Fin.sum_univ_two]

/-- The hypotheses of the conjecture hold for a network of two cities. -/
theorem two_one_lt_R0 : 1 < two.R0 := by
  have hmem : (2 : ℂ) ∈
      spectrum ℂ ((Matrix.diagonal (fun i => (two.γ i)⁻¹) * two.W).map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_two]
    norm_num [two, Matrix.algebraMap_matrix_apply]
  have hle : ‖(2 : ℂ)‖ₑ ≤ two.R0 := by
    rw [Params.R0, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) (2 : ℂ) hmem
  refine lt_of_lt_of_le ?_ hle
  rw [← ofReal_norm]
  norm_num

end SIRS.Examples
