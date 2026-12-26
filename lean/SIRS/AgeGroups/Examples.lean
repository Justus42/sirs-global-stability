module

public import SIRS.AgeGroups.Unique

@[expose] public section

/-!
# The two examples satisfy the assumptions, and four groups have three equilibria

`fourGroups_theorem` is part (b). Everything here is a calculation with fractions, except that `A` has a
positive eigenvalue: for this, `det (t - A)` has different signs at two numbers `t > 0`.
-/

open Set

namespace SIRS.AgeGroups

/-- If `det (t - A)` changes its sign between two positive numbers, then `A` has a positive eigenvalue. -/
theorem exists_eigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : (a • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det * (b • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det ≤ 0) :
    ∃ z ∈ spectrum ℂ (A.map Complex.ofReal), 0 < z.re := by
  have hc : Continuous fun t : ℝ => (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det :=
    Continuous.matrix_det (by fun_prop)
  obtain ⟨t, ht, h1⟩ : ∃ t ∈ Icc a b, (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det = 0 := by
    rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' hab hc.continuousOn ⟨h2, h1⟩
    · exact intermediate_value_Icc hab hc.continuousOn ⟨h1, h2⟩
  refine ⟨t, ?_, by simpa using ha.trans_le ht.1⟩
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have h2 : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t - A.map Complex.ofReal
      = Complex.ofRealHom.mapMatrix (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  rw [h2, ← RingHom.map_det, h1, map_zero]

theorem matrixA_apply {n : ℕ} (P : Params n) (S : Fin n → ℝ) (i j : Fin n) :
    P.matrixA S i j = P.lam i j * (P.N j / P.N i) * S i - (if i = j then P.ρ i + P.μ i + P.γ i else 0)
      + if j.val + 1 = i.val then P.ρ j * (P.N j / P.N i) else 0 := rfl

theorem fourGroups_valid : fourGroups.Valid := by
  constructor
  all_goals first
    | (intro i j; fin_cases i <;> fin_cases j <;> norm_num [fourGroups])
    | (intro i; fin_cases i <;> norm_num [fourGroups, before, Params.births, Fin.sum_univ_succ])
    | norm_num [fourGroups, before, Params.births, Fin.sum_univ_succ]

theorem fourGroups_positive : fourGroups.Positive := by
  constructor
  all_goals first
    | (intro i j; fin_cases i <;> fin_cases j <;> norm_num [fourGroups])
    | (intro i; fin_cases i <;> norm_num [fourGroups])
    | norm_num [fourGroups]

theorem threeGroups_valid : threeGroups.Valid := by
  constructor
  all_goals first
    | (intro i j; fin_cases i <;> fin_cases j <;> norm_num [threeGroups])
    | (intro i; fin_cases i <;> norm_num [threeGroups, before, Params.births, Fin.sum_univ_succ])
    | norm_num [threeGroups, before, Params.births, Fin.sum_univ_succ]

theorem threeGroups_positive : threeGroups.Positive := by
  constructor
  all_goals first
    | (intro i j; fin_cases i <;> fin_cases j <;> norm_num [threeGroups])
    | (intro i; fin_cases i <;> norm_num [threeGroups])
    | norm_num [threeGroups]

theorem threeGroups_spreads : threeGroups.SAPositive := by
  refine ⟨![361 / 400, 6859 / 8000, 130321 / 160000], ?_, ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
      norm_num [Params.field, Params.force, threeGroups, before, Params.births, Fin.sum_univ_succ]
  · refine exists_eigenvalue _ (a := 100) (b := 1000) (by norm_num) (by norm_num) ?_
    simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, matrixA_apply]
    norm_num [threeGroups]

theorem fourGroups_spreads : fourGroups.SAPositive := by
  refine ⟨![361 / 400, 6859 / 8000, 130321 / 160000, 2476099 / 3200000], ?_, ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
      norm_num [Params.field, Params.force, fourGroups, before, Params.births, Fin.sum_univ_succ]
  · refine exists_eigenvalue _ (a := 1000) (b := 10000) (by norm_num) (by norm_num) ?_
    simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three,
      Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, matrixA_apply]
    norm_num [fourGroups, Fin.succAbove, Fin.lt_def, Fin.ext_iff]

theorem fourGroups_assumptions : fourGroups.Assumptions :=
  ⟨fourGroups_valid, fun _ => rfl, fun _ => by norm_num [fourGroups], fourGroups_spreads⟩

theorem threeGroups_assumptions : threeGroups.Assumptions :=
  ⟨threeGroups_valid, fun _ => rfl, fun _ => by norm_num [threeGroups], threeGroups_spreads⟩

/-- The interior equilibrium with three groups. -/
noncomputable def middle : State 3 :=
  (![19 / 25, 38 / 75, 152 / 375], ![3 / 10000, 6809 / 15000000, 1206809 / 7500000000])

theorem middle_mem : middle ∈ threeGroups.interiorEquilibria := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [middle]
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
      norm_num [Params.field, Params.force, middle, threeGroups, before, Params.births, Fin.sum_univ_succ]

/-- With three groups there is no other interior equilibrium, by part (a). -/
theorem interiorEquilibria_eq : threeGroups.interiorEquilibria = {middle} := by
  refine eq_singleton_iff_unique_mem.2 ⟨middle_mem, fun s hs => ?_⟩
  exact at_most_three 3 le_rfl threeGroups threeGroups_valid (fun _ => rfl) s middle hs.2 middle_mem.2
    (fun i => (hs.1 i).2.1) fun i => (middle_mem.1 i).2.1

/-- **(b) Four groups: three equilibria.** -/
theorem fourGroups_theorem : FourGroupsTheorem := by
  refine ⟨fourGroups_assumptions, fourGroups_positive,
    (![24187 / 30000, 130321 / 300000, 130321 / 1200000, 7428297 / 80000000],
      ![19 / 93750, 261877 / 375000000, 120294377 / 187500000000, 359426667 / 15625000000000]), ⟨?_, ?_⟩,
    (![361 / 625, 253783 / 600000, 912247 / 4800000, 27237089 / 240000000],
      ![171 / 250000, 24947 / 93750000, 167387701 / 375000000000, 13319420413 / 93750000000000]), ⟨?_, ?_⟩,
    (![361 / 800, 116603 / 300000, 130321 / 500000, 56950277 / 480000000],
      ![19 / 20000, 323 / 3750000, 286007 / 1250000000, 2039697709 / 7500000000000]), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | (intro h
       have h1 := congrFun (congrArg Prod.fst h) 0
       norm_num at h1)
    | (intro i
       fin_cases i <;> norm_num)
    | (refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
         norm_num [Params.field, Params.force, fourGroups, before, Params.births, Fin.sum_univ_succ])

end SIRS.AgeGroups
