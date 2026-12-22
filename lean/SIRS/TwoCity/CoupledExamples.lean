module

public import SIRS.Examples
public import SIRS.TwoCity.CoupledTheorem

@[expose] public section

/-!
# Two cities, coupled function: the hypotheses can be satisfied

* `ex1`: far from rank one, `γ` differs, no city is endemic on its own.
* `ex2`: slow loss of immunity. According to an exact computation outside of this file
  (`stufe1/gekoppelt/compare_classical.py`) no classical weights work for these rates.
* `ex3`: condition B0 holds although `W` is not of rank one and `γ` differs.
-/

namespace SIRS.TwoCity

/-- A sum of four squares in triangular form is positive. -/
theorem ldl_pos {d₁ d₂ d₃ d₄ x₁ x₂ x₃ x₄ : ℝ} (l₁₂ l₁₃ l₁₄ l₂₃ l₂₄ l₃₄ : ℝ) (h₁ : 0 < d₁)
    (h₂ : 0 < d₂) (h₃ : 0 < d₃) (h₄ : 0 < d₄) (hne : ¬(x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0)) :
    0 < d₁ * (x₁ + l₁₂ * x₂ + l₁₃ * x₃ + l₁₄ * x₄) ^ 2 + d₂ * (x₂ + l₂₃ * x₃ + l₂₄ * x₄) ^ 2
      + d₃ * (x₃ + l₃₄ * x₄) ^ 2 + d₄ * x₄ ^ 2 := by
  by_cases e4 : x₄ = 0
  · subst e4
    by_cases e3 : x₃ = 0
    · subst e3
      by_cases e2 : x₂ = 0
      · subst e2
        have : x₁ ≠ 0 := fun h => hne ⟨h, rfl, rfl, rfl⟩
        have : 0 < d₁ * x₁ ^ 2 := by positivity
        simpa using this
      · have : 0 < d₂ * (x₂ + l₂₃ * 0 + l₂₄ * 0) ^ 2 := by
          simp only [mul_zero, add_zero]; positivity
        positivity
    · have : 0 < d₃ * (x₃ + l₃₄ * 0) ^ 2 := by simp only [mul_zero, add_zero]; positivity
      positivity
  · positivity

/-- A real eigenvalue `r > 1` of `diag(γ)⁻¹ W` shows `R0 > 1`. -/
theorem one_lt_R0_of_det {P : Params (Fin 2)} {r : ℝ} (hr : 1 < r)
    (h : (r - (P.γ 0)⁻¹ * P.W 0 0) * (r - (P.γ 1)⁻¹ * P.W 1 1)
      - (P.γ 0)⁻¹ * P.W 0 1 * ((P.γ 1)⁻¹ * P.W 1 0) = 0) : 1 < P.R0 := by
  have hmem : (r : ℂ) ∈
      spectrum ℂ ((Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_two]
    have h' := congrArg (algebraMap ℝ ℂ) h
    simp only [map_sub, map_mul, map_zero] at h'
    simpa [Matrix.algebraMap_matrix_apply] using h'
  have hle : ‖(r : ℂ)‖ₑ ≤ P.R0 := by
    rw [Params.R0, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) (r : ℂ) hmem
  refine lt_of_lt_of_le ?_ hle
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact ENNReal.one_lt_ofReal.2 hr

/-! ### Example E1 -/

/-- `W = [[1, 2], [3, 1]]`, `γ = δ = (3/2, 2)`. -/
noncomputable def ex1 : Params (Fin 2) :=
  ⟨!![1, 2; 3, 1], ![3 / 2, 2], ![3 / 2, 2]⟩

/-- Its endemic equilibrium: `x* = 1 / 2`, `y* = 1 / 4`, `z* = 1 / 4` in both cities. -/
noncomputable def ex1Eq : State (Fin 2) := (fun _ => 1 / 4, fun _ => 1 / 4)

theorem ex1_valid : ex1.Valid where
  irreducible := Examples.isIrreducible_of_pos fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [ex1]
  γ_pos i := by fin_cases i <;> norm_num [ex1]
  δ_pos i := by fin_cases i <;> norm_num [ex1]

theorem ex1Eq_isEndemic : ex1.IsEndemic ex1Eq where
  admissible := by constructor <;> intro i <;> norm_num [ex1Eq, State.x, State.y, State.z]
  y_ne_zero h := by have := congrFun h 0; norm_num [ex1Eq, State.y] at this
  stationary := by
    ext i <;> fin_cases i <;>
      norm_num [Params.field, Params.dy, Params.dz, ex1, ex1Eq, State.x, State.y, State.z,
        Fin.sum_univ_two]

/-- `W` is not of rank one, and the recovery rates differ. -/
theorem ex1_not_known : ex1.W.det ≠ 0 ∧ ex1.γ 0 ≠ ex1.γ 1 := by
  constructor <;> norm_num [ex1, Matrix.det_fin_two]

theorem ex1_one_lt_R0 : 1 < ex1.R0 :=
  one_lt_R0_of_det (r := 2) (by norm_num) (by norm_num [ex1])

private theorem ex1_N : N ex1 ex1Eq = 5 / 32 := by
  norm_num [N, ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_p0 : p ex1 ex1Eq 0 = 12 / 5 := by
  simp only [p, ex1_N]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_p1 : p ex1 ex1Eq 1 = 8 / 5 := by
  simp only [p, ex1_N]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_θ : θ ex1 ex1Eq = 3 / 5 := by
  simp only [θ, ex1_p0]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_I0 : I ex1 ex1Eq 0 = 3 / 4 := by
  simp only [I]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_I1 : I ex1 ex1Eq 1 = 1 := by
  simp only [I]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_b00 : b ex1 ex1Eq 0 0 = 5 / 12 := by
  simp only [b, ex1_p0]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_b01 : b ex1 ex1Eq 0 1 = 5 / 4 := by
  simp only [b, ex1_p1]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_b10 : b ex1 ex1Eq 1 0 = 5 / 4 := by
  simp only [b, ex1_p0]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_b11 : b ex1 ex1Eq 1 1 = 5 / 8 := by
  simp only [b, ex1_p1]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_m0 : m ex1 ex1Eq 0 = (-5 / 6) := by
  simp only [m, ex1_b00, ex1_b01]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_m1 : m ex1 ex1Eq 1 = 5 / 8 := by
  simp only [m, ex1_b10, ex1_b11]
  norm_num [ex1, ex1Eq, State.x, State.y, State.z]

private theorem ex1_A0 : A ex1 ex1Eq (fun _ => 1 / 4) 0 = 5 / 8 := by
  simp only [A, Px, ex1_p0]
  norm_num [ex1Eq, State.x, State.y, State.z]

private theorem ex1_K0 : K ex1 ex1Eq (fun _ => 1 / 4) 0 = 15 / 8 := by
  simp only [K, ex1_A0, k]
  norm_num [ex1]

private theorem ex1_A1 : A ex1 ex1Eq (fun _ => 1 / 4) 1 = 15 / 16 := by
  simp only [A, Px, ex1_p1]
  norm_num [ex1Eq, State.x, State.y, State.z]

private theorem ex1_K1 : K ex1 ex1Eq (fun _ => 1 / 4) 1 = 15 / 4 := by
  simp only [K, ex1_A1, k]
  norm_num [ex1]

/-- Condition B holds with `μ = 1 / 4` and `η = 1 / 4`. -/
theorem ex1_condB : CondB ex1 ex1Eq (fun _ => 1 / 4) (1 / 4) where
  μ_lt _ := by norm_num
  η_pos := by norm_num
  η_lt := by norm_num
  form_pos j a c h := by
    have hne : ¬(a 0 = 0 ∧ a 1 = 0 ∧ c 0 = 0 ∧ c 1 = 0) := fun ⟨h1, h2, h3, h4⟩ =>
      h ⟨funext fun i => by fin_cases i <;> assumption, funext fun i => by fin_cases i <;> assumption⟩
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · refine (ldl_pos (d₁ := 65 / 384) (d₂ := 10085 / 9984) (d₃ := 14715 / 8068)
        (d₄ := 17245 / 5232) (-8 / 13) (4 / 13) (-20 / 13) (376 / 2017) (460 / 2017) (20 / 981) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hne).trans_eq ?_
      norm_num [F, Fin.sum_univ_two, ex1_p0, ex1_p1, ex1_θ, ex1_I0, ex1_I1, ex1_b00, ex1_b01, ex1_b10, ex1_b11, ex1_m0, ex1_m1, ex1_A0, ex1_K0, ex1_A1, ex1_K1]
      ring
    · refine (ldl_pos (d₁ := 145 / 128) (d₂ := 155 / 512) (d₃ := 5755 / 3596)
        (d₄ := 68285 / 18416) 0 (12 / 29) (4 / 29) (-16 / 31) (8 / 31) (-35 / 2302) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hne).trans_eq ?_
      norm_num [F, Fin.sum_univ_two, ex1_p0, ex1_p1, ex1_θ, ex1_I0, ex1_I1, ex1_b00, ex1_b01, ex1_b10, ex1_b11, ex1_m0, ex1_m1, ex1_A0, ex1_K0, ex1_A1, ex1_K1]
      ring
  corner j l := by
    fin_cases j <;> fin_cases l <;>
      norm_num [L, r, w, Fin.sum_univ_two, ex1_p0, ex1_p1, ex1_θ, ex1_I0, ex1_I1, ex1_b00, ex1_b01, ex1_b10, ex1_b11, ex1_m0, ex1_m1, ex1_A0, ex1_K0, ex1_A1, ex1_K1]

/-- Satz 2 applies: `V' < 0` at every state with `y ≥ 0`, `y ≠ 0` except the equilibrium. -/
theorem ex1_strictlyDecreasing :
    CoupledStrictlyDecreasing ex1 (weights ex1 ex1Eq fun _ => 1 / 4) ex1Eq :=
  strictlyDecreasing_of_condB ex1_valid ex1Eq_isEndemic ex1_condB

/-- No city is endemic on its own, so Theorem 4.1 of Lin and So (1993) does not apply either. -/
theorem ex1_not_endemic_alone (i : Fin 2) : ex1.W i i < ex1.γ i := by
  fin_cases i <;> norm_num [ex1]

/-! ### Example E2 -/

/-- `W = [[5, 5], [5, 24/5]]`, `γ = (1, 49/50)`, `δ = (1/89, 49/4450)`. -/
noncomputable def ex2 : Params (Fin 2) :=
  ⟨!![5, 5; 5, 24 / 5], ![1, 49 / 50], ![1 / 89, 49 / 4450]⟩

/-- Its endemic equilibrium: `x* = 1 / 10`, `y* = 1 / 100`, `z* = 89 / 100` in both cities. -/
noncomputable def ex2Eq : State (Fin 2) := (fun _ => 1 / 100, fun _ => 89 / 100)

theorem ex2_valid : ex2.Valid where
  irreducible := Examples.isIrreducible_of_pos fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [ex2]
  γ_pos i := by fin_cases i <;> norm_num [ex2]
  δ_pos i := by fin_cases i <;> norm_num [ex2]

theorem ex2Eq_isEndemic : ex2.IsEndemic ex2Eq where
  admissible := by constructor <;> intro i <;> norm_num [ex2Eq, State.x, State.y, State.z]
  y_ne_zero h := by have := congrFun h 0; norm_num [ex2Eq, State.y] at this
  stationary := by
    ext i <;> fin_cases i <;>
      norm_num [Params.field, Params.dy, Params.dz, ex2, ex2Eq, State.x, State.y, State.z,
        Fin.sum_univ_two]

/-- `W` is not of rank one, and the recovery rates differ. -/
theorem ex2_not_known : ex2.W.det ≠ 0 ∧ ex2.γ 0 ≠ ex2.γ 1 := by
  constructor <;> norm_num [ex2, Matrix.det_fin_two]

theorem ex2_one_lt_R0 : 1 < ex2.R0 :=
  one_lt_R0_of_det (r := 10) (by norm_num) (by norm_num [ex2])

private theorem ex2_N : N ex2 ex2Eq = 1 / 10000 := by
  norm_num [N, ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_p0 : p ex2 ex2Eq 0 = 50 := by
  simp only [p, ex2_N]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_p1 : p ex2 ex2Eq 1 = 50 := by
  simp only [p, ex2_N]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_θ : θ ex2 ex2Eq = 1 / 2 := by
  simp only [θ, ex2_p0]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_I0 : I ex2 ex2Eq 0 = 1 / 10 := by
  simp only [I]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_I1 : I ex2 ex2Eq 1 = 49 / 500 := by
  simp only [I]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_b00 : b ex2 ex2Eq 0 0 = 1 / 10 := by
  simp only [b, ex2_p0]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_b01 : b ex2 ex2Eq 0 1 = 1 / 10 := by
  simp only [b, ex2_p1]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_b10 : b ex2 ex2Eq 1 0 = 1 / 10 := by
  simp only [b, ex2_p0]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_b11 : b ex2 ex2Eq 1 1 = 12 / 125 := by
  simp only [b, ex2_p1]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_m0 : m ex2 ex2Eq 0 = 0 := by
  simp only [m, ex2_b00, ex2_b01]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_m1 : m ex2 ex2Eq 1 = 1 / 250 := by
  simp only [m, ex2_b10, ex2_b11]
  norm_num [ex2, ex2Eq, State.x, State.y, State.z]

private theorem ex2_A0 : A ex2 ex2Eq (fun _ => 1 / 50) 0 = 49 / 250 := by
  simp only [A, Px, ex2_p0]
  norm_num [ex2Eq, State.x, State.y, State.z]

private theorem ex2_K0 : K ex2 ex2Eq (fun _ => 1 / 50) 0 = 441 / 198025 := by
  simp only [K, ex2_A0, k]
  norm_num [ex2]

private theorem ex2_A1 : A ex2 ex2Eq (fun _ => 1 / 50) 1 = 49 / 250 := by
  simp only [A, Px, ex2_p1]
  norm_num [ex2Eq, State.x, State.y, State.z]

private theorem ex2_K1 : K ex2 ex2Eq (fun _ => 1 / 50) 1 = 21609 / 9901250 := by
  simp only [K, ex2_A1, k]
  norm_num [ex2]

/-- Condition B holds with `μ = 1 / 50` and `η = 1 / 20`. -/
theorem ex2_condB : CondB ex2 ex2Eq (fun _ => 1 / 50) (1 / 20) where
  μ_lt _ := by norm_num
  η_pos := by norm_num
  η_lt := by norm_num
  form_pos j a c h := by
    have hne : ¬(a 0 = 0 ∧ a 1 = 0 ∧ c 0 = 0 ∧ c 1 = 0) := fun ⟨h1, h2, h3, h4⟩ =>
      h ⟨funext fun i => by fin_cases i <;> assumption, funext fun i => by fin_cases i <;> assumption⟩
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · refine (ldl_pos (d₁ := 149 / 50000) (d₂ := 8281 / 1490000) (d₃ := 25059 / 13386490)
        (d₄ := 97477147901 / 124057711875000) (100 / 149) (50 / 149) (50 / 149) (10 / 169) (348 / 845) (-1576279 / 6264750) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hne).trans_eq ?_
      norm_num [F, Fin.sum_univ_two, ex2_p0, ex2_p1, ex2_θ, ex2_I0, ex2_I1, ex2_b00, ex2_b01, ex2_b10, ex2_b11, ex2_m0, ex2_m1, ex2_A0, ex2_K0, ex2_A1, ex2_K1]
      ring
    · refine (ldl_pos (d₁ := 149 / 50000) (d₂ := 447 / 156250) (d₃ := 4367419 / 2832549600)
        (d₄ := 4498837 / 2950572500) 0 (50 / 149) (50 / 149) (-625 / 1788) (50 / 149) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hne).trans_eq ?_
      norm_num [F, Fin.sum_univ_two, ex2_p0, ex2_p1, ex2_θ, ex2_I0, ex2_I1, ex2_b00, ex2_b01, ex2_b10, ex2_b11, ex2_m0, ex2_m1, ex2_A0, ex2_K0, ex2_A1, ex2_K1]
      ring
  corner j l := by
    fin_cases j <;> fin_cases l <;>
      norm_num [L, r, w, Fin.sum_univ_two, ex2_p0, ex2_p1, ex2_θ, ex2_I0, ex2_I1, ex2_b00, ex2_b01, ex2_b10, ex2_b11, ex2_m0, ex2_m1, ex2_A0, ex2_K0, ex2_A1, ex2_K1]

/-- Satz 2 applies: `V' < 0` at every state with `y ≥ 0`, `y ≠ 0` except the equilibrium. -/
theorem ex2_strictlyDecreasing :
    CoupledStrictlyDecreasing ex2 (weights ex2 ex2Eq fun _ => 1 / 50) ex2Eq :=
  strictlyDecreasing_of_condB ex2_valid ex2Eq_isEndemic ex2_condB

/-! ### Example E3, condition B0 -/

/-- `W = [[1, 101/100], [51/50, 1]]`, `γ = δ = (201/200, 101/100)`. -/
noncomputable def ex3 : Params (Fin 2) :=
  ⟨!![1, 101 / 100; 51 / 50, 1], ![201 / 200, 101 / 100], ![201 / 200, 101 / 100]⟩

/-- Its endemic equilibrium: `x* = 1 / 2`, `y* = 1 / 4`, `z* = 1 / 4` in both cities. -/
noncomputable def ex3Eq : State (Fin 2) := (fun _ => 1 / 4, fun _ => 1 / 4)

theorem ex3_valid : ex3.Valid where
  irreducible := Examples.isIrreducible_of_pos fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [ex3]
  γ_pos i := by fin_cases i <;> norm_num [ex3]
  δ_pos i := by fin_cases i <;> norm_num [ex3]

theorem ex3Eq_isEndemic : ex3.IsEndemic ex3Eq where
  admissible := by constructor <;> intro i <;> norm_num [ex3Eq, State.x, State.y, State.z]
  y_ne_zero h := by have := congrFun h 0; norm_num [ex3Eq, State.y] at this
  stationary := by
    ext i <;> fin_cases i <;>
      norm_num [Params.field, Params.dy, Params.dz, ex3, ex3Eq, State.x, State.y, State.z,
        Fin.sum_univ_two]

/-- `W` is not of rank one, and the recovery rates differ. -/
theorem ex3_not_known : ex3.W.det ≠ 0 ∧ ex3.γ 0 ≠ ex3.γ 1 := by
  constructor <;> norm_num [ex3, Matrix.det_fin_two]

theorem ex3_one_lt_R0 : 1 < ex3.R0 :=
  one_lt_R0_of_det (r := 2) (by norm_num) (by norm_num [ex3])

private theorem ex3_N : N ex3 ex3Eq = 203 / 3200 := by
  norm_num [N, ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_p0 : p ex3 ex3Eq 0 = 408 / 203 := by
  simp only [p, ex3_N]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_p1 : p ex3 ex3Eq 1 = 404 / 203 := by
  simp only [p, ex3_N]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_θ : θ ex3 ex3Eq = 102 / 203 := by
  simp only [θ, ex3_p0]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_I0 : I ex3 ex3Eq 0 = 201 / 400 := by
  simp only [I]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_I1 : I ex3 ex3Eq 1 = 101 / 200 := by
  simp only [I]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_b00 : b ex3 ex3Eq 0 0 = 203 / 408 := by
  simp only [b, ex3_p0]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_b01 : b ex3 ex3Eq 0 1 = 203 / 400 := by
  simp only [b, ex3_p1]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_b10 : b ex3 ex3Eq 1 0 = 203 / 400 := by
  simp only [b, ex3_p0]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_b11 : b ex3 ex3Eq 1 1 = 203 / 404 := by
  simp only [b, ex3_p1]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_m0 : m ex3 ex3Eq 0 = (-203 / 20400) := by
  simp only [m, ex3_b00, ex3_b01]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_m1 : m ex3 ex3Eq 1 = 203 / 40400 := by
  simp only [m, ex3_b10, ex3_b11]
  norm_num [ex3, ex3Eq, State.x, State.y, State.z]

private theorem ex3_Px0 : Px ex3 ex3Eq 0 = 204 / 203 := by
  simp only [Px, ex3_p0]
  norm_num [ex3Eq, State.x, State.y, State.z]

private theorem ex3_k0 : k ex3 0 = 201 / 100 := by
  norm_num [k, ex3]

private theorem ex3_Px1 : Px ex3 ex3Eq 1 = 202 / 203 := by
  simp only [Px, ex3_p1]
  norm_num [ex3Eq, State.x, State.y, State.z]

private theorem ex3_k1 : k ex3 1 = 101 / 50 := by
  norm_num [k, ex3]

/-- Condition B0 holds. -/
theorem ex3_condB0 : CondB0 ex3 ex3Eq where
  small l := by
    simp only [κ, lt_min_iff]
    fin_cases l <;> norm_num [ex3_p0, ex3_p1, ex3_θ, ex3_I0, ex3_I1, ex3_b00, ex3_b01, ex3_b10, ex3_b11, ex3_m0, ex3_m1, ex3_Px0, ex3_k0, ex3_Px1, ex3_k1]
  small' i j l := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [ex3_p0, ex3_p1, ex3_θ, ex3_I0, ex3_I1, ex3_b00, ex3_b01, ex3_b10, ex3_b11, ex3_m0, ex3_m1, ex3_Px0, ex3_k0, ex3_Px1, ex3_k1]

/-- Satz 1 applies: `V' < 0` at every state with `y ≥ 0`, `y ≠ 0` except the equilibrium. -/
theorem ex3_strictlyDecreasing :
    CoupledStrictlyDecreasing ex3 (weights ex3 ex3Eq fun i => κ ex3 ex3Eq / I ex3 ex3Eq i)
      ex3Eq :=
  strictlyDecreasing_of_condB0 ex3_valid ex3Eq_isEndemic ex3_condB0

end SIRS.TwoCity
