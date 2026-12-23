module

public import SIRS.VaccinatedNetwork.Dynamics

@[expose] public section

/-!
# Cities with two infectious stages and vaccination: the equilibrium with infection

At an equilibrium `y` is a multiple of `a`, and `x i = x₀ i - T i * a i` with a number `T i > x₀ i`. So
`a` is the infected fraction at an endemic equilibrium of the model of `SIRS/Model.lean` with the
infection rates `x₀ i * W i j` (`Params.reduced`), and conversely. Both models have the same `R0`.

* `Params.Valid.exists_isEndemic`: if `1 < R0`, there is an equilibrium with infection.
* `Params.Valid.x_lt_x₀`: there `x i < x₀ i`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*} {P : Params ι}

namespace Params

/-- `x₀ i - x i = drop i * a i` at an equilibrium. -/
noncomputable def drop (P : Params ι) (i : ι) : ℝ :=
  (P.δ i * (1 + P.α i / (P.γ i + P.μ i)) + (P.α i + P.κ i + P.μ i)) / (P.δ i + P.μ i + P.ν i)

/-- The model with one stage and without vaccination that has the same `R0` and the same `a`. -/
noncomputable def reduced (P : Params ι) : SIRS.Params ι :=
  ⟨Matrix.of fun i j => P.x₀ i * P.toParams.W i j, fun i => P.α i + P.κ i + P.μ i,
    fun i => (P.α i + P.κ i + P.μ i) / (P.drop i / P.x₀ i - 1)⟩

namespace Valid

variable (hP : P.Valid)

include hP

theorem x₀_pos (i : ι) : 0 < P.x₀ i :=
  div_pos (add_pos_of_pos_of_nonneg (hP.δ_pos i) (hP.μ_nonneg i))
    (by linarith [hP.δ_pos i, hP.μ_nonneg i, hP.ν_nonneg i])

theorem x₀_eq (i : ι) : (P.δ i + P.μ i + P.ν i) * P.x₀ i = P.δ i + P.μ i := by
  have : P.δ i + P.μ i + P.ν i ≠ 0 := by linarith [hP.δ_pos i, hP.μ_nonneg i, hP.ν_nonneg i]
  rw [Params.x₀]; field_simp

theorem quot_pos (i : ι) : 0 < P.α i / (P.γ i + P.μ i) := div_pos (hP.α_pos i) (hP.γμ_pos i)

theorem drop_gt (i : ι) : 0 < P.drop i / P.x₀ i - 1 := by
  have hA : 0 < P.δ i + P.μ i + P.ν i := by
    linarith [hP.δ_pos i, hP.μ_nonneg i, hP.ν_nonneg i]
  have hx := hP.x₀_pos i
  rw [sub_pos, one_lt_div hx, Params.drop, Params.x₀]
  refine div_lt_div_of_pos_right ?_ hA
  have := mul_pos (hP.δ_pos i) (hP.quot_pos i)
  linarith [hP.α_pos i, hP.κ_nonneg i]

theorem W_isIrreducible : P.toParams.W.IsIrreducible :=
  TwoStage.isIrreducible_of_pos hP.irreducible
    (fun i j => add_nonneg (hP.WA_nonneg i j) (mul_nonneg (hP.WI_nonneg i j) (hP.quot_pos j).le))
    fun i j h => by
      have h' : 0 < P.WA i j + P.WI i j := h
      change 0 < P.WA i j + P.WI i j * (P.α j / (P.γ j + P.μ j))
      have hq := hP.quot_pos j
      rcases (hP.WA_nonneg i j).eq_or_lt with h1 | h1
      · rw [← h1, zero_add]
        exact mul_pos (by linarith) hq
      · exact add_pos_of_pos_of_nonneg h1 (mul_nonneg (hP.WI_nonneg i j) hq.le)

theorem reduced_valid : P.reduced.Valid where
  irreducible := TwoStage.isIrreducible_of_pos hP.W_isIrreducible
    (fun i j => mul_nonneg (hP.x₀_pos i).le (hP.W_isIrreducible.nonneg i j))
    fun i _ h => mul_pos (hP.x₀_pos i) h
  γ_pos := hP.r_pos
  δ_pos i := div_pos (hP.r_pos i) (hP.drop_gt i)

variable [Fintype ι]

theorem R0_eq [DecidableEq ι] : P.R0 = P.reduced.R0 := by
  have h : P.nextGen = Matrix.of fun i j =>
      (Matrix.of fun i j => P.x₀ i * P.toParams.W i j) i j / (P.α j + P.κ j + P.μ j) := by
    ext i j
    have := (hP.r_pos j).ne'
    have := (hP.γμ_pos j).ne'
    simp only [Params.nextGen, TwoStage.Params.W, Matrix.of_apply]
    field_simp
  rw [Params.R0, h]
  exact spectralRadius_div_eq_R0 _ (fun i => (hP.r_pos i).ne') _

omit hP in
/-- The three equations of an equilibrium. -/
theorem field_eq_zero_iff {e : State ι} : P.field e = 0 ↔ ∀ i,
    e.x i * P.toParams.force e i = (P.α i + P.κ i + P.μ i) * e.a i ∧
    P.α i * e.a i = (P.γ i + P.μ i) * e.y i ∧
    P.κ i * e.a i + P.γ i * e.y i + P.ν i * e.x i = (P.δ i + P.μ i) * e.z i := by
  simp only [field, Prod.mk_eq_zero, funext_iff, TwoStage.Params.da, TwoStage.Params.dy, Params.dz,
    Pi.zero_apply, sub_eq_zero, ← forall_and]

/-- **If `1 < R0`, there is an equilibrium with infection.** -/
theorem exists_isEndemic [DecidableEq ι] (hR : 1 < P.R0) : ∃ e, P.IsEndemic e := by
  obtain ⟨d, hd⟩ := SIRS.exists_isEndemic hP.reduced_valid (hP.R0_eq ▸ hR)
  have ha := hd.admissible.y_nonneg
  have hdx : ∀ i, P.x₀ i * d.x i = P.x₀ i - P.drop i * d.y i := fun i => by
    have h1 : (P.α i + P.κ i + P.μ i) * d.y i
      - (P.α i + P.κ i + P.μ i) / (P.drop i / P.x₀ i - 1) * d.z i = 0 := hd.dz_eq_zero i
    have h2 := (hP.r_pos i).ne'
    have h3 := (hP.drop_gt i).ne'
    have h4 : (P.α i + P.κ i + P.μ i) * ((P.drop i / P.x₀ i - 1) * d.y i - d.z i) = 0 := by
      field_simp at h1 ⊢
      linear_combination h1
    have h5 := (mul_eq_zero.1 h4).resolve_left h2
    have h6 : d.x i = 1 - d.y i - d.z i := rfl
    have h7 : P.x₀ i * (P.drop i / P.x₀ i) = P.drop i := by
      have := (hP.x₀_pos i).ne'; field_simp
    rw [h6]
    linear_combination P.x₀ i * h5 - d.y i * h7
  -- the equilibrium
  let x : ι → ℝ := fun i => P.x₀ i * d.x i
  let y : ι → ℝ := fun i => P.α i / (P.γ i + P.μ i) * d.y i
  let z : ι → ℝ := fun i => (P.κ i * d.y i + P.γ i * y i + P.ν i * x i) / (P.δ i + P.μ i)
  let e : State ι := (d.y, y, z)
  have hδμ : ∀ i, 0 < P.δ i + P.μ i := fun i =>
    add_pos_of_pos_of_nonneg (hP.δ_pos i) (hP.μ_nonneg i)
  have hx0 : ∀ i, 0 ≤ x i := fun i => mul_nonneg (hP.x₀_pos i).le (hd.admissible.x_nonneg i)
  have hy0 : ∀ i, 0 ≤ y i := fun i => mul_nonneg (hP.quot_pos i).le (ha i)
  have hyi : ∀ i, (P.γ i + P.μ i) * y i = P.α i * d.y i := fun i => by
    have := (hP.γμ_pos i).ne'
    simp only [y]; field_simp
  have hzi : ∀ i, (P.δ i + P.μ i) * z i = P.κ i * d.y i + P.γ i * y i + P.ν i * x i := fun i => by
    have := (hδμ i).ne'
    simp only [z]; field_simp
  have hx : ∀ i, e.x i = x i := fun i => by
    have h1 := hdx i
    have h2 : (P.δ i + P.μ i + P.ν i) * P.drop i * d.y i
        = P.δ i * (d.y i + y i) + (P.α i + P.κ i + P.μ i) * d.y i := by
      have : (P.δ i + P.μ i + P.ν i) ≠ 0 := by
        linarith [hδμ i, hP.ν_nonneg i]
      rw [Params.drop]
      simp only [y]
      field_simp
    have h3 := hP.x₀_eq i
    refine mul_left_cancel₀ (hδμ i).ne' ?_
    change (P.δ i + P.μ i) * (1 - d.y i - y i - z i) = (P.δ i + P.μ i) * x i
    have h4 : x i = P.x₀ i - P.drop i * d.y i := h1
    linear_combination -hzi i + (P.δ i + P.μ i + P.ν i) * -h4 - h3 + h2 - hyi i
  refine ⟨e, fun i => ⟨(hx i).symm ▸ hx0 i, ha i, hy0 i, ?_⟩, ?_,
    field_eq_zero_iff.2 fun i => ⟨?_, (hyi i).symm, ?_⟩⟩
  · exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (hP.κ_nonneg i) (ha i))
      (mul_nonneg (hP.γ_nonneg i) (hy0 i))) (mul_nonneg (hP.ν_nonneg i) (hx0 i))) (hδμ i).le
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hd.y_ne_zero
    exact ⟨i, Or.inl hi⟩
  · rw [TwoStage.Params.force_eq (s := e) fun i => rfl, hx i]
    have h1 : d.x i * ∑ j, P.x₀ i * P.toParams.W i j * d.y j
        - (P.α i + P.κ i + P.μ i) * d.y i = 0 := hd.dy_eq_zero i
    have h2 : ∑ j, P.x₀ i * P.toParams.W i j * d.y j = P.x₀ i * ∑ j, P.toParams.W i j * d.y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [h2] at h1
    change P.x₀ i * d.x i * ∑ j, P.toParams.W i j * d.y j = (P.α i + P.κ i + P.μ i) * d.y i
    linear_combination h1
  · rw [hx i]
    exact (hzi i).symm

/-- All fractions of an equilibrium with infection are positive, except possibly `z`. -/
theorem endemic_mem_domain {e : State ι} (he : P.IsEndemic e) : e ∈ P.domain :=
  hP.domain_of_infected (solves_const he.2.2) he.1 he.2.1 one_pos

omit hP in
/-- The balance of the susceptible people at an equilibrium. -/
theorem balance {e : State ι} (hF : P.field e = 0) (i : ι) :
    P.δ i + P.μ i - (P.δ i + P.μ i + P.ν i) * e.x i
      = P.δ i * (e.a i + e.y i) + (P.α i + P.κ i + P.μ i) * e.a i := by
  obtain ⟨h1, h2, h3⟩ := field_eq_zero_iff.1 hF i
  have h4 := e.sum_eq_one i
  linear_combination -h2 - h3 - (P.δ i + P.μ i) * h4

theorem x_lt_x₀ {e : State ι} (he : P.IsEndemic e) (i : ι) : e.x i < P.x₀ i := by
  obtain ⟨-, a0, y0, -⟩ := hP.endemic_mem_domain he i
  have h1 := balance he.2.2 i
  have h2 := hP.x₀_eq i
  have h3 := mul_pos (hP.δ_pos i) (add_pos a0 y0)
  have h4 := mul_pos (hP.r_pos i) a0
  have h5 : 0 < (P.δ i + P.μ i + P.ν i) * (P.x₀ i - e.x i) := by linarith
  exact sub_pos.1 (pos_of_mul_pos_right h5 (hP.A_pos i).le)

end Valid

end Params

end SIRS.VaccinatedNetwork
