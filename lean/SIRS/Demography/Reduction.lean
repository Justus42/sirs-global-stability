module

public import SIRS.Demography.Statement
public import SIRS.Threshold.Statement
public import SIRS.Threshold.Subinvariant
public import SIRS.Threshold.Extinction
public import SIRS.Dynamics.Equilibrium

@[expose] public section

/-!
# Equilibria and `R0`: reduction to the model without births and deaths

The model with rates `γ, δ, μ` has the same equilibria and the same `R0` as the model without births
and deaths with recovery rate `γ + μ` and rate of loss of immunity `(γ + μ) * (δ + μ) / γ`
(`Params.reduced`). The solutions of the two models differ. So everything about equilibria follows
from the theorems in `SIRS/Dynamics/Equilibrium.lean` and `SIRS/Threshold/`.

Two checks of the definitions are at the end: for `μ = 0` the model is the one of `SIRS/Model.lean`,
and `ThresholdLaw` for that model is `ThresholdBehaviour` of `SIRS/Threshold/Statement.lean`.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι]

/-- The spectral radius of `W i j / g j` is the `R0` of the model with recovery rates `g`, which is
defined with `W i j / g i`: the two matrices are similar. -/
theorem spectralRadius_div_eq_R0 [DecidableEq ι] (W : Matrix ι ι ℝ) {g : ι → ℝ} (hg : ∀ i, g i ≠ 0)
    (δ : ι → ℝ) :
    spectralRadius ℂ ((Matrix.of fun i j => W i j / g j).map (algebraMap ℝ ℂ))
      = (SIRS.Params.mk W g δ).R0 := by
  have hg' : ∀ i, (g i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hg i)
  let D : (Matrix ι ι ℂ)ˣ :=
    { val := Matrix.diagonal fun i => (g i : ℂ)
      inv := Matrix.diagonal fun i => (g i : ℂ)⁻¹
      val_inv := by simp [Matrix.diagonal_mul_diagonal, hg']
      inv_val := by simp [Matrix.diagonal_mul_diagonal, hg'] }
  have h : (Matrix.of fun i j => W i j / g j).map (algebraMap ℝ ℂ)
      = D * ((Matrix.diagonal (fun i => (g i)⁻¹) * W).map (algebraMap ℝ ℂ))
        * (D⁻¹ : (Matrix ι ι ℂ)ˣ) := by
    ext i j
    change _ = (Matrix.diagonal (fun i => (g i : ℂ))
      * ((Matrix.diagonal (fun i => (g i)⁻¹) * W).map (algebraMap ℝ ℂ))
      * Matrix.diagonal fun i => (g i : ℂ)⁻¹) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.diagonal_mul]
    have := hg' i
    simp only [Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp
  rw [SIRS.Params.R0, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, h,
    spectrum.units_conjugate]

namespace Demography.Params

variable {P : Params ι}

/-- The model without births and deaths that has the same equilibria and the same `R0`. -/
noncomputable def reduced (P : Params ι) : SIRS.Params ι :=
  ⟨P.W, fun i => P.γ i + P.μ i, fun i => (P.γ i + P.μ i) * (P.δ i + P.μ i) / P.γ i⟩

omit [Fintype ι] in
theorem Valid.γμ_pos (hP : P.Valid) (i : ι) : 0 < P.γ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.rates.γ_pos i) (hP.μ_nonneg i)

omit [Fintype ι] in
theorem Valid.δμ_pos (hP : P.Valid) (i : ι) : 0 < P.δ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.rates.δ_pos i) (hP.μ_nonneg i)

omit [Fintype ι] in
theorem Valid.reduced (hP : P.Valid) : P.reduced.Valid where
  irreducible := hP.rates.irreducible
  γ_pos := hP.γμ_pos
  δ_pos i := div_pos (mul_pos (hP.γμ_pos i) (hP.δμ_pos i)) (hP.rates.γ_pos i)

theorem Valid.R0_eq [DecidableEq ι] (hP : P.Valid) : P.R0 = P.reduced.R0 :=
  spectralRadius_div_eq_R0 P.W (fun i => (hP.γμ_pos i).ne') _

/-- The two models have the same equilibria. -/
theorem Valid.field_eq_zero_iff (hP : P.Valid) {e : State ι} :
    P.field e = 0 ↔ P.reduced.field e = 0 := by
  have h1 : P.reduced.dy e = P.dy e := rfl
  have h2 : ∀ i, P.reduced.dz e i = (P.γ i + P.μ i) / P.γ i * P.dz e i := fun i => by
    have := (hP.rates.γ_pos i).ne'
    simp only [SIRS.Params.dz, dz, Params.reduced]
    field_simp
  have h3 : P.reduced.dz e = 0 ↔ P.dz e = 0 := by
    simp only [funext_iff, h2, Pi.zero_apply]
    exact forall_congr' fun i => by
      rw [mul_eq_zero, or_iff_right (div_pos (hP.γμ_pos i) (hP.rates.γ_pos i)).ne']
  simp only [field, SIRS.Params.field, Prod.mk_eq_zero, h1, h3]

/-- Admissible equilibria with infection are the endemic equilibria of the reduced model. -/
theorem Valid.isEndemic_iff (hP : P.Valid) {e : State ι} :
    P.reduced.IsEndemic e ↔ e ∈ admissible ι ∧ e ∈ infected ι ∧ P.field e = 0 := by
  rw [hP.field_eq_zero_iff]
  constructor
  · intro h
    exact ⟨fun i => ⟨h.admissible.x_nonneg i, h.admissible.y_nonneg i, h.admissible.z_nonneg i⟩,
      Function.ne_iff.1 h.y_ne_zero, h.stationary⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i => (h1 i).1, fun i => (h1 i).2.1, fun i => (h1 i).2.2⟩, Function.ne_iff.2 h2, h3⟩

/-! ### Checks of the definitions -/

/-- For `μ = 0` the equations are those of `SIRS/Model.lean`. -/
theorem field_of_μ_eq_zero (h : P.μ = 0) : P.field = P.toParams.field := by
  funext s
  simp [field, SIRS.Params.field, dy, dz, SIRS.Params.dy, SIRS.Params.dz, h, funext_iff]

/-- For `μ = 0` also `R0` is the one of `SIRS/Model.lean`. -/
theorem R0_of_μ_eq_zero [DecidableEq ι] (hP : P.Valid) (h : P.μ = 0) : P.R0 = P.toParams.R0 := by
  have h1 : P.nextGen = Matrix.of fun i j => P.W i j / P.γ j := by ext; simp [nextGen, h]
  rw [R0, h1]
  exact spectralRadius_div_eq_R0 P.W (fun i => (hP.rates.γ_pos i).ne') P.δ

end Demography.Params

/-- For the model of `SIRS/Model.lean` the general `ThresholdLaw` is `ThresholdBehaviour`. -/
theorem thresholdBehaviour_iff [DecidableEq ι] (P : SIRS.Params ι) : ThresholdBehaviour P ↔
    ThresholdLaw P.field (Demography.admissible ι) (Demography.infected ι)
      (Demography.diseaseFree ι) P.R0 := by
  have h1 : ∀ s : State ι, s.Admissible ↔ s ∈ Demography.admissible ι := fun s =>
    ⟨fun h i => ⟨h.x_nonneg i, h.y_nonneg i, h.z_nonneg i⟩,
      fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩⟩
  have h2 : ∀ s : State ι, s.y ≠ 0 ↔ s ∈ Demography.infected ι := fun s => Function.ne_iff
  have h3 : ∀ s : State ι, s.y = 0 ↔ s ∉ Demography.infected ι := fun s => by
    rw [← h2, not_not]
  have h4 : ∀ e, P.IsEndemic e ↔
      e ∈ Demography.admissible ι ∧ e ∈ Demography.infected ι ∧ P.field e = 0 := fun e => by
    rw [← h1, ← h2]
    exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  have h5 : ∀ e, LyapunovStable P e ↔ StableIn P.field (Demography.admissible ι) e := fun e => by
    simp only [LyapunovStable, StableIn, h1]
    exact Iff.rfl
  have h6 : ∀ u, P.IsSolution u ↔ Solves P.field u := fun u => Iff.rfl
  have h7 : SIRS.diseaseFree ι = Demography.diseaseFree ι := rfl
  simp only [ThresholdBehaviour, ThresholdLaw, h1, h2, h3, h4, h5, h6, h7, not_and, and_assoc,
    and_imp, ne_eq]

end SIRS
