module

public import SIRS.Latency.Statement
public import SIRS.Demography.Reduction

@[expose] public section

/-!
# Latent period: equilibria and `R0` come from the model without it

At an equilibrium `α a = (γ + μ) y` and `γ y = (δ + μ) z`. So `(y, a + z)` is an equilibrium of the
model of `SIRS/Model.lean` with recovery rate `(α + μ) * (γ + μ) / α` and a suitable rate of loss of
immunity (`Params.reduced`), and conversely. Both models have the same `R0`.
-/

open Set Filter Topology

namespace SIRS.Latency.Params

variable {ι : Type*} {P : Params ι}

theorem Valid.αμ_pos (hP : P.Valid) (i : ι) : 0 < P.α i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.α_pos i) (hP.μ_nonneg i)

theorem Valid.γμ_pos (hP : P.Valid) (i : ι) : 0 < P.γ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.γ_pos i) (hP.μ_nonneg i)

theorem Valid.δμ_pos (hP : P.Valid) (i : ι) : 0 < P.δ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.δ_pos i) (hP.μ_nonneg i)

theorem Valid.W_nonneg (hP : P.Valid) (i j : ι) : 0 ≤ P.W i j :=
  hP.irreducible.nonneg i j

/-- `(a + z) / y` at an equilibrium. -/
noncomputable def ratio (P : Params ι) (i : ι) : ℝ :=
  (P.γ i + P.μ i) / P.α i + P.γ i / (P.δ i + P.μ i)

theorem Valid.ratio_pos (hP : P.Valid) (i : ι) : 0 < P.ratio i :=
  add_pos (div_pos (hP.γμ_pos i) (hP.α_pos i)) (div_pos (hP.γ_pos i) (hP.δμ_pos i))

/-- The removal rate of the reduced model. -/
noncomputable def g (P : Params ι) (i : ι) : ℝ := (P.α i + P.μ i) * (P.γ i + P.μ i) / P.α i

theorem Valid.g_pos (hP : P.Valid) (i : ι) : 0 < P.g i :=
  div_pos (mul_pos (hP.αμ_pos i) (hP.γμ_pos i)) (hP.α_pos i)

/-- The model without latent period, births and deaths that has the same `R0` and, up to
`(a, y, z) ↦ (y, a + z)`, the same equilibria. -/
noncomputable def reduced (P : Params ι) : SIRS.Params ι := ⟨P.W, P.g, fun i => P.g i / P.ratio i⟩

theorem Valid.reduced (hP : P.Valid) : P.reduced.Valid where
  irreducible := hP.irreducible
  γ_pos := hP.g_pos
  δ_pos i := div_pos (hP.g_pos i) (hP.ratio_pos i)

variable [Fintype ι]

theorem Valid.R0_eq [DecidableEq ι] (hP : P.Valid) : P.R0 = P.reduced.R0 := by
  have h : P.nextGen = Matrix.of fun i j => P.W i j / P.g j := by
    ext i j
    have := (hP.α_pos j).ne'
    have := (hP.αμ_pos j).ne'
    have := (hP.γμ_pos j).ne'
    simp only [nextGen, g, Matrix.of_apply]
    field_simp
  rw [R0, h]
  exact spectralRadius_div_eq_R0 P.W (fun i => (hP.g_pos i).ne') _

/-- The three equations of an equilibrium. -/
theorem field_eq_zero_iff {e : State ι} : P.field e = 0 ↔ ∀ i,
    e.x i * ∑ j, P.W i j * e.y j = (P.α i + P.μ i) * e.a i ∧
    P.α i * e.a i = (P.γ i + P.μ i) * e.y i ∧ P.γ i * e.y i = (P.δ i + P.μ i) * e.z i := by
  simp only [field, Prod.mk_eq_zero, funext_iff, da, dy, dz, Pi.zero_apply, sub_eq_zero,
    ← forall_and]

/-- An admissible equilibrium with infection gives an endemic equilibrium of the reduced model. -/
theorem Valid.isEndemic_reduced (hP : P.Valid) {e : State ι} (he : e ∈ admissible ι)
    (hI : e ∈ infected ι) (hF : P.field e = 0) :
    P.reduced.IsEndemic (e.y, fun i => e.a i + e.z i) := by
  have hF' := field_eq_zero_iff.1 hF
  have hx : ∀ i, SIRS.State.x (e.y, fun i => e.a i + e.z i) i = e.x i := fun i => by
    change 1 - e.y i - (e.a i + e.z i) = 1 - e.a i - e.y i - e.z i
    ring
  refine ⟨⟨fun i => (hx i).symm ▸ (he i).1, fun i => (he i).2.2.1,
    fun i => add_nonneg (he i).2.1 (he i).2.2.2⟩, fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hI
    have h1 : e.y i = 0 := congrFun h i
    have h2 := (hF' i).2.1
    rw [h1, mul_zero] at h2
    exact hi.elim (fun h => h ((mul_eq_zero.1 h2).resolve_left (hP.α_pos i).ne')) (fun h => h h1)
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change SIRS.State.x (e.y, fun i => e.a i + e.z i) i * ∑ j, P.W i j * e.y j - P.g i * e.y i = 0
      obtain ⟨h1, h2, -⟩ := hF' i
      have := (hP.α_pos i).ne'
      rw [hx, h1, g]
      field_simp
      linear_combination (P.α i + P.μ i) * h2
    · change P.g i * e.y i - P.g i / P.ratio i * (e.a i + e.z i) = 0
      obtain ⟨-, h2, h3⟩ := hF' i
      have h4 : e.a i = (P.γ i + P.μ i) / P.α i * e.y i := by
        have := (hP.α_pos i).ne'
        field_simp
        linarith
      have h5 : e.z i = P.γ i / (P.δ i + P.μ i) * e.y i := by
        have := (hP.δμ_pos i).ne'
        field_simp
        linarith
      have h6 : e.a i + e.z i = P.ratio i * e.y i := by rw [h4, h5, ratio]; ring
      have := (hP.ratio_pos i).ne'
      rw [h6]
      field_simp
      ring

/-- **If `1 < R0`, there is an admissible equilibrium with infection.** -/
theorem Valid.exists_equilibrium [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ e ∈ admissible ι, e ∈ infected ι ∧ P.field e = 0 := by
  obtain ⟨d, hd⟩ := exists_isEndemic hP.reduced (hP.R0_eq ▸ hR)
  have hy := hd.admissible.y_nonneg
  let e : State ι := (fun i => (P.γ i + P.μ i) / P.α i * d.y i, d.y,
    fun i => P.γ i / (P.δ i + P.μ i) * d.y i)
  have hz : ∀ i, d.z i = P.ratio i * d.y i := fun i => by
    have h1 : P.g i * d.y i - P.g i / P.ratio i * d.z i = 0 := hd.dz_eq_zero i
    have h2 := (hP.g_pos i).ne'
    have h3 := (hP.ratio_pos i).ne'
    have h4 : P.g i * (P.ratio i * d.y i - d.z i) = 0 := by
      field_simp at h1
      linear_combination h1
    linarith [(mul_eq_zero.1 h4).resolve_left h2]
  have hx : ∀ i, e.x i = d.x i := fun i => by
    have h1 : d.x i = 1 - d.y i - d.z i := rfl
    rw [h1, hz i, ratio]
    change 1 - (P.γ i + P.μ i) / P.α i * d.y i - d.y i - P.γ i / (P.δ i + P.μ i) * d.y i = _
    ring
  refine ⟨e, fun i => ⟨(hx i).symm ▸ hd.admissible.x_nonneg i,
    mul_nonneg (div_pos (hP.γμ_pos i) (hP.α_pos i)).le (hy i), hy i,
    mul_nonneg (div_pos (hP.γ_pos i) (hP.δμ_pos i)).le (hy i)⟩, ?_, field_eq_zero_iff.2 fun i => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hd.y_ne_zero
    exact ⟨i, Or.inr hi⟩
  · have h1 : d.x i * ∑ j, P.W i j * d.y j - P.g i * d.y i = 0 := hd.dy_eq_zero i
    have h2 := (hP.α_pos i).ne'
    have h3 := (hP.δμ_pos i).ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [hx i]
      change d.x i * ∑ j, P.W i j * d.y j
        = (P.α i + P.μ i) * ((P.γ i + P.μ i) / P.α i * d.y i)
      rw [sub_eq_zero.1 h1, g]
      ring
    · change P.α i * ((P.γ i + P.μ i) / P.α i * d.y i) = (P.γ i + P.μ i) * d.y i
      field_simp
    · change P.γ i * d.y i = (P.δ i + P.μ i) * (P.γ i / (P.δ i + P.μ i) * d.y i)
      field_simp

end SIRS.Latency.Params
