module

public import SIRS.LateWaning.Statement
public import SIRS.Demography.Reduction

@[expose] public section

/-!
# Two states of protection: equilibria and `R0` come from the model with one stage

At an equilibrium `γ y = (δ₁ + ε) z₁` and `δ₁ z₁ = δ₂ z₂`. So `(y, z₁ + z₂)` is an equilibrium of
the model of `SIRS/Model.lean` with the same `W` and `γ` and mean duration of protection
`(1 + δ₁ / δ₂) / (δ₁ + ε)` (`Params.reduced`), and conversely. Both models have the same `R0`. Their
solutions differ.
-/

open Set Filter Topology

namespace SIRS.LateWaning.Params

open ImmuneStages (admissible infected)

variable {ι : Type*} {P : Params ι}

theorem Valid.W_nonneg (hP : P.Valid) (i j : ι) : 0 ≤ P.W i j :=
  hP.irreducible.nonneg i j

/-- People leave the first state at the rate `δ₁ i + ε i > 0`. -/
theorem Valid.out_pos (hP : P.Valid) (i : ι) : 0 < P.δ₁ i + P.ε i :=
  add_pos_of_pos_of_nonneg (hP.δ₁_pos i) (hP.ε_nonneg i)

/-- The mean duration of protection. -/
noncomputable def duration (P : Params ι) (i : ι) : ℝ :=
  (1 + P.δ₁ i / P.δ₂ i) / (P.δ₁ i + P.ε i)

theorem Valid.duration_pos (hP : P.Valid) (i : ι) : 0 < P.duration i :=
  div_pos (add_pos one_pos (div_pos (hP.δ₁_pos i) (hP.δ₂_pos i))) (hP.out_pos i)

/-- The model with one stage of immunity of the same mean duration. -/
noncomputable def reduced (P : Params ι) : SIRS.Params ι := ⟨P.W, P.γ, fun i => 1 / P.duration i⟩

theorem Valid.reduced (hP : P.Valid) : P.reduced.Valid where
  irreducible := hP.irreducible
  γ_pos := hP.γ_pos
  δ_pos i := one_div_pos.2 (hP.duration_pos i)

variable [Fintype ι]

theorem Valid.R0_eq [DecidableEq ι] (hP : P.Valid) : P.R0 = P.reduced.R0 :=
  spectralRadius_div_eq_R0 P.W (fun i => (hP.γ_pos i).ne') _

/-- The three equations of an equilibrium. -/
theorem field_eq_zero_iff {e : State ι} : P.field e = 0 ↔ ∀ i,
    e.x i * ∑ j, P.W i j * e.y j = P.γ i * e.y i ∧
    P.γ i * e.y i = (P.δ₁ i + P.ε i) * e.z₁ i ∧ P.δ₁ i * e.z₁ i = P.δ₂ i * e.z₂ i := by
  simp only [field, Prod.mk_eq_zero, funext_iff, dy, dz₁, dz₂, Pi.zero_apply, sub_eq_zero,
    ← forall_and]

/-- An admissible equilibrium with infection gives an endemic equilibrium of the reduced model. -/
theorem Valid.isEndemic_reduced (hP : P.Valid) {e : State ι} (he : e ∈ admissible ι)
    (hI : e ∈ infected ι) (hF : P.field e = 0) :
    P.reduced.IsEndemic (e.y, fun i => e.z₁ i + e.z₂ i) := by
  have hF' := field_eq_zero_iff.1 hF
  have hx : ∀ i, SIRS.State.x (e.y, fun i => e.z₁ i + e.z₂ i) i = e.x i := fun i => by
    change 1 - e.y i - (e.z₁ i + e.z₂ i) = 1 - e.y i - e.z₁ i - e.z₂ i
    ring
  refine ⟨⟨fun i => (hx i).symm ▸ (he i).1, fun i => (he i).2.1,
    fun i => add_nonneg (he i).2.2.1 (he i).2.2.2⟩, Function.ne_iff.2 hI, ?_⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change SIRS.State.x (e.y, fun i => e.z₁ i + e.z₂ i) i * ∑ j, P.W i j * e.y j
      - P.γ i * e.y i = 0
    rw [hx, (hF' i).1, sub_self]
  · change P.γ i * e.y i - 1 / P.duration i * (e.z₁ i + e.z₂ i) = 0
    obtain ⟨-, h2, h3⟩ := hF' i
    have d1 := (hP.out_pos i).ne'
    have d2 := (hP.δ₂_pos i).ne'
    have h5 : e.z₂ i = P.δ₁ i * e.z₁ i / P.δ₂ i := by rw [h3]; field_simp
    have h6 : e.z₁ i + e.z₂ i = P.γ i * e.y i * P.duration i := by
      rw [h5, h2, duration]
      field_simp
    have := (hP.duration_pos i).ne'
    rw [h6]
    field_simp
    ring

/-- **If `1 < R0`, there is an admissible equilibrium with infection.** -/
theorem Valid.exists_equilibrium [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ e ∈ admissible ι, e ∈ infected ι ∧ P.field e = 0 := by
  obtain ⟨d, hd⟩ := exists_isEndemic hP.reduced (hP.R0_eq ▸ hR)
  have hy := hd.admissible.y_nonneg
  let e : State ι := (d.y, fun i => P.γ i / (P.δ₁ i + P.ε i) * d.y i,
    fun i => P.δ₁ i / P.δ₂ i * (P.γ i / (P.δ₁ i + P.ε i) * d.y i))
  have hx : ∀ i, e.x i = d.x i := fun i => by
    have h1 : d.x i = 1 - d.y i - d.z i := rfl
    have h2 : P.γ i * d.y i - 1 / P.duration i * d.z i = 0 := hd.dz_eq_zero i
    have h3 : d.z i = P.γ i * d.y i * P.duration i := by
      have := (hP.duration_pos i).ne'
      field_simp at h2
      linarith
    rw [h1, h3, duration]
    change 1 - d.y i - P.γ i / (P.δ₁ i + P.ε i) * d.y i
      - P.δ₁ i / P.δ₂ i * (P.γ i / (P.δ₁ i + P.ε i) * d.y i) = _
    ring
  have hz : ∀ i, 0 ≤ P.γ i / (P.δ₁ i + P.ε i) * d.y i := fun i =>
    mul_nonneg (div_pos (hP.γ_pos i) (hP.out_pos i)).le (hy i)
  refine ⟨e, fun i => ⟨(hx i).symm ▸ hd.admissible.x_nonneg i, hy i, hz i,
    mul_nonneg (div_pos (hP.δ₁_pos i) (hP.δ₂_pos i)).le (hz i)⟩,
    Function.ne_iff.1 hd.y_ne_zero, field_eq_zero_iff.2 fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [hx i]
    exact sub_eq_zero.1 (hd.dy_eq_zero i)
  · change P.γ i * d.y i = (P.δ₁ i + P.ε i) * (P.γ i / (P.δ₁ i + P.ε i) * d.y i)
    have := (hP.out_pos i).ne'
    field_simp
  · change P.δ₁ i * (P.γ i / (P.δ₁ i + P.ε i) * d.y i)
      = P.δ₂ i * (P.δ₁ i / P.δ₂ i * (P.γ i / (P.δ₁ i + P.ε i) * d.y i))
    have := (hP.δ₂_pos i).ne'
    field_simp

end SIRS.LateWaning.Params
