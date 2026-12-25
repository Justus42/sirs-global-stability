module

public import SIRS.ImmuneBirths.Statement
public import SIRS.Demography.Reduction

@[expose] public section

/-!
# Two stages of immunity with births: equilibria and `R0` come from the model with one stage

At an equilibrium `z₁ + z₂ = γ * T * y` with the mean time `T` (`Params.duration`) that a recovered
person spends immune and alive. So `(y, z₁ + z₂)` is an equilibrium of the model of `SIRS/Model.lean`
with the same `W`, the recovery rates `γ + μ` and suitable rates of loss of immunity
(`Params.reduced`), and conversely. Both models have the same `R0`. Their solutions differ.

The last part checks the definitions: for `μ = 0` the model is the one of
`SIRS/ImmuneStages/Statement.lean`.
-/

open Set Filter Topology

namespace SIRS.ImmuneBirths.Params

open ImmuneStages (admissible infected)

variable {ι : Type*} {P : Params ι}

theorem Valid.W_nonneg (hP : P.Valid) (i j : ι) : 0 ≤ P.W i j :=
  hP.irreducible.nonneg i j

theorem Valid.γμ_pos (hP : P.Valid) (i : ι) : 0 < P.γ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.γ_pos i) (hP.μ_nonneg i)

theorem Valid.δ₁μ_pos (hP : P.Valid) (i : ι) : 0 < P.δ₁ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.δ₁_pos i) (hP.μ_nonneg i)

/-- The mean time that a recovered person spends immune and alive. -/
noncomputable def duration (P : Params ι) (i : ι) : ℝ :=
  1 / (P.δ₁ i + P.μ i) + P.δ₁ i / ((P.δ₁ i + P.μ i) * (P.δ₂ i + P.μ i))

theorem Valid.duration_pos (hP : P.Valid) (i : ι) : 0 < P.duration i :=
  add_pos (one_div_pos.2 (hP.δ₁μ_pos i))
    (div_pos (hP.δ₁_pos i) (mul_pos (hP.δ₁μ_pos i) (hP.δ₂μ_pos i)))

/-- The model with one stage of immunity that has the same equilibria. -/
noncomputable def reduced (P : Params ι) : SIRS.Params ι :=
  ⟨P.W, fun i => P.γ i + P.μ i, fun i => (P.γ i + P.μ i) / (P.γ i * P.duration i)⟩

theorem Valid.reduced (hP : P.Valid) : P.reduced.Valid where
  irreducible := hP.irreducible
  γ_pos := hP.γμ_pos
  δ_pos i := div_pos (hP.γμ_pos i) (mul_pos (hP.γ_pos i) (hP.duration_pos i))

variable [Fintype ι]

theorem Valid.R0_eq [DecidableEq ι] (hP : P.Valid) : P.R0 = P.reduced.R0 :=
  spectralRadius_div_eq_R0 P.W (fun i => (hP.γμ_pos i).ne') _

/-- The three equations of an equilibrium. -/
theorem field_eq_zero_iff {e : State ι} : P.field e = 0 ↔ ∀ i,
    e.x i * ∑ j, P.W i j * e.y j = (P.γ i + P.μ i) * e.y i ∧
    P.γ i * e.y i = (P.δ₁ i + P.μ i) * e.z₁ i ∧
      P.δ₁ i * e.z₁ i = (P.δ₂ i + P.μ i) * e.z₂ i := by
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
      - (P.γ i + P.μ i) * e.y i = 0
    rw [hx, (hF' i).1, sub_self]
  · change (P.γ i + P.μ i) * e.y i
      - (P.γ i + P.μ i) / (P.γ i * P.duration i) * (e.z₁ i + e.z₂ i) = 0
    obtain ⟨-, h2, h3⟩ := hF' i
    have d1 := (hP.δ₁μ_pos i).ne'
    have d2 := (hP.δ₂μ_pos i).ne'
    have h4 : e.z₁ i = P.γ i * e.y i * (1 / (P.δ₁ i + P.μ i)) := by rw [h2]; field_simp
    have h5 : e.z₂ i = P.δ₁ i * e.z₁ i * (1 / (P.δ₂ i + P.μ i)) := by rw [h3]; field_simp
    have h6 : e.z₁ i + e.z₂ i = P.γ i * P.duration i * e.y i := by
      rw [h5, h4, duration]; field_simp
    have := (hP.duration_pos i).ne'
    have := (hP.γ_pos i).ne'
    rw [h6]
    field_simp
    ring

/-- **If `1 < R0`, there is an admissible equilibrium with infection.** -/
theorem Valid.exists_equilibrium [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ e ∈ admissible ι, e ∈ infected ι ∧ P.field e = 0 := by
  obtain ⟨d, hd⟩ := exists_isEndemic hP.reduced (hP.R0_eq ▸ hR)
  have hy := hd.admissible.y_nonneg
  let a : ι → ℝ := fun i => P.γ i / (P.δ₁ i + P.μ i)
  let b : ι → ℝ := fun i => a i * (P.δ₁ i / (P.δ₂ i + P.μ i))
  have ha : ∀ i, 0 < a i := fun i => div_pos (hP.γ_pos i) (hP.δ₁μ_pos i)
  have hb : ∀ i, 0 < b i := fun i => mul_pos (ha i) (div_pos (hP.δ₁_pos i) (hP.δ₂μ_pos i))
  let e : State ι := (d.y, fun i => a i * d.y i, fun i => b i * d.y i)
  have hx : ∀ i, e.x i = d.x i := fun i => by
    have h1 : d.x i = 1 - d.y i - d.z i := rfl
    have h2 : (P.γ i + P.μ i) * d.y i
      - (P.γ i + P.μ i) / (P.γ i * P.duration i) * d.z i = 0 := hd.dz_eq_zero i
    have g1 := (hP.δ₁μ_pos i).ne'
    have g2 := (hP.δ₂μ_pos i).ne'
    have h3 : d.z i = P.γ i * P.duration i * d.y i := by
      have g3 := (hP.duration_pos i).ne'
      have g4 := (hP.γ_pos i).ne'
      have g5 := (hP.γμ_pos i).ne'
      have h4 : (P.γ i + P.μ i) * (P.γ i * P.duration i * d.y i - d.z i) = 0 := by
        field_simp at h2
        linear_combination h2
      linarith [(mul_eq_zero.1 h4).resolve_left g5]
    have h5 : a i + b i = P.γ i * P.duration i := by
      simp only [a, b, duration]; field_simp
    rw [h1, h3, ← h5]
    change 1 - d.y i - a i * d.y i - b i * d.y i = _
    ring
  refine ⟨e, fun i => ⟨(hx i).symm ▸ hd.admissible.x_nonneg i, hy i,
    mul_nonneg (ha i).le (hy i), mul_nonneg (hb i).le (hy i)⟩, Function.ne_iff.1 hd.y_ne_zero,
    field_eq_zero_iff.2 fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [hx i]
    exact sub_eq_zero.1 (hd.dy_eq_zero i)
  · change P.γ i * d.y i = (P.δ₁ i + P.μ i) * (P.γ i / (P.δ₁ i + P.μ i) * d.y i)
    have := (hP.δ₁μ_pos i).ne'
    field_simp
  · change P.δ₁ i * (a i * d.y i)
      = (P.δ₂ i + P.μ i) * (a i * (P.δ₁ i / (P.δ₂ i + P.μ i)) * d.y i)
    have := (hP.δ₂μ_pos i).ne'
    field_simp

/-! ### Checks of the definitions -/

/-- The rates without births and deaths. -/
def withoutBirths (P : Params ι) : ImmuneStages.Params ι := ⟨P.W, P.γ, P.δ₁, P.δ₂⟩

/-- For `μ = 0` the equations are those of `SIRS/ImmuneStages/Statement.lean`. -/
theorem field_of_μ_eq_zero (h : P.μ = 0) : P.field = P.withoutBirths.field := by
  funext s
  simp [field, ImmuneStages.Params.field, dy, dz₁, dz₂, ImmuneStages.Params.dy,
    ImmuneStages.Params.dz₁, ImmuneStages.Params.dz₂, withoutBirths, h, funext_iff]

/-- For `μ = 0` also `R0` is the one of `SIRS/ImmuneStages/Statement.lean`. -/
theorem R0_of_μ_eq_zero [DecidableEq ι] (h : P.μ = 0) : P.R0 = P.withoutBirths.R0 := by
  have h1 : P.nextGen = P.withoutBirths.nextGen := by
    ext; simp [nextGen, ImmuneStages.Params.nextGen, withoutBirths, h]
  rw [R0, h1, ImmuneStages.Params.R0]

omit [Fintype ι] in
/-- For `μ = 0` the assumptions are those of `SIRS/ImmuneStages/Statement.lean`. -/
theorem valid_iff_of_μ_eq_zero (h : P.μ = 0) : P.Valid ↔ P.withoutBirths.Valid := by
  have h1 : ∀ i, P.μ i = 0 := fun i => congrFun h i
  constructor
  · intro hP
    exact ⟨hP.irreducible, hP.γ_pos, hP.δ₁_pos, fun i => by simpa [h1, withoutBirths] using hP.δ₂μ_pos i⟩
  · intro hP
    exact ⟨hP.irreducible, hP.γ_pos, hP.δ₁_pos, fun i => (hP.δ₂_pos i).le, fun i => (h1 i).ge,
      fun i => by simpa [h1, withoutBirths] using hP.δ₂_pos i⟩

end SIRS.ImmuneBirths.Params
