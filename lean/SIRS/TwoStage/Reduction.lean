module

public import SIRS.TwoStage.Statement
public import SIRS.Demography.Reduction

@[expose] public section

/-!
# Two infectious stages: equilibria and `R0` come from the model with one stage

At an equilibrium `y = α a / (γ + μ)`, and `z` is a multiple of `a` as well. So `(a, y + z)` is an
equilibrium of the model of `SIRS/Model.lean` with the infection rates
`WA i j + WI i j * α j / (γ j + μ j)`, recovery rate `α + κ + μ` and a suitable rate of loss of
immunity (`Params.reduced`), and conversely. Both models have the same `R0`.
-/

open Set Filter Topology

namespace SIRS.TwoStage

open Latency (admissible)

/-- A nonnegative matrix that is positive wherever an irreducible one is, is irreducible. -/
theorem isIrreducible_of_pos {ι : Type*} {A B : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, 0 < A i j → 0 < B i j) : B.IsIrreducible where
  nonneg := hB
  connected i j := by
    obtain ⟨p, hp⟩ := hA.connected i j
    have key : ∀ {b : ι} (q : @Quiver.Path ι (Matrix.toQuiver A) i b),
        ∃ q' : @Quiver.Path ι (Matrix.toQuiver B) i b,
          @Quiver.Path.length ι (Matrix.toQuiver B) i b q'
            = @Quiver.Path.length ι (Matrix.toQuiver A) i b q := by
      intro b q
      induction q with
      | nil => exact ⟨@Quiver.Path.nil ι (Matrix.toQuiver B) i, rfl⟩
      | cons _ e ih =>
        obtain ⟨q', hq'⟩ := ih
        exact ⟨@Quiver.Path.cons ι (Matrix.toQuiver B) _ _ _ q' ⟨h _ _ e.down⟩,
          congrArg (· + 1) hq'⟩
    obtain ⟨q, hq⟩ := key p
    exact ⟨q, hq ▸ hp⟩

namespace Params

variable {ι : Type*} {P : Params ι}

theorem Valid.r_pos (hP : P.Valid) (i : ι) : 0 < P.α i + P.κ i + P.μ i := by
  linarith [hP.α_pos i, hP.κ_nonneg i, hP.μ_nonneg i]

theorem Valid.γμ_pos (hP : P.Valid) (i : ι) : 0 < P.γ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.γ_pos i) (hP.μ_nonneg i)

theorem Valid.δμ_pos (hP : P.Valid) (i : ι) : 0 < P.δ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.δ_pos i) (hP.μ_nonneg i)

/-- The infection rates of the reduced model. -/
noncomputable def W (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.WA i j + P.WI i j * (P.α j / (P.γ j + P.μ j))

/-- `y / a` at an equilibrium is positive. -/
theorem Valid.quot_pos (hP : P.Valid) (i : ι) : 0 < P.α i / (P.γ i + P.μ i) :=
  div_pos (hP.α_pos i) (hP.γμ_pos i)

theorem Valid.nextGen_eq (hP : P.Valid) (i j : ι) :
    P.nextGen i j = P.W i j / (P.α j + P.κ j + P.μ j) := by
  have := (hP.r_pos j).ne'
  have := (hP.γμ_pos j).ne'
  simp only [nextGen, W, Matrix.of_apply]
  field_simp

theorem Valid.W_nonneg (hP : P.Valid) (i j : ι) : 0 ≤ P.W i j :=
  add_nonneg (hP.WA_nonneg i j) (mul_nonneg (hP.WI_nonneg i j) (hP.quot_pos j).le)

/-- Where the matrix is positive, at least one of the two stages infects. -/
theorem Valid.W_pos_iff (hP : P.Valid) (i j : ι) : 0 < P.W i j ↔ 0 < P.WA i j ∨ 0 < P.WI i j := by
  constructor
  · intro h
    by_contra! h1
    have h2 := le_antisymm h1.1 (hP.WA_nonneg i j)
    have h3 := le_antisymm h1.2 (hP.WI_nonneg i j)
    simp [W, h2, h3] at h
  · rintro (h | h)
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (hP.WI_nonneg i j) (hP.quot_pos j).le)
    · exact add_pos_of_nonneg_of_pos (hP.WA_nonneg i j) (mul_pos h (hP.quot_pos j))

theorem Valid.W_isIrreducible (hP : P.Valid) : P.W.IsIrreducible :=
  isIrreducible_of_pos hP.irreducible hP.W_nonneg fun i j h => by
    rw [hP.nextGen_eq] at h
    exact (div_pos_iff_of_pos_right (hP.r_pos j)).1 h

/-- The network hypothesis in elementary terms: the next-generation matrix is irreducible if and
only if the matrix `WA + WI` is. -/
theorem nextGen_isIrreducible_iff (hA : ∀ i j, 0 ≤ P.WA i j) (hI : ∀ i j, 0 ≤ P.WI i j)
    (hr : ∀ i, 0 < P.α i + P.κ i + P.μ i) (hα : ∀ i, 0 < P.α i) (hg : ∀ i, 0 < P.γ i + P.μ i) :
    P.nextGen.IsIrreducible ↔ (P.WA + P.WI).IsIrreducible := by
  have h0 : ∀ i j, 0 ≤ P.nextGen i j := fun i j => add_nonneg (div_nonneg (hA i j) (hr j).le)
    (div_nonneg (mul_nonneg (hI i j) (hα j).le) (mul_pos (hr j) (hg j)).le)
  have h1 : ∀ i j, 0 ≤ (P.WA + P.WI) i j := fun i j => add_nonneg (hA i j) (hI i j)
  refine ⟨fun h => isIrreducible_of_pos h h1 fun i j hij => ?_,
    fun h => isIrreducible_of_pos h h0 fun i j hij => ?_⟩
  · refine (h1 i j).lt_of_ne' fun h2 => hij.ne' ?_
    have h3 : P.WA i j + P.WI i j = 0 := h2
    have h4 : P.WA i j = 0 := by linarith [hA i j, hI i j]
    have h5 : P.WI i j = 0 := by linarith
    simp [nextGen, h4, h5]
  · rcases (hA i j).eq_or_lt with h2 | h2
    · have h3 : 0 < P.WI i j := by
        have : 0 < P.WA i j + P.WI i j := hij
        linarith
      exact add_pos_of_nonneg_of_pos (div_nonneg (hA i j) (hr j).le)
        (div_pos (mul_pos h3 (hα j)) (mul_pos (hr j) (hg j)))
    · exact add_pos_of_pos_of_nonneg (div_pos h2 (hr j))
        (div_nonneg (mul_nonneg (hI i j) (hα j).le) (mul_pos (hr j) (hg j)).le)

/-- `z / a` at an equilibrium. -/
noncomputable def immuneRatio (P : Params ι) (i : ι) : ℝ :=
  (P.κ i + P.γ i * (P.α i / (P.γ i + P.μ i))) / (P.δ i + P.μ i)

theorem Valid.immuneRatio_pos (hP : P.Valid) (i : ι) : 0 < P.immuneRatio i :=
  div_pos (add_pos_of_nonneg_of_pos (hP.κ_nonneg i) (mul_pos (hP.γ_pos i) (hP.quot_pos i)))
    (hP.δμ_pos i)

/-- `(y + z) / a` at an equilibrium. -/
noncomputable def ratio (P : Params ι) (i : ι) : ℝ :=
  P.α i / (P.γ i + P.μ i) + P.immuneRatio i

theorem Valid.ratio_pos (hP : P.Valid) (i : ι) : 0 < P.ratio i :=
  add_pos (hP.quot_pos i) (hP.immuneRatio_pos i)

/-- The model with one stage, without births and deaths, that has the same `R0` and, up to
`(a, y, z) ↦ (a, y + z)`, the same equilibria. -/
noncomputable def reduced (P : Params ι) : SIRS.Params ι :=
  ⟨P.W, fun i => P.α i + P.κ i + P.μ i, fun i => (P.α i + P.κ i + P.μ i) / P.ratio i⟩

theorem Valid.reduced (hP : P.Valid) : P.reduced.Valid where
  irreducible := hP.W_isIrreducible
  γ_pos := hP.r_pos
  δ_pos i := div_pos (hP.r_pos i) (hP.ratio_pos i)

variable [Fintype ι]

theorem Valid.R0_eq [DecidableEq ι] (hP : P.Valid) : P.R0 = P.reduced.R0 := by
  have h : P.nextGen = Matrix.of fun i j => P.W i j / (P.α j + P.κ j + P.μ j) := by
    ext i j
    exact hP.nextGen_eq i j
  rw [R0, h]
  exact spectralRadius_div_eq_R0 P.W (fun i => (hP.r_pos i).ne') _

/-- The three equations of an equilibrium. -/
theorem field_eq_zero_iff {e : State ι} : P.field e = 0 ↔ ∀ i,
    e.x i * P.force e i = (P.α i + P.κ i + P.μ i) * e.a i ∧
    P.α i * e.a i = (P.γ i + P.μ i) * e.y i ∧
    P.κ i * e.a i + P.γ i * e.y i = (P.δ i + P.μ i) * e.z i := by
  simp only [field, Prod.mk_eq_zero, funext_iff, da, dy, dz, Pi.zero_apply, sub_eq_zero,
    ← forall_and]

/-- If `y = α a / (γ + μ)`, the force of infection is the one of the reduced model. -/
theorem force_eq {s : State ι} (h : ∀ i, s.y i = P.α i / (P.γ i + P.μ i) * s.a i) (i : ι) :
    P.force s i = ∑ j, P.W i j * s.a j :=
  Finset.sum_congr rfl fun j _ => by rw [h j, W, Matrix.of_apply]; ring

/-- At an equilibrium `y` and `z` are multiples of `a`. -/
theorem Valid.y_eq_and_z_eq (hP : P.Valid) {e : State ι} (hF : P.field e = 0) (i : ι) :
    e.y i = P.α i / (P.γ i + P.μ i) * e.a i ∧ e.z i = P.immuneRatio i * e.a i := by
  obtain ⟨-, h2, h3⟩ := field_eq_zero_iff.1 hF i
  have g0 := (hP.γμ_pos i).ne'
  have d0 := (hP.δμ_pos i).ne'
  have h4 : e.y i = P.α i / (P.γ i + P.μ i) * e.a i := by
    field_simp
    linarith
  refine ⟨h4, ?_⟩
  rw [h4] at h3
  rw [immuneRatio, div_mul_eq_mul_div, eq_div_iff d0]
  linarith

/-- An admissible equilibrium with infection gives an endemic equilibrium of the reduced model. -/
theorem Valid.isEndemic_reduced (hP : P.Valid) {e : State ι} (he : e ∈ admissible ι)
    (hI : e ∈ P.infected) (hF : P.field e = 0) :
    P.reduced.IsEndemic (e.a, fun i => e.y i + e.z i) := by
  have hF' := field_eq_zero_iff.1 hF
  have hyz := hP.y_eq_and_z_eq hF
  have hx : ∀ i, SIRS.State.x (e.a, fun i => e.y i + e.z i) i = e.x i := fun i => by
    change 1 - e.a i - (e.y i + e.z i) = 1 - e.a i - e.y i - e.z i
    ring
  refine ⟨⟨fun i => (hx i).symm ▸ (he i).1, fun i => (he i).2.1,
    fun i => add_nonneg (he i).2.2.1 (he i).2.2.2⟩, fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hI
    have h1 : e.a i = 0 := congrFun h i
    exact hi.elim (fun h => h h1) fun h => h.1 (by rw [(hyz i).1, h1, mul_zero])
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change SIRS.State.x (e.a, fun i => e.y i + e.z i) i * ∑ j, P.W i j * e.a j
        - (P.α i + P.κ i + P.μ i) * e.a i = 0
      rw [hx, ← force_eq fun i => (hyz i).1, (hF' i).1, sub_self]
    · change (P.α i + P.κ i + P.μ i) * e.a i
        - (P.α i + P.κ i + P.μ i) / P.ratio i * (e.y i + e.z i) = 0
      have h6 : e.y i + e.z i = P.ratio i * e.a i := by
        rw [(hyz i).1, (hyz i).2, ratio]; ring
      have := (hP.ratio_pos i).ne'
      rw [h6]
      field_simp
      ring

/-- **If `1 < R0`, there is an admissible equilibrium with infection.** -/
theorem Valid.exists_equilibrium [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ e ∈ admissible ι, e ∈ P.infected ∧ P.field e = 0 := by
  obtain ⟨d, hd⟩ := exists_isEndemic hP.reduced (hP.R0_eq ▸ hR)
  have ha := hd.admissible.y_nonneg
  let e : State ι := (d.y, fun i => P.α i / (P.γ i + P.μ i) * d.y i,
    fun i => P.immuneRatio i * d.y i)
  have hz : ∀ i, d.z i = P.ratio i * d.y i := fun i => by
    have h1 : (P.α i + P.κ i + P.μ i) * d.y i
      - (P.α i + P.κ i + P.μ i) / P.ratio i * d.z i = 0 := hd.dz_eq_zero i
    have h2 := (hP.r_pos i).ne'
    have h3 := (hP.ratio_pos i).ne'
    have h4 : (P.α i + P.κ i + P.μ i) * (P.ratio i * d.y i - d.z i) = 0 := by
      field_simp at h1
      linear_combination h1
    linarith [(mul_eq_zero.1 h4).resolve_left h2]
  have hx : ∀ i, e.x i = d.x i := fun i => by
    have h1 : d.x i = 1 - d.y i - d.z i := rfl
    rw [h1, hz i, ratio]
    change 1 - d.y i - P.α i / (P.γ i + P.μ i) * d.y i - P.immuneRatio i * d.y i = _
    ring
  refine ⟨e, fun i => ⟨(hx i).symm ▸ hd.admissible.x_nonneg i, ha i,
    mul_nonneg (hP.quot_pos i).le (ha i), mul_nonneg (hP.immuneRatio_pos i).le (ha i)⟩, ?_,
    field_eq_zero_iff.2 fun i => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hd.y_ne_zero
    exact ⟨i, Or.inl hi⟩
  · rw [force_eq (s := e) fun i => rfl, hx i]
    exact sub_eq_zero.1 (hd.dy_eq_zero i)
  · change P.α i * d.y i = (P.γ i + P.μ i) * (P.α i / (P.γ i + P.μ i) * d.y i)
    have := (hP.γμ_pos i).ne'
    field_simp
  · change P.κ i * d.y i + P.γ i * (P.α i / (P.γ i + P.μ i) * d.y i)
      = (P.δ i + P.μ i) * (P.immuneRatio i * d.y i)
    have := (hP.δμ_pos i).ne'
    rw [immuneRatio, ← mul_assoc (P.δ i + P.μ i), mul_div_cancel₀ _ this]
    ring

end Params

end SIRS.TwoStage
