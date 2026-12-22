module

public import SIRS.Stages.Main

@[expose] public section

/-!
# One stage: the SIRS model with births and deaths

`Demography.Params.oneStage` writes the model of `SIRS/Demography/Statement.lean` as a model with one
stage of infection in every city. The equations, `R0`, the assumptions and the states correspond, and
`demography_of_stages` derives `Demography.ThresholdTheorem` from `Stages.ThresholdTheorem`. For
`μ = 0` the model with births and deaths is the one of `SIRS/Model.lean`
(`Demography.Params.field_of_μ_eq_zero`).
-/

open Set Filter Topology

namespace SIRS

/-! ### The threshold behaviour does not depend on how the states are written -/

section Transfer

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {F : E → E} {F' : E' → E'} (φ : E ≃ₗᵢ[ℝ] E')

theorem Solves.map (hF : ∀ s, φ (F s) = F' (φ s)) {u : ℝ → E} (hu : Solves F u) :
    Solves F' fun t => φ (u t) := fun t ht => by
  rw [← hF]
  exact φ.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)

theorem Solves.map_symm (hF : ∀ s, φ (F s) = F' (φ s)) {u : ℝ → E'} (hu : Solves F' u) :
    Solves F fun t => φ.symm (u t) :=
  hu.map φ.symm fun s => φ.injective (by rw [hF, φ.apply_symm_apply, φ.apply_symm_apply])

theorem StableIn.map (hF : ∀ s, φ (F s) = F' (φ s)) {Adm : Set E} {Adm' : Set E'}
    (hA : ∀ s, s ∈ Adm ↔ φ s ∈ Adm') {e : E} (h : StableIn F Adm e) : StableIn F' Adm' (φ e) := by
  intro ε hε
  obtain ⟨η, hη, h1⟩ := h ε hε
  have hd : ∀ s, dist (φ.symm s) e = dist s (φ e) := fun s => by
    rw [← φ.dist_map, φ.apply_symm_apply]
  refine ⟨η, hη, fun u hu h0 hd0 t ht => ?_⟩
  rw [← hd]
  exact h1 _ (hu.map_symm φ hF) ((hA _).2 (by rwa [φ.apply_symm_apply])) (by rwa [hd]) t ht

/-- `ThresholdLaw` is carried over by a linear isometry that respects all its ingredients. -/
theorem ThresholdLaw.map (hF : ∀ s, φ (F s) = F' (φ s)) {Adm Inf : Set E} {Adm' Inf' : Set E'}
    (hA : ∀ s, s ∈ Adm ↔ φ s ∈ Adm') (hI : ∀ s ∈ Adm, s ∈ Inf ↔ φ s ∈ Inf') {free : E} {free' : E'}
    (hfree : φ free = free') {R0 : ENNReal} (h : ThresholdLaw F Adm Inf free R0) :
    ThresholdLaw F' Adm' Inf' free' R0 := by
  subst hfree
  obtain ⟨h1, h2, h3⟩ := h
  have hF' : ∀ s, φ.symm (F' s) = F (φ.symm s) := fun s =>
    φ.injective (by rw [hF, φ.apply_symm_apply, φ.apply_symm_apply])
  have hA' : ∀ s, s ∈ Adm' ↔ φ.symm s ∈ Adm := fun s => by rw [hA, φ.apply_symm_apply]
  have hI' : ∀ s ∈ Adm', (s ∈ Inf' ↔ φ.symm s ∈ Inf) := fun s hs => by
    rw [hI _ ((hA' s).1 hs), φ.apply_symm_apply]
  have hzero : ∀ s, F' s = 0 ↔ F (φ.symm s) = 0 := fun s => by
    rw [← hF', map_eq_zero_iff _ φ.symm.injective]
  have hlim : ∀ {u : ℝ → E'} {e : E}, Tendsto (fun t => φ.symm (u t)) atTop (𝓝 e) →
      Tendsto u atTop (𝓝 (φ e)) := fun h => by
    simpa [Function.comp_def] using (φ.continuous.tendsto _).comp h
  refine ⟨fun s hs => ?_, fun hR => ?_, fun hR => ?_⟩
  · obtain ⟨u, hu0, hu, hadm, huniq⟩ := h1 _ ((hA' s).1 hs)
    refine ⟨fun t => φ (u t), (congrArg φ hu0).trans (φ.apply_symm_apply s), hu.map φ hF,
      fun t ht => (hA _).1 (hadm t ht), fun v hv0 hv t ht => ?_⟩
    exact (φ.apply_symm_apply _).symm.trans
      (congrArg φ (huniq _ (congrArg φ.symm hv0) (hv.map_symm φ hF) t ht))
  · obtain ⟨h4, h5, h6⟩ := h2 hR
    exact ⟨fun e he hi h0 => h4 _ ((hA' e).1 he) ((hI' e he).1 hi) ((hzero e).1 h0),
      h5.map φ hF hA, fun u hu h0 => hlim (h6 _ (hu.map_symm φ hF) ((hA' _).1 h0))⟩
  · obtain ⟨h4, h5, e, he, hi, h0, huniq, hstab, hconv⟩ := h3 hR
    refine ⟨fun h => h4 ?_, fun u hu h0 h1 => hlim (h5 _ (hu.map_symm φ hF) ((hA' _).1 h0)
      fun h => h1 ((hI' _ h0).2 h)), φ e, (hA e).1 he, (hI e he).1 hi, by rw [← hF, h0, map_zero],
      fun e' he' hi' h0' => ?_, hstab.map φ hF hA, fun u hu h0 h1 =>
        hlim (hconv _ (hu.map_symm φ hF) ((hA' _).1 h0) ((hI' _ h0).1 h1))⟩
    · simpa using h.map φ.symm hF' hA'
    · rw [← huniq _ ((hA' e').1 he') ((hI' e' he').1 hi') ((hzero e').1 h0'), φ.apply_symm_apply]

end Transfer

namespace Stages

variable {ι : Type*}

/-- The model with births and deaths as a model with one stage in every city. -/
def _root_.SIRS.Demography.Params.oneStage (D : Demography.Params ι) :
    Params fun _ : ι => Fin 1 where
  W i j _ := D.W i j
  b _ _ := 1
  T _ := 0
  r := D.γ
  δ := D.δ
  μ := D.μ

/-- The states correspond: `I i 0` is `y i`. -/
def toDemography (ι : Type*) [Fintype ι] : State (fun _ : ι => Fin 1) ≃ₗᵢ[ℝ] SIRS.State ι where
  toFun s := (fun i => s.1 i 0, s.2)
  invFun s := (fun i _ => s.1 i, s.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv s := Prod.ext (funext fun i => funext fun q => by rw [Subsingleton.elim q 0]) rfl
  right_inv _ := rfl
  norm_map' s := by
    change ‖((fun i => s.1 i 0, s.2) : SIRS.State ι)‖ = ‖s‖
    rw [Prod.norm_def, Prod.norm_def]
    congr 1
    have h : ∀ i, ‖s.1 i‖ = ‖s.1 i 0‖ := fun i => by
      rw [show s.1 i = fun _ => s.1 i 0 from funext fun q => by rw [Subsingleton.elim q 0]]
      exact pi_norm_const _
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    · exact (h i).symm.le.trans (norm_le_pi_norm s.1 i)
    · rw [h i]
      exact norm_le_pi_norm (fun i => s.1 i 0) i

variable [Fintype ι] (D : Demography.Params ι)

/-- The equations are the same. -/
theorem toDemography_field (s : State fun _ : ι => Fin 1) :
    toDemography ι (D.oneStage.field s) = D.field (toDemography ι s) := by
  have hN : ∀ i, s.N i = s.1 i 0 := fun i => by simp [State.N, State.I]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change D.oneStage.dI s i 0 = D.dy (toDemography ι s) i
    have hx : s.x i = SIRS.State.x (toDemography ι s) i := by
      rw [State.x, hN]; rfl
    simp only [Params.dI, Params.newInf, Params.outRate, hx, Demography.Params.oneStage,
      Finset.univ_unique, Finset.sum_singleton, Matrix.zero_apply, zero_mul, add_zero, one_mul]
    rfl
  · change D.γ i * s.N i - (D.δ i + D.μ i) * s.2 i = _
    rw [hN]
    rfl

theorem toDemography_admissible (s : State fun _ : ι => Fin 1) :
    s ∈ admissible (fun _ : ι => Fin 1) ↔ toDemography ι s ∈ Demography.admissible ι := by
  refine forall_congr' fun i => ?_
  have hx : s.x i = SIRS.State.x (toDemography ι s) i := by
    simp only [State.x, State.N, State.I, Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [hx]
  exact and_congr_right fun _ => and_congr_left fun _ => Fin.forall_fin_one

omit [Fintype ι] in
/-- The next-generation matrices are the same. -/
theorem oneStage_nextGen : D.oneStage.nextGen = D.nextGen := by
  ext i j
  have h : D.oneStage.time j 0 0 = (D.γ j + D.μ j)⁻¹ := by
    rw [Params.time, Matrix.inv_subsingleton]
    simp [Demography.Params.oneStage, Params.outRate]
  simp only [Params.nextGen, Params.offspring, Finset.univ_unique, Finset.sum_singleton,
    Matrix.of_apply, Demography.Params.nextGen]
  change 1 * (D.oneStage.time j 0 0 * D.W i j) = _
  rw [h, one_mul, inv_mul_eq_div]

theorem oneStage_R0 [DecidableEq ι] : D.oneStage.R0 = D.R0 := by
  rw [Params.R0, oneStage_nextGen, Demography.Params.R0]

variable {D}

omit [Fintype ι] in
/-- The assumptions carry over. -/
theorem oneStage_valid (hD : D.Valid) : D.oneStage.Valid where
  W_nonneg i j _ := hD.rates.irreducible.nonneg i j
  b_nonneg _ _ := zero_le_one
  b_sum _ := by simp [Demography.Params.oneStage]
  T_nonneg _ _ _ := le_rfl
  r_pos := hD.rates.γ_pos
  δ_pos := hD.rates.δ_pos
  μ_nonneg := hD.μ_nonneg
  irreducible := by
    rw [oneStage_nextGen]
    have h : ∀ j, 0 < D.γ j + D.μ j := fun j =>
      add_pos_of_pos_of_nonneg (hD.rates.γ_pos j) (hD.μ_nonneg j)
    exact isIrreducible_of_pos_iff hD.rates.irreducible
      (fun i j => div_nonneg (hD.rates.irreducible.nonneg i j) (h j).le)
      fun i j => (div_pos_iff_of_pos_right (h j)).symm

/-- "With infection" means the same: with one stage, everybody infected can infect somebody. -/
theorem toDemography_infected (hD : D.Valid) (s : State fun _ : ι => Fin 1) :
    s ∈ D.oneStage.infected ↔ toDemography ι s ∈ Demography.infected ι := by
  constructor
  · rintro ⟨j, q, hq, -⟩
    exact ⟨j, by rwa [Subsingleton.elim q 0] at hq⟩
  · rintro ⟨j, hj⟩
    exact infected_of_stay (oneStage_valid hD) (j := j) fun q _ => by
      rw [Subsingleton.elim q 0]; exact hj

/-- **The threshold theorem with births and deaths is the case of one stage.** -/
theorem demography_of_stages (h : ThresholdTheorem) : Demography.ThresholdTheorem := by
  intro n D hD
  have h1 := h n (fun _ => 1) D.oneStage (oneStage_valid hD)
  rw [oneStage_R0] at h1
  exact h1.map (toDemography (Fin n)) (toDemography_field D) toDemography_admissible
    (fun s _ => toDemography_infected hD s) rfl

end Stages

end SIRS
