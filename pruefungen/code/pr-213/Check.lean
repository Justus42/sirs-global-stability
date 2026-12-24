module

public import SIRS.TwoVariants.Statement
public import SIRS.Threshold.Main

/-! Reader's checks of `TwoVariants/Statement.lean`. Not part of the development. -/

open Set Filter Topology Matrix

namespace SIRS.TwoVariants.Check

/-! ### 1. The numbers and the equations, written out by hand -/

theorem x_coexistence : coexistence.x 0 = 1/6 ∧ coexistence.x 1 = 1/6 ∧ coexistence.x 2 = 1/3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [coexistence, State.x, State.u, State.v, State.p, State.q, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem isCoexistence : threeCities.IsCoexistence coexistence where
  admissible i := by
    fin_cases i <;>
      norm_num [coexistence, State.x, State.u, State.v, State.p, State.q, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  u_ne_zero h := by have := congrFun h 0; norm_num [coexistence, State.u] at this
  v_ne_zero h := by have := congrFun h 0; norm_num [coexistence, State.v] at this
  stationary := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (funext fun i => ?_))) <;> fin_cases i <;>
      norm_num [threeCities, Params.field, Params.du, Params.dv, Params.dp, Params.dq, Fin.sum_univ_three,
        coexistence, State.x, State.u, State.v, State.p, State.q, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem equations (s : State (Fin 3)) :
    threeCities.du s 0 = s.x 0 * (3 * s.u 0 + 1 * s.u 1 + 1 * s.u 2) - s.u 0 ∧
    threeCities.du s 1 = s.x 1 * (2 * s.u 1 + 4 * s.u 2) - s.u 1 ∧
    threeCities.du s 2 = s.x 2 * (3 * s.u 0 + 1 * s.u 2) - s.u 2 ∧
    threeCities.dv s 0 = s.x 0 * (2 * s.v 0 + 6 * s.v 1) - s.v 0 ∧
    threeCities.dv s 1 = s.x 1 * (5 * s.v 1 + 2 * s.v 2) - s.v 1 ∧
    threeCities.dv s 2 = s.x 2 * (1 * s.v 0) - s.v 2 ∧
    ∀ i, threeCities.dp s i = s.u i - s.p i / 100 ∧ threeCities.dq s i = s.v i - s.q i / 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ⟨?_, ?_⟩⟩ <;>
    simp [threeCities, Params.du, Params.dv, Params.dp, Params.dq, Fin.sum_univ_three] <;> ring

/-! ### 2. The existing threshold theorem covers both variants alone -/

theorem irred {A : Matrix (Fin 3) (Fin 3) ℝ} (h0 : ∀ i j, 0 ≤ A i j)
    (h01 : 0 < A 0 1) (h12 : 0 < A 1 2) (h20 : 0 < A 2 0) : A.IsIrreducible := by
  refine ⟨h0, ?_⟩
  let _ := Matrix.toQuiver A
  have e01 : (0 : Fin 3) ⟶ 1 := ⟨h01⟩
  have e12 : (1 : Fin 3) ⟶ 2 := ⟨h12⟩
  have e20 : (2 : Fin 3) ⟶ 0 := ⟨h20⟩
  have p01 := e01.toPath
  have p12 := e12.toPath
  have p20 := e20.toPath
  have key : ∀ i j : Fin 3, Nonempty (Quiver.Path i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨.nil⟩
    · exact ⟨p01⟩
    · exact ⟨p01.comp p12⟩
    · exact ⟨p12.comp p20⟩
    · exact ⟨.nil⟩
    · exact ⟨p12⟩
    · exact ⟨p20⟩
    · exact ⟨p20.comp p01⟩
    · exact ⟨.nil⟩
  intro i j
  have loop : ∃ c : Quiver.Path i i, 0 < c.length := by
    fin_cases i
    · exact ⟨(e01.toPath.comp e12.toPath).comp e20.toPath, by simp⟩
    · exact ⟨(e12.toPath.comp e20.toPath).comp e01.toPath, by simp⟩
    · exact ⟨(e20.toPath.comp e01.toPath).comp e12.toPath, by simp⟩
  obtain ⟨c, hc⟩ := loop
  obtain ⟨q⟩ := key i j
  exact ⟨c.comp q, by rw [Quiver.Path.length_comp]; omega⟩

theorem valid₁ : threeCities.single₁.Valid where
  irreducible := irred (fun i j => by fin_cases i <;> fin_cases j <;> simp [threeCities, Params.single₁])
    (by simp [threeCities, Params.single₁]) (by simp [threeCities, Params.single₁]) (by simp [threeCities, Params.single₁])
  γ_pos i := by simp [threeCities, Params.single₁]
  δ_pos i := by simp [threeCities, Params.single₁]

theorem valid₂ : threeCities.single₂.Valid where
  irreducible := irred (fun i j => by fin_cases i <;> fin_cases j <;> simp [threeCities, Params.single₂])
    (by simp [threeCities, Params.single₂]) (by simp [threeCities, Params.single₂]) (by simp [threeCities, Params.single₂])
  γ_pos i := by simp [threeCities, Params.single₂]
  δ_pos i := by simp [threeCities, Params.single₂]

/-- A real root `r > 1` of `det (r - A)` gives `1 < R0` if all recovery rates are `1`. -/
theorem one_lt_R0 {P : SIRS.Params (Fin 3)} (hγ : P.γ = fun _ => 1) {r : ℝ} (hr : 1 < r)
    (h : (Matrix.scalar (Fin 3) r - P.W).det = 0) : 1 < P.R0 := by
  have hD : Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W = P.W := by simp [hγ]
  have hmem : (r : ℂ) ∈ spectrum ℂ (P.W.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have : algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) (r : ℂ) - P.W.map (algebraMap ℝ ℂ)
        = (Matrix.scalar (Fin 3) r - P.W).map (algebraMap ℝ ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  have hle : ‖(r : ℂ)‖ₑ ≤ P.R0 := by
    rw [SIRS.Params.R0, hD, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) (r : ℂ) hmem
  refine lt_of_lt_of_le ?_ hle
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hr

theorem root {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ r, a ≤ r ∧ f r = 0 := by
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨r, hr.1, h⟩

theorem R0₁ : 1 < threeCities.single₁.R0 := by
  obtain ⟨r, hr, h⟩ := root (f := fun r => (r-3)*((r-2)*(r-1)) - 1*(4*3) - 3*(r-2)) (by fun_prop)
    (a := 4) (b := 6) (by norm_num) (by norm_num) (by norm_num)
  refine one_lt_R0 rfl (by linarith : (1:ℝ) < r) ?_
  rw [Matrix.det_fin_three]
  simp [threeCities, Params.single₁]
  linarith

theorem R0₂ : 1 < threeCities.single₂.R0 := by
  obtain ⟨r, hr, h⟩ := root (f := fun r => (r-2)*((r-5)*r) - 6*(2*1)) (by fun_prop)
    (a := 5) (b := 6) (by norm_num) (by norm_num) (by norm_num)
  refine one_lt_R0 rfl (by linarith : (1:ℝ) < r) ?_
  rw [Matrix.det_fin_three]
  simp [threeCities, Params.single₂]
  linarith

/-- The one-variant theorem on `main`, applied to both variants. -/
theorem alone₁ : ∃ e, threeCities.single₁.IsEndemic e ∧ (∀ e', threeCities.single₁.IsEndemic e' → e' = e) ∧
    LyapunovStable threeCities.single₁ e ∧ ∀ u : ℝ → SIRS.State (Fin 3), threeCities.single₁.IsSolution u →
      (u 0).Admissible → (u 0).y ≠ 0 → Tendsto u atTop (𝓝 e) :=
  ((SIRS.thresholdTheorem 3 threeCities.single₁ valid₁).2.2 R0₁).2.2

theorem alone₂ : ∃ e, threeCities.single₂.IsEndemic e ∧ (∀ e', threeCities.single₂.IsEndemic e' → e' = e) ∧
    LyapunovStable threeCities.single₂ e ∧ ∀ u : ℝ → SIRS.State (Fin 3), threeCities.single₂.IsSolution u →
      (u 0).Admissible → (u 0).y ≠ 0 → Tendsto u atTop (𝓝 e) :=
  ((SIRS.thresholdTheorem 3 threeCities.single₂ valid₂).2.2 R0₂).2.2

/-- Without variant 2, `(u, p + q)` solves the one-variant model, if immunity after both variants is
lost at the same rate. -/
theorem reduction {ι : Type*} [Fintype ι] {P : Params ι} (hδ : P.δ₁ = P.δ₂) {s : ℝ → State ι}
    (hs : Solves P.field s) (hv : ∀ t, 0 ≤ t → (s t).v = 0) :
    P.single₁.IsSolution fun t => ((s t).u, (s t).p + (s t).q) := by
  intro t ht
  have h := hs t ht
  let E := ι → ℝ
  let L : State ι →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E (E × E × E)).prod
      (((ContinuousLinearMap.fst ℝ E E).comp ((ContinuousLinearMap.snd ℝ E (E × E)).comp
          (ContinuousLinearMap.snd ℝ E (E × E × E))))
        + ((ContinuousLinearMap.snd ℝ E E).comp ((ContinuousLinearMap.snd ℝ E (E × E)).comp
          (ContinuousLinearMap.snd ℝ E (E × E × E)))))
  have hv' : ∀ i, (s t).v i = 0 := fun i => congrFun (hv t ht) i
  have key : P.single₁.field ((s t).u, (s t).p + (s t).q)
      = (P.du (s t), P.dp (s t) + P.dq (s t)) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [SIRS.Params.field, SIRS.Params.dy, SIRS.State.x, SIRS.State.y, SIRS.State.z, Params.single₁,
        Params.du, State.x, hv', Pi.add_apply]
      ring
    · simp only [SIRS.Params.field, SIRS.Params.dz, SIRS.State.y, SIRS.State.z, Params.single₁,
        Params.dp, Params.dq, hv', Pi.add_apply, hδ]
      ring
  rw [key]
  exact L.hasFDerivAt.comp_hasDerivWithinAt t h

/-! ### 3. `Invades₂` is not vacuous -/

/-- If arbitrarily close to `e` there are admissible solutions with variant 2 that stay close for ever,
then variant 2 cannot invade `e`. So the definition does exclude something. -/
theorem not_invades₂ {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}
    (h : ∀ ε > 0, ∃ s : ℝ → State ι, Solves P.field s ∧ (∀ t, 0 ≤ t → s t ∈ admissible ι) ∧ (s 0).v ≠ 0 ∧
      ∀ t, 0 ≤ t → dist (s t) e < ε) : ¬ P.Invades₂ e := by
  rintro ⟨w, hw, k, hk, ε, hε, H⟩
  obtain ⟨s, hs, hadm, hv, hd⟩ := h ε hε
  have hbound : ∀ t, 0 ≤ t → ∑ i, w i * (s t).v i ≤ ∑ i, w i := by
    intro t ht
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := hadm t ht i
    have : (s t).v i ≤ 1 := by simp only [State.x] at h1; linarith
    nlinarith [hw i]
  have hpos : 0 < ∑ i, w i * (s 0).v i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have h0 := fun i => (hadm 0 le_rfl i).2.2.1
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (h0 i))
      ⟨i, Finset.mem_univ i, mul_pos (hw i) ((h0 i).lt_of_ne' hi)⟩
  have hlim : Tendsto (fun T => Real.exp (k * T) * ∑ i, w i * (s 0).v i) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)).atTop_mul_const hpos
  obtain ⟨T, hT, h0T⟩ := ((hlim.eventually_gt_atTop (∑ i, w i)).and (eventually_ge_atTop 0)).exists
  exact absurd ((H s hs (hadm 0 le_rfl) T h0T fun t ht => hd t ht.1).trans (hbound T h0T)) (not_le.2 hT)

end SIRS.TwoVariants.Check

#print axioms SIRS.TwoVariants.Check.isCoexistence
#print axioms SIRS.TwoVariants.Check.equations
#print axioms SIRS.TwoVariants.Check.alone₁
#print axioms SIRS.TwoVariants.Check.alone₂
#print axioms SIRS.TwoVariants.Check.reduction
#print axioms SIRS.TwoVariants.Check.not_invades₂
