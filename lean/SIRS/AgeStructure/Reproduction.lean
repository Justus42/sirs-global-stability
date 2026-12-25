module

public import SIRS.AgeStructure.Assumptions

@[expose] public section

/-!
# The basic reproduction number of the example

The next generation operator of `rates B` maps every `φ` to a multiple of the susceptibility. The spectral
radius of such an operator is the absolute value of its one nonzero eigenvalue
(`spectralRadius_smulRight`). Here the eigenvalue is `∫ weight * firstInf` over the ages from 24 to 27, a little
more than 10.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-! ### Operators of rank one -/

section rankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectralRadius_smulRight (l : E →L[ℂ] ℂ) (v : E) (h : l v ≠ 0) :
    spectralRadius ℂ (l.smulRight v) = ‖l v‖ₑ := by
  set K : E →L[ℂ] E := l.smulRight v with hK
  have hKK : K * K = l v • K := by
    ext φ
    simp [hK, smul_smul, mul_comm]
  have hv : v ≠ 0 := by rintro rfl; simp at h
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    by_cases h0 : z = 0
    · simp [h0]
    by_cases h1 : z = l v
    · rw [h1]
    exfalso
    have h2 : z - l v ≠ 0 := sub_ne_zero.2 h1
    have e1 : (algebraMap ℂ (E →L[ℂ] E) z - K) * (z⁻¹ • (1 + (z - l v)⁻¹ • K)) = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_add, mul_one, hKK]
      match_scalars <;> field_simp
      ring
    have e2 : (z⁻¹ • (1 + (z - l v)⁻¹ • K)) * (algebraMap ℂ (E →L[ℂ] E) z - K) = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, add_mul, mul_one, hKK]
      match_scalars <;> field_simp
      ring
    exact hz ⟨⟨_, _, e1, e2⟩, rfl⟩
  · refine le_iSup₂_of_le (l v) ?_ le_rfl
    intro hu
    obtain ⟨u, hu⟩ := hu
    have h3 : (algebraMap ℂ (E →L[ℂ] E) (l v) - K) v = 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; simp [hK]
    have h4 : (↑u⁻¹ * ↑u : E →L[ℂ] E) v = v := by rw [Units.inv_mul]; rfl
    change (↑u⁻¹ : E →L[ℂ] E) ((↑u : E →L[ℂ] E) v) = v at h4
    rw [hu, h3, map_zero] at h4
    exact hv h4.symm

end rankOne

/-! ### Recovery -/

/-- The integral of the recovery rate from age `0` on. -/
noncomputable def recov (a : ℝ) : ℝ := 10 * min a 20 + 10 * max (a - 22) 0

theorem recov_continuous : Continuous recov := by unfold recov; fun_prop

theorem recov_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ recov a := by
  have := le_min h (by norm_num : (0 : ℝ) ≤ 20)
  have := le_max_right (a - 22) 0
  unfold recov; linarith

theorem recov_le {a : ℝ} (h : a ≤ 27) : recov a ≤ 250 := by
  have := min_le_right a 20
  have : max (a - 22) 0 ≤ 5 := max_le (by linarith) (by norm_num)
  unfold recov; linarith

variable {B : ℝ}

theorem γ_measurable (B : ℝ) : Measurable (rates B).γ :=
  Measurable.ite (measurableSet_Iio.union measurableSet_Ici) measurable_const measurable_const

theorem recov_deriv (B : ℝ) {a : ℝ} (h20 : a ≠ 20) (h22 : a ≠ 22) :
    HasDerivAt recov ((rates B).γ a) a := by
  simp only [rates]
  rcases h20.lt_or_gt with h | h
  · rw [ite_eq_left (Or.inl h)]
    have : HasDerivAt (fun a : ℝ => 10 * a) 10 a := by simpa using (hasDerivAt_id a).const_mul 10
    refine this.congr_of_eventuallyEq (mem_of_superset (Iio_mem_nhds h) fun x (hx : x < 20) => ?_)
    simp only [mem_ofPred_eq, recov]
    rw [min_eq_left hx.le, max_eq_right (by linarith)]; ring
  rcases h22.lt_or_gt with h' | h'
  · rw [ite_eq_right (by push Not; exact ⟨h.le, h'⟩)]
    refine (hasDerivAt_const a (200 : ℝ)).congr_of_eventuallyEq
      (mem_of_superset (Ioo_mem_nhds h h') fun x hx => ?_)
    simp only [mem_ofPred_eq, recov]
    rw [min_eq_right hx.1.le, max_eq_right (by linarith [hx.2])]; ring
  · rw [ite_eq_left (Or.inr h'.le)]
    have : HasDerivAt (fun a : ℝ => 200 + 10 * (a - 22)) 10 a := by
      simpa using (((hasDerivAt_id a).sub_const 22).const_mul 10).const_add 200
    refine this.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds h') fun x (hx : 22 < x) => ?_)
    simp only [mem_ofPred_eq, recov]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem γ_integrable (B a b : ℝ) : IntervalIntegrable (rates B).γ volume a b := by
  refine (intervalIntegrable_const (c := (10 : ℝ))).mono_fun (γ_measurable B).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [rates]; split_ifs <;> norm_num

theorem integral_γ (B a b : ℝ) : ∫ ξ in a..b, (rates B).γ ξ = recov b - recov a :=
  integral_eq_of_hasDerivAt_off_countable recov (rates B).γ
    ((countable_singleton (22 : ℝ)).insert 20) recov_continuous.continuousOn
    (fun x hx => by
      have := hx.2
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at this
      exact recov_deriv B this.1 this.2)
    (γ_integrable B a b)

/-! ### The functional -/

/-- `exp (recov)` times `φ`, integrated from age `0` on. -/
noncomputable def prim (φ : ℝ → ℂ) (σ : ℝ) : ℂ := ∫ η in Ioo 0 σ, (Real.exp (recov η) : ℂ) * φ η

/-- The infected people at the ages from 24 to 27 that come from the force of infection `φ`, weighted with
their infectivity. -/
noncomputable def functional (φ : ℝ → ℂ) : ℂ :=
  ∫ σ in (24 : ℝ)..27, ((weight σ * Real.exp (-recov σ) : ℝ) : ℂ) * prim φ σ

theorem nextGen_eq (hB : 0 < B) (φ : ℝ → ℂ) (a : ℝ) :
    (rates B).nextGen φ a = functional φ * (suscept a : ℂ) := by
  have h : EqOn (fun σ => (((rates B).β a σ * (rates B).pop σ : ℝ) : ℂ) *
      ∫ η in 0..σ, ((Real.exp (-∫ ξ in η..σ, (rates B).γ ξ) : ℝ) : ℂ) * φ η)
      (fun σ => (suscept a : ℂ) * (if 24 ≤ σ then
        ((weight σ * Real.exp (-recov σ) : ℝ) : ℂ) * prim φ σ else 0)) (uIcc 0 27) := by
    intro σ hσ
    rw [uIcc_of_le (by norm_num)] at hσ
    by_cases h : 24 ≤ σ
    · have e1 : ∫ η in 0..σ, ((Real.exp (-∫ ξ in η..σ, (rates B).γ ξ) : ℝ) : ℂ) * φ η
          = (Real.exp (-recov σ) : ℂ) * prim φ σ := by
        rw [prim, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hσ.1,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun η _ => ?_
        simp only [integral_γ]
        rw [show -(recov σ - recov η) = -recov σ + recov η by ring, Real.exp_add]
        push_cast; ring
      have e2 : (rates B).β a σ * (rates B).pop σ = suscept a * weight σ := by
        rw [β_eq, pop_eq B hσ.1 hσ.2, dens_old h, infect, ite_eq_left h, weight]
        field_simp; ring
      simp only [e1, e2, h, ite_true]
      push_cast; ring
    · have : infect B σ = 0 := ite_eq_right h
      simp [β_eq, this, h]
  have h' := intervalIntegral.integral_congr (μ := volume) h
  rw [intervalIntegral.integral_const_mul, integral_cut] at h'
  exact h'.trans (mul_comm _ _)

/-- The ages. -/
noncomputable abbrev ages : Measure ℝ := volume.restrict (Ioo 0 27)

theorem prim_integrable {φ : ℝ → ℂ} (h : Integrable φ ages) :
    IntegrableOn (fun η => (Real.exp (recov η) : ℂ) * φ η) (Ioo 0 27) := by
  refine Integrable.bdd_mul (c := Real.exp 250) h ?_ ?_
  · have := recov_continuous
    exact (by fun_prop : Continuous fun η => (Real.exp (recov η) : ℂ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (recov_le hη.2.le)

theorem prim_continuousOn {φ : ℝ → ℂ} (h : Integrable φ ages) : ContinuousOn (prim φ) (Icc 0 27) := by
  have h1 : IntegrableOn (fun η => (Real.exp (recov η) : ℂ) * φ η) (Icc 0 27) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).2 (prim_integrable h)
  refine (intervalIntegral.continuousOn_primitive h1).congr fun σ _ => ?_
  exact integral_Ioc_eq_integral_Ioo.symm

theorem prim_norm_le {φ : ℝ → ℂ} (h : Integrable φ ages) {σ : ℝ} (hσ : σ ≤ 27) :
    ‖prim φ σ‖ ≤ Real.exp 250 * ∫ η, ‖φ η‖ ∂ages := by
  have hs : Ioo 0 σ ⊆ Ioo 0 27 := Ioo_subset_Ioo_right hσ
  calc ‖prim φ σ‖ ≤ ∫ η in Ioo 0 σ, ‖(Real.exp (recov η) : ℂ) * φ η‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ η in Ioo 0 27, ‖(Real.exp (recov η) : ℂ) * φ η‖ :=
        setIntegral_mono_set (prim_integrable h).norm (ae_of_all _ fun _ => norm_nonneg _)
          (ae_of_all _ hs)
    _ ≤ ∫ η in Ioo 0 27, Real.exp 250 * ‖φ η‖ := by
        refine setIntegral_mono_on (prim_integrable h).norm (h.norm.const_mul _) measurableSet_Ioo
          fun η hη => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (recov_le hη.2.le)) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

theorem prim_congr {φ ψ : ℝ → ℂ} (h : φ =ᵐ[ages] ψ) {σ : ℝ} (hσ : σ ≤ 27) : prim φ σ = prim ψ σ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hσ) h] with η hη
  rw [hη]

theorem functional_congr {φ ψ : ℝ → ℂ} (h : φ =ᵐ[ages] ψ) : functional φ = functional ψ :=
  intervalIntegral.integral_congr fun σ hσ => by
    rw [uIcc_of_le (by norm_num)] at hσ
    simp only [prim_congr h hσ.2]

theorem functional_integrable {φ : ℝ → ℂ} (h : Integrable φ ages) :
    IntervalIntegrable (fun σ => ((weight σ * Real.exp (-recov σ) : ℝ) : ℂ) * prim φ σ) volume 24 27 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num)]
  have h1 := weight_continuous
  have h2 := recov_continuous
  exact (by fun_prop : Continuous fun σ => ((weight σ * Real.exp (-recov σ) : ℝ) : ℂ)).continuousOn.mul
    ((prim_continuousOn h).mono (Icc_subset_Icc_left (by norm_num)))

theorem functional_add {φ ψ : ℝ → ℂ} (h : Integrable φ ages) (h' : Integrable ψ ages) :
    functional (φ + ψ) = functional φ + functional ψ := by
  rw [functional, functional, functional,
    ← intervalIntegral.integral_add (functional_integrable h) (functional_integrable h')]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le (by norm_num)] at hσ
  have hs : Ioo 0 σ ⊆ Ioo 0 27 := Ioo_subset_Ioo_right hσ.2
  have : prim (φ + ψ) σ = prim φ σ + prim ψ σ := by
    rw [prim, prim, prim, ← integral_add ((prim_integrable h).mono_set hs)
      ((prim_integrable h').mono_set hs)]
    simp only [Pi.add_apply, mul_add]
  simp only [this, mul_add]

theorem functional_smul (c : ℂ) (φ : ℝ → ℂ) : functional (c • φ) = c * functional φ := by
  rw [functional, functional, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  have : prim (c • φ) σ = c * prim φ σ := by
    rw [prim, prim, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [this]; ring

theorem functional_norm_le {φ : ℝ → ℂ} (h : Integrable φ ages) :
    ‖functional φ‖ ≤ 100 * Real.exp 250 * ∫ η, ‖φ η‖ ∂ages := by
  have h1 : ‖functional φ‖ ≤ ∫ σ in (24 : ℝ)..27, weight σ * (Real.exp 250 * ∫ η, ‖φ η‖ ∂ages) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun σ hσ => ?_)
      ((weight_continuous.mul continuous_const).intervalIntegrable _ _)
    have hw := weight_nonneg hσ.2
    have he : Real.exp (-recov σ) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (recov_nonneg (by linarith [hσ.1])))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hw (Real.exp_pos _).le)]
    exact mul_le_mul (mul_le_of_le_one_right hw he) (prim_norm_le h hσ.2) (norm_nonneg _) hw
  rw [intervalIntegral.integral_mul_const, integral_weight] at h1
  linarith

/-- The functional on the integrable functions. -/
noncomputable def functionalL : Lp ℂ 1 ages →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => functional φ
      map_add' := fun φ ψ => by
        rw [functional_congr (Lp.coeFn_add φ ψ),
          functional_add (L1.integrable_coeFn φ) (L1.integrable_coeFn ψ)]
      map_smul' := fun c φ => by
        rw [functional_congr (Lp.coeFn_smul c φ), functional_smul]; rfl }
    (100 * Real.exp 250) fun φ => by
      rw [L1.norm_eq_integral_norm]
      exact functional_norm_le (L1.integrable_coeFn φ)

theorem functionalL_apply (φ : Lp ℂ 1 ages) : functionalL φ = functional φ := rfl

/-! ### The eigenvalue -/

/-- The infected of the cohort per unit of pressure, for a very small pressure. -/
noncomputable def firstInf : ℝ → ℝ :=
  glue (fun a => (1 - Real.exp (-(10 * (a - 0)))) / 10)
    (fun a => (1 - Real.exp (-200)) / 10 + 2000 * (a - 20))
    (fun a => (1 - Real.exp (-200)) / 10 + 2000 + (a - 21))
    (fun a => 1 / 10 + (2001 - Real.exp (-200) / 10) * Real.exp (-(10 * (a - 22))))

theorem firstInf_continuous : Continuous firstInf := by
  refine glue_continuous (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num; ring

theorem firstInf_deriv (B : ℝ) {a : ℝ} (h20 : a ≠ 20) (h21 : a ≠ 21) (h22 : a ≠ 22) :
    HasDerivAt firstInf (suscept a - (rates B).γ a * firstInf a) a := by
  simp only [rates, suscept]
  rcases h20.lt_or_gt with h | h
  · rw [firstInf]
    refine glue_deriv_one h ?_
    convert ((hasDerivAt_const a (1 : ℝ)).sub (exp_deriv 10 0 a)).div_const 10 using 1
    simp only [glue_one h, h, h.not_ge, false_and, ite_false, true_or, ite_true]; ring
  rcases h21.lt_or_gt with h' | h'
  · rw [firstInf]
    refine glue_deriv_two h h' ?_
    have h1 : HasDerivAt (fun a : ℝ => (1 - Real.exp (-200)) / 10 + 2000 * (a - 20)) (2000 * 1) a :=
      (((hasDerivAt_id a).sub_const 20).const_mul 2000).const_add _
    refine h1.congr_deriv ?_
    rw [ite_eq_left ⟨h.le, h'⟩, ite_eq_right (by push Not; exact ⟨h.le, by linarith⟩)]; ring
  rcases h22.lt_or_gt with h'' | h''
  · rw [firstInf]
    refine glue_deriv_three h' h'' ?_
    have h1 : HasDerivAt (fun a : ℝ => (1 - Real.exp (-200)) / 10 + 2000 + (a - 21)) 1 a :=
      ((hasDerivAt_id a).sub_const 21).const_add _
    refine h1.congr_deriv ?_
    rw [ite_eq_right (fun hx => h'.not_gt hx.2), ite_eq_right (by push Not; exact ⟨h.le, h''⟩)]; ring
  · rw [firstInf]
    refine glue_deriv_four h'' ?_
    convert ((exp_deriv 10 22 a).const_mul (2001 - Real.exp (-200) / 10)).const_add (1 / 10) using 1
    simp only [glue_four h''.le, h'.not_gt, and_false, ite_false, h''.le, or_true, ite_true]; ring

theorem prim_suscept {σ : ℝ} (h0 : 0 ≤ σ) :
    prim (fun a => (suscept a : ℂ)) σ = ((Real.exp (recov σ) * firstInf σ : ℝ) : ℂ) := by
  have hi : IntervalIntegrable (fun η => Real.exp (recov η) * suscept η) volume 0 σ := by
    have h1 : IntervalIntegrable suscept volume 0 σ :=
      (intervalIntegrable_const (c := (2000 : ℝ))).mono_fun suscept_measurable.aestronglyMeasurable
        (ae_of_all _ fun x => by
          have h2 := suscept_mem x
          change ‖suscept x‖ ≤ ‖(2000 : ℝ)‖
          rw [Real.norm_of_nonneg h2.1, Real.norm_of_nonneg (by norm_num)]; exact h2.2)
    exact h1.continuousOn_mul (Real.continuous_exp.comp recov_continuous).continuousOn
  have h := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun η => Real.exp (recov η) * firstInf η) (fun η => Real.exp (recov η) * suscept η) h0
    (((countable_singleton (22 : ℝ)).insert 21).insert 20)
    ((Real.continuous_exp.comp recov_continuous).mul firstInf_continuous).continuousOn
    (fun x hx => by
      have h3 := hx.2
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h3
      refine ((recov_deriv 1 h3.1 h3.2.2).exp.mul (firstInf_deriv 1 h3.1 h3.2.1 h3.2.2)).congr_deriv ?_
      ring) hi
  have hz : firstInf 0 = 0 := by rw [firstInf, glue_one (by norm_num)]; simp
  rw [hz, mul_zero, sub_zero, intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo] at h
  rw [prim, ← h]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  exact (Complex.ofReal_mul _ _).symm

/-- The basic reproduction number of the example. -/
noncomputable def r0 : ℝ := ∫ σ in (24 : ℝ)..27, weight σ * firstInf σ

theorem functional_suscept : functional (fun a => (suscept a : ℂ)) = (r0 : ℂ) := by
  rw [functional, r0, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le (by norm_num)] at hσ
  simp only [prim_suscept (show 0 ≤ σ by linarith [hσ.1])]
  rw [← Complex.ofReal_mul]
  congr 1
  have : Real.exp (-recov σ) * Real.exp (recov σ) = 1 := by rw [← Real.exp_add]; simp
  linear_combination weight σ * firstInf σ * this

theorem lt_r0 : 10 < r0 := by
  have hc : (10 : ℝ) < 100 * (1 / 10 + Real.exp (-50)) := by linarith [Real.exp_pos (-50)]
  refine hc.trans_le ?_
  rw [r0, ← integral_weight, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((weight_continuous.mul continuous_const).intervalIntegrable _ _)
    ((weight_continuous.mul firstInf_continuous).intervalIntegrable _ _) fun σ hσ =>
      mul_le_mul_of_nonneg_left ?_ (weight_nonneg hσ.2)
  rw [firstInf, glue_four (by linarith [hσ.1])]
  have h1 : Real.exp (-50) ≤ Real.exp (-(10 * (σ - 22))) := Real.exp_le_exp.2 (by linarith [hσ.2])
  have h2 : Real.exp (-200) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h3 : 1 * Real.exp (-(10 * (σ - 22))) ≤ (2001 - Real.exp (-200) / 10) * Real.exp (-(10 * (σ - 22))) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

theorem r0_lt : r0 < 10.001 := by
  have hc : (100 : ℝ) * (1 / 10 + 2001 * 0.368 ^ 20) < 10.001 := by norm_num
  refine lt_of_le_of_lt ?_ hc
  rw [r0, ← integral_weight, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((weight_continuous.mul firstInf_continuous).intervalIntegrable _ _)
    ((weight_continuous.mul continuous_const).intervalIntegrable _ _) fun σ hσ =>
      mul_le_mul_of_nonneg_left ?_ (weight_nonneg hσ.2)
  rw [firstInf, glue_four (by linarith [hσ.1])]
  have h1 : Real.exp (-(10 * (σ - 22))) ≤ 0.368 ^ 20 := by
    have h2 : Real.exp (-1) ≤ 0.368 := by have := Real.exp_neg_one_lt_d9; norm_num at this ⊢; linarith
    calc Real.exp (-(10 * (σ - 22))) ≤ Real.exp ((20 : ℕ) * (-1)) :=
          Real.exp_le_exp.2 (by push_cast; linarith [hσ.1])
      _ = Real.exp (-1) ^ 20 := Real.exp_natCast_mul _ _
      _ ≤ 0.368 ^ 20 := pow_le_pow_left₀ (Real.exp_pos _).le h2 20
  have h3 := Real.exp_pos (-200)
  have h4 := mul_le_mul (show 2001 - Real.exp (-200) / 10 ≤ 2001 by linarith) h1 (Real.exp_pos _).le
    (by norm_num)
  linarith

/-! ### The spectral radius -/

theorem suscept_memLp : MemLp (fun a => (suscept a : ℂ)) 1 ages := by
  refine MemLp.of_bound (Complex.measurable_ofReal.comp suscept_measurable).aestronglyMeasurable 2000
    (ae_of_all _ fun a => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (suscept_mem a).1]
  exact (suscept_mem a).2

theorem exists_operator (hB : 0 < B) : ∃ K : Lp ℂ 1 ages →L[ℂ] Lp ℂ 1 ages,
    (∀ φ : Lp ℂ 1 ages, K φ =ᵐ[ages] (rates B).nextGen φ) ∧
    spectralRadius ℂ K = ENNReal.ofReal r0 := by
  have h10 := lt_r0
  have hv : functionalL suscept_memLp.toLp = (r0 : ℂ) := by
    rw [functionalL_apply, functional_congr suscept_memLp.coeFn_toLp, functional_suscept]
  refine ⟨functionalL.smulRight suscept_memLp.toLp, fun φ => ?_, ?_⟩
  · have h1 : (functionalL.smulRight suscept_memLp.toLp) φ
        = functional φ • suscept_memLp.toLp := rfl
    rw [h1]
    filter_upwards [Lp.coeFn_smul (functional φ) suscept_memLp.toLp, suscept_memLp.coeFn_toLp]
      with a h2 h3
    rw [h2, Pi.smul_apply, h3, nextGen_eq hB, smul_eq_mul]
  · have h2 : functionalL suscept_memLp.toLp ≠ 0 := by
      rw [hv]; exact_mod_cast (by linarith : r0 ≠ 0)
    refine (spectralRadius_smulRight functionalL suscept_memLp.toLp h2).trans ?_
    rw [hv, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem hasR0 (hB : 0 < B) : (rates B).HasR0 r0 :=
  ⟨by linarith [lt_r0], exists_operator hB⟩

end SIRS.AgeStructure
