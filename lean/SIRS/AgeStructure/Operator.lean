module

public import SIRS.AgeStructure.Reproduction
public import SIRS.AgeStructure.Balance

@[expose] public section

/-!
# The next generation operator with separable mixing

For a weight `H` and a recovery rate `g`, the functional `Operator.functional φ` is the number
`∫ H σ * (∫ η in 0..σ, exp (-∫ g from η to σ) * φ η) dσ`. It is bounded on the integrable functions, and its
value at the susceptibility `b` is the threshold `∫ H * A` of `Balance`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure.Operator

/-- The integral of the recovery rate. -/
noncomputable def rec (g : ℝ → ℝ) (a : ℝ) : ℝ := ∫ t in 0..a, g t

/-- `exp (rec g)` times `φ`, integrated from age `0` on. -/
noncomputable def prim (g : ℝ → ℝ) (φ : ℝ → ℂ) (σ : ℝ) : ℂ :=
  ∫ η in Ioo 0 σ, (Real.exp (rec g η) : ℂ) * φ η

/-- The functional. -/
noncomputable def functional (T : ℝ) (g H : ℝ → ℝ) (φ : ℝ → ℂ) : ℂ :=
  ∫ σ in 0..T, (H σ : ℂ) * ((Real.exp (-rec g σ) : ℂ) * prim g φ σ)

variable {C T : ℝ} {g H : ℝ → ℝ}

theorem rec_continuous (hg : Rate C g) : Continuous (rec g) :=
  intervalIntegral.continuous_primitive hg.intervalIntegrable 0

theorem rec_nonneg (hg : Rate C g) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ rec g a :=
  intervalIntegral.integral_nonneg ha fun t _ => hg.nonneg t

theorem rec_le (hg : Rate C g) {a : ℝ} (ha : a ∈ Icc 0 T) : rec g a ≤ C * T := by
  have h1 := intervalIntegral.integral_mono_on ha.1 (hg.intervalIntegrable 0 a)
    (intervalIntegrable_const (c := C)) fun t _ => hg.le t
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left ha.2 ((hg.nonneg 0).trans (hg.le 0)))

theorem prim_integrable (hg : Rate C g) {φ : ℝ → ℂ} (h : Integrable φ (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun η => (Real.exp (rec g η) : ℂ) * φ η) (Ioo 0 T) := by
  refine Integrable.bdd_mul (c := Real.exp (C * T)) h ?_ ?_
  · have := rec_continuous hg
    exact (by fun_prop : Continuous fun η => (Real.exp (rec g η) : ℂ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (rec_le hg (Ioo_subset_Icc_self hη))

theorem prim_continuousOn (hg : Rate C g) {φ : ℝ → ℂ} (h : Integrable φ (volume.restrict (Ioo 0 T))) :
    ContinuousOn (prim g φ) (Icc 0 T) := by
  have h1 : IntegrableOn (fun η => (Real.exp (rec g η) : ℂ) * φ η) (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).2 (prim_integrable hg h)
  refine (intervalIntegral.continuousOn_primitive h1).congr fun σ _ => ?_
  exact integral_Ioc_eq_integral_Ioo.symm

theorem prim_norm_le (hg : Rate C g) {φ : ℝ → ℂ} (h : Integrable φ (volume.restrict (Ioo 0 T))) {σ : ℝ}
    (hσ : σ ≤ T) : ‖prim g φ σ‖ ≤ Real.exp (C * T) * ∫ η in Ioo 0 T, ‖φ η‖ := by
  have hs : Ioo 0 σ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hσ
  calc ‖prim g φ σ‖ ≤ ∫ η in Ioo 0 σ, ‖(Real.exp (rec g η) : ℂ) * φ η‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ η in Ioo 0 T, ‖(Real.exp (rec g η) : ℂ) * φ η‖ :=
        setIntegral_mono_set (prim_integrable hg h).norm (ae_of_all _ fun _ => norm_nonneg _)
          (ae_of_all _ hs)
    _ ≤ ∫ η in Ioo 0 T, Real.exp (C * T) * ‖φ η‖ := by
        refine setIntegral_mono_on (prim_integrable hg h).norm (h.norm.const_mul _) measurableSet_Ioo
          fun η hη => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (rec_le hg (Ioo_subset_Icc_self hη)))
          (norm_nonneg _)
    _ = _ := integral_const_mul _ _

theorem prim_congr {φ ψ : ℝ → ℂ} (h : φ =ᵐ[volume.restrict (Ioo 0 T)] ψ) {σ : ℝ} (hσ : σ ≤ T) :
    prim g φ σ = prim g ψ σ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hσ) h] with η hη
  rw [hη]

theorem functional_congr (hT : 0 ≤ T) {φ ψ : ℝ → ℂ} (h : φ =ᵐ[volume.restrict (Ioo 0 T)] ψ) :
    functional T g H φ = functional T g H ψ :=
  intervalIntegral.integral_congr fun σ hσ => by
    rw [uIcc_of_le hT] at hσ
    simp only [prim_congr h hσ.2]

theorem functional_integrable (hT : 0 ≤ T) (hg : Rate C g) (hH : IntervalIntegrable H volume 0 T)
    {φ : ℝ → ℂ} (h : Integrable φ (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable (fun σ => (H σ : ℂ) * ((Real.exp (-rec g σ) : ℂ) * prim g φ σ)) volume 0 T := by
  refine IntervalIntegrable.mul_continuousOn (f := fun σ => (H σ : ℂ)) ⟨hH.1.ofReal, hH.2.ofReal⟩ ?_
  rw [uIcc_of_le hT]
  have := rec_continuous hg
  exact (by fun_prop : Continuous fun σ => (Real.exp (-rec g σ) : ℂ)).continuousOn.mul
    (prim_continuousOn hg h)

theorem functional_add (hT : 0 ≤ T) (hg : Rate C g) (hH : IntervalIntegrable H volume 0 T) {φ ψ : ℝ → ℂ}
    (h : Integrable φ (volume.restrict (Ioo 0 T))) (h' : Integrable ψ (volume.restrict (Ioo 0 T))) :
    functional T g H (φ + ψ) = functional T g H φ + functional T g H ψ := by
  rw [functional, functional, functional, ← intervalIntegral.integral_add
    (functional_integrable hT hg hH h) (functional_integrable hT hg hH h')]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le hT] at hσ
  have hs : Ioo 0 σ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hσ.2
  have : prim g (φ + ψ) σ = prim g φ σ + prim g ψ σ := by
    rw [prim, prim, prim, ← integral_add ((prim_integrable hg h).mono_set hs)
      ((prim_integrable hg h').mono_set hs)]
    simp only [Pi.add_apply, mul_add]
  simp only [this, mul_add]

theorem functional_smul (c : ℂ) (φ : ℝ → ℂ) : functional T g H (c • φ) = c * functional T g H φ := by
  rw [functional, functional, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  have : prim g (c • φ) σ = c * prim g φ σ := by
    rw [prim, prim, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [this]; ring

theorem functional_norm_le (hT : 0 ≤ T) (hg : Rate C g) (hH : IntervalIntegrable H volume 0 T)
    {φ : ℝ → ℂ} (h : Integrable φ (volume.restrict (Ioo 0 T))) :
    ‖functional T g H φ‖ ≤ (∫ σ in 0..T, |H σ|) * Real.exp (C * T) * ∫ η in Ioo 0 T, ‖φ η‖ := by
  have h1 : ‖functional T g H φ‖
      ≤ ∫ σ in 0..T, |H σ| * (Real.exp (C * T) * ∫ η in Ioo 0 T, ‖φ η‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun σ hσ => ?_)
      (hH.abs.mul_const _)
    have he : Real.exp (-rec g σ) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (rec_nonneg hg hσ.1.le))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) he).trans
      (prim_norm_le hg h hσ.2)) (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const] at h1
  linarith

/-- The functional on the integrable functions. -/
noncomputable def functionalL (hT : 0 ≤ T) (hg : Rate C g) (hH : IntervalIntegrable H volume 0 T) :
    Lp ℂ 1 (volume.restrict (Ioo 0 T)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => functional T g H φ
      map_add' := fun φ ψ => by
        rw [functional_congr hT (Lp.coeFn_add φ ψ),
          functional_add hT hg hH (L1.integrable_coeFn φ) (L1.integrable_coeFn ψ)]
      map_smul' := fun c φ => by
        rw [functional_congr hT (Lp.coeFn_smul c φ), functional_smul]; rfl }
    ((∫ σ in 0..T, |H σ|) * Real.exp (C * T)) fun φ => by
      rw [L1.norm_eq_integral_norm]
      exact functional_norm_le hT hg hH (L1.integrable_coeFn φ)

/-- The value at the susceptibility is the threshold. -/
theorem functional_first (hT : 0 ≤ T) (hg : Rate C g) {w b A y : ℝ → ℝ} (hA : Sys g w (fun _ => 0) b T A y) :
    functional T g H (fun a => (b a : ℂ)) = ((∫ σ in 0..T, H σ * A σ : ℝ) : ℂ) := by
  rw [functional, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le hT] at hσ
  have h1 : AEDeriv (fun t => Real.exp (rec g t) * A t) (fun t => Real.exp (rec g t) * b t) 0 σ :=
    ((((AEDeriv.integral (hg.intervalIntegrable 0 σ) hσ.1).exp hσ.1).mul
      (hA.dx.mono le_rfl hσ.1 hσ.2))).congr_deriv fun t => by simp only [rec]; ring
  have h2 := h1.integral_eq hσ.1
  rw [hA.x_zero, mul_zero, sub_zero, intervalIntegral.integral_of_le hσ.1,
    integral_Ioc_eq_integral_Ioo] at h2
  have h3 : prim g (fun a => (b a : ℂ)) σ = ((Real.exp (rec g σ) * A σ : ℝ) : ℂ) := by
    rw [prim, ← h2]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
    exact integral_congr_ae (ae_of_all _ fun η => (Complex.ofReal_mul _ _).symm)
  have h4 : Real.exp (-rec g σ) * (Real.exp (rec g σ) * A σ) = A σ := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  simp only [h3]
  rw [← Complex.ofReal_mul, h4, ← Complex.ofReal_mul]

end SIRS.AgeStructure.Operator
