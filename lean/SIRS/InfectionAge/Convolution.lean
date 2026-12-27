module

public import Mathlib

@[expose] public section

/-!
# Convolutions with the infectivity

`g` is an integrable function that vanishes at negative times, `J` a number of infections per unit of time.

* `conv_eq`: the integral over the past as an integral over all times.
* `integral_past`: exchange of two integrals, for the storage function `W` of
  `verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md`.
* `uniformContinuous_conv`: the convolution of an integrable and a bounded function is uniformly continuous.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

/-- The integral over the past from time `a` on, written as an integral over all times. -/
theorem conv_eq {g : ℝ → ℝ} (h0 : ∀ u < 0, g u = 0) (J : ℝ → ℝ) {a t : ℝ} (hat : a ≤ t) :
    ∫ s in a..t, g (t - s) * J s = ∫ s, g (t - s) * (Ioi a).indicator J s := by
  rw [intervalIntegral.integral_of_le hat, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  by_cases h1 : a < s
  · by_cases h2 : s ≤ t
    · simp [indicator, h1, h2]
    · simp [indicator, h1, h2, h0 (t - s) (by linarith)]
  · simp [indicator, h1]

theorem integral_past {g J : ℝ → ℝ} (hg : Integrable g) (h0 : ∀ u < 0, g u = 0) {a t : ℝ} (hat : a ≤ t)
    (hJ : IntervalIntegrable J volume a t) :
    IntervalIntegrable (fun s => ∫ q in a..s, g (s - q) * J q) volume a t ∧
    ∫ s in a..t, ∫ q in a..s, g (s - q) * J q = ∫ q in a..t, (∫ u in 0..t - q, g u) * J q := by
  set J' := (Ioc a t).indicator J with hJ'
  have hJi : Integrable J' := by
    rw [hJ', integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hJ
  have H : Integrable (fun p : ℝ × ℝ => J' p.2 * g (p.1 - p.2)) ((volume.restrict (Ioc a t)).prod volume) := by
    have h1 := hJi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
    have h2 := h1.mono_measure (Measure.prod_mono (Measure.restrict_le_self (s := Ioc a t)) le_rfl)
    simpa using h2
  have e1 : ∀ s ∈ Ioc a t, ∫ q in a..s, g (s - q) * J q = ∫ q, J' q * g (s - q) := by
    intro s hs
    rw [conv_eq h0 J hs.1.le]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    by_cases h1 : a < q
    · by_cases h2 : q ≤ t
      · simp [hJ', indicator, h1, h2, mul_comm]
      · simp [hJ', indicator, h1, h2, h0 (s - q) (by linarith [hs.2])]
    · simp [hJ', indicator, h1]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hat]
    refine (H.integral_prod_left).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using (e1 s hs).symm
  · rw [intervalIntegral.integral_of_le hat, setIntegral_congr_fun measurableSet_Ioc e1,
      integral_integral_swap (f := fun s q => J' q * g (s - q)) H, intervalIntegral.integral_of_le hat,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ Ioc a t
    · have e2 : ∫ s in Ioc a t, g (s - q) = ∫ u in 0..t - q, g u := by
        rw [← intervalIntegral.integral_of_le hat, intervalIntegral.integral_comp_sub_right (fun u => g u) q,
          ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hg.intervalIntegrable) (hg.intervalIntegrable)]
        have : ∫ u in a - q..0, g u = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith [hq.1]), integral_Ioc_eq_integral_Ioo]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => h0 u hu.2
        rw [this, zero_add]
      simp only [hJ', indicator_of_mem hq]
      rw [integral_const_mul, e2, mul_comm]
    · simp [hJ', hq]

/-- Shifting an integrable function a little changes it little in the mean. -/
theorem tendsto_shift {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun δ => ∫ u, |g (δ + u) - g u|) (𝓝 0) (𝓝 0) := by
  have hf : MemLp g 1 volume := memLp_one_iff_integrable.2 hg
  let f : Lp ℝ 1 (volume : Measure ℝ) := hf.toLp g
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have hc : Continuous fun δ : ℝ => (DomAddAct.mk δ +ᵥ f : Lp ℝ 1 (volume : Measure ℝ)) :=
    (DomAddAct.mkHomeomorph.continuous).vadd continuous_const
  have h1 : Tendsto (fun δ : ℝ => ‖(DomAddAct.mk δ +ᵥ f : Lp ℝ 1 (volume : Measure ℝ)) - f‖) (𝓝 0) (𝓝 0) := by
    have h2 := (hc.sub continuous_const).norm.tendsto 0 (f := fun δ : ℝ =>
      ‖(DomAddAct.mk δ +ᵥ f : Lp ℝ 1 (volume : Measure ℝ)) - f‖)
    simpa using h2
  refine h1.congr fun δ => ?_
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  have h3 := DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk δ) f
  have h4 : ∀ᵐ u : ℝ, f u = g u := hf.coeFn_toLp
  have h5 : ∀ᵐ u : ℝ, f (δ + u) = g (δ + u) := (measurePreserving_add_left volume δ).quasiMeasurePreserving.ae h4
  filter_upwards [h3, h4, h5, Lp.coeFn_sub (DomAddAct.mk δ +ᵥ f) f] with u h3 h4 h5 h6
  rw [h6, Pi.sub_apply, h3, h4, Real.norm_eq_abs]
  simp only [Equiv.symm_apply_apply, vadd_eq_add]
  rw [h5]

theorem conv_integrable {g J : ℝ → ℝ} (hg : Integrable g) (hJ : AEStronglyMeasurable J) {M : ℝ}
    (hM : ∀ s, |J s| ≤ M) (t : ℝ) : Integrable fun s => g (t - s) * J s :=
  (hg.comp_sub_left t).mul_bdd (c := M) hJ (ae_of_all _ hM)

theorem uniformContinuous_conv {g J : ℝ → ℝ} (hg : Integrable g) (hJ : AEStronglyMeasurable J) {M : ℝ}
    (hM : ∀ s, |J s| ≤ M) : UniformContinuous fun t => ∫ s, g (t - s) * J s := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have key : ∀ t t', |(∫ s, g (t - s) * J s) - ∫ s, g (t' - s) * J s| ≤ M * ∫ u, |g (t - t' + u) - g u| := by
    intro t t'
    rw [← integral_sub (conv_integrable hg hJ hM t) (conv_integrable hg hJ hM t')]
    have e : ∫ u, |g (t - t' + u) - g u| = ∫ s, |g (t - s) - g (t' - s)| := by
      rw [← integral_sub_left_eq_self (fun u => |g (t - t' + u) - g u|) volume t']
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only []
      rw [show t - t' + (t' - s) = t - s by ring]
    rw [e, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun s => g (t - s) * J s - g (t' - s) * J s) (((hg.comp_sub_left t).sub (hg.comp_sub_left t')).abs.const_mul M)
      (ae_of_all _ fun s => ?_)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s) (abs_nonneg _)
  have h1 : Tendsto (fun δ => M * ∫ u, |g (δ + u) - g u|) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_shift hg).const_mul M
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨δ, hδ, fun {t t'} h => (key t t').trans_lt (h2 ?_)⟩
  rwa [Real.dist_eq, sub_zero]

end SIRS.InfectionAge
