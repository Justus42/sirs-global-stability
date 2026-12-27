module

public import SIRS.InfectionAge.Volterra
public import SIRS.InfectionAge.Convolution
public import SIRS.InfectionAge.Core

@[expose] public section

/-!
# The time of protection: density and probability of being still protected

`Law f P T C κ`: `f` is a probability density on the positive times that is positive and continuous there, `P u` is the
probability of being still protected at time `u ≥ 0` (and `0` for negative `u`), `T` is the mean, and `P` decays at least like
`C * exp (-κ * u)`. Everything except the energy estimate holds for every such law.

`conv g x t` is the integral of `g (t - s) * x s` over all times `s`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.GammaProtection

open SIRS.AgeStructure SIRS.InfectionAge

/-- The convolution over all times. -/
noncomputable def conv (g x : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s, g (t - s) * x s

/-- The density `f` of the time of protection, the probability `P` of being still protected, and the mean `T`. -/
structure Law (f P : ℝ → ℝ) (T C κ : ℝ) : Prop where
  f_nonneg : ∀ u, 0 ≤ f u
  f_neg : ∀ u < 0, f u = 0
  f_int : Integrable f
  f_cont : ContinuousOn f (Ioi 0)
  f_pos : ∀ u, 0 < u → 0 < f u
  P_neg : ∀ u < 0, P u = 0
  P_eq : ∀ u, 0 ≤ u → P u = 1 - ∫ v in 0..u, f v
  P_nonneg : ∀ u, 0 ≤ P u
  P_exp : ∀ u, 0 ≤ u → P u ≤ C * Real.exp (-(κ * u))
  κ_pos : 0 < κ
  P_integral : ∫ u, P u = T

/-- A kernel that decays at least exponentially. -/
structure Decays (g : ℝ → ℝ) (C κ : ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ u, 0 ≤ g u
  neg : ∀ u < 0, g u = 0
  le_exp : ∀ u, 0 ≤ u → g u ≤ C * Real.exp (-(κ * u))
  κ_pos : 0 < κ

namespace Decays

variable {g : ℝ → ℝ} {C κ : ℝ}

theorem C_nonneg (H : Decays g C κ) : 0 ≤ C := by
  have := (H.nonneg 0).trans (H.le_exp 0 le_rfl)
  simpa using this

theorem le (H : Decays g C κ) (u : ℝ) : g u ≤ C := by
  rcases le_or_gt 0 u with hu | hu
  · refine (H.le_exp u hu).trans (mul_le_of_le_one_right H.C_nonneg (Real.exp_le_one_iff.2 ?_))
    have := mul_nonneg H.κ_pos.le hu
    linarith
  · rw [H.neg u hu]; exact H.C_nonneg

theorem exp_integrable (H : Decays g C κ) (a : ℝ) : IntegrableOn (fun u => C * Real.exp (-(κ * u))) (Ioi a) := by
  have := (integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 H.κ_pos) a).const_mul C
  simp only [neg_mul] at this
  exact this

theorem integrable (H : Decays g C κ) : Integrable g := by
  have h1 : IntegrableOn g (Ioi 0) := by
    refine (H.exp_integrable 0).mono' H.meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (H.nonneg u)]; exact H.le_exp u (le_of_lt hu)
  have h2 : IntegrableOn g (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine integrableOn_zero.congr_fun (fun u hu => (H.neg u hu).symm) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

theorem integral_Ioi (H : Decays g C κ) : ∫ u in Ioi 0, g u = ∫ u, g u := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases h : u ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, H.neg u (not_le.1 h)]

/-- What remains after time `u`. -/
theorem tail (H : Decays g C κ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v, g v) - ∫ v in 0..u, g v = ∫ v in Ioi u, g v ∧ 0 ≤ ∫ v in Ioi u, g v ∧
      ∫ v in Ioi u, g v ≤ C / κ * Real.exp (-(κ * u)) := by
  refine ⟨?_, setIntegral_nonneg measurableSet_Ioi fun v _ => H.nonneg v, ?_⟩
  · rw [← H.integral_Ioi, ← intervalIntegral.integral_interval_add_Ioi (b := u) H.integrable.integrableOn
      H.integrable.integrableOn]
    ring
  · have h1 : ∫ v in Ioi u, g v ≤ ∫ v in Ioi u, C * Real.exp (-(κ * v)) :=
      setIntegral_mono_on H.integrable.integrableOn (H.exp_integrable u) measurableSet_Ioi
        fun v hv => H.le_exp v (hu.trans (le_of_lt hv))
    refine h1.trans (le_of_eq ?_)
    have h2 := integral_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 H.κ_pos) u
    simp only [neg_mul] at h2
    have := H.κ_pos.ne'
    rw [integral_const_mul, h2]
    field_simp

/-- What happened before time `a` counts less and less. -/
theorem past_small (H : Decays g C κ) {x : ℝ → ℝ} {M a t : ℝ} (hM : ∀ s, |x s| ≤ M)
    (h0 : ∀ s, a < s → x s = 0) (hat : a ≤ t) : |conv g x t| ≤ C * M / κ * Real.exp (-(κ * (t - a))) := by
  have hκ := H.κ_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC := H.C_nonneg
  set G : ℝ → ℝ := (Iic a).indicator fun s => C * M * Real.exp (-(κ * t)) * Real.exp (κ * s) with hG
  have hGi : Integrable G := by
    rw [hG, integrable_indicator_iff measurableSet_Iic]
    exact (integrableOn_exp_mul_Iic hκ a).const_mul _
  have h1 : |conv g x t| ≤ ∫ s, G s := by
    refine norm_integral_le_of_norm_le (f := fun s => g (t - s) * x s) hGi (ae_of_all _ fun s => ?_)
    rcases le_or_gt s a with hs | hs
    · rw [hG, indicator_of_mem (show s ∈ Iic a from hs), Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.nonneg _)]
      have h2 := mul_le_mul (H.le_exp (t - s) (by linarith)) (hM s) (abs_nonneg _) (by positivity)
      refine h2.trans (le_of_eq ?_)
      rw [show -(κ * (t - s)) = -(κ * t) + κ * s by ring, Real.exp_add]; ring
    · rw [h0 s hs, hG, indicator_of_notMem (show s ∉ Iic a from not_le.2 hs)]; simp
  refine h1.trans (le_of_eq ?_)
  rw [hG, integral_indicator measurableSet_Iic, integral_const_mul, integral_exp_mul_Iic hκ]
  have : Real.exp (-(κ * (t - a))) = Real.exp (-(κ * t)) * Real.exp (κ * a) := by rw [← Real.exp_add]; congr 1; ring
  rw [this]
  ring

end Decays

/-- The convolution with something that starts at time `a`. -/
theorem conv_from {g x : ℝ → ℝ} (h0 : ∀ u < 0, g u = 0) {a t : ℝ} (hx : ∀ s ≤ a, x s = 0) (hat : a ≤ t) :
    conv g x t = ∫ s in a..t, g (t - s) * x s := by
  rw [conv_eq h0 x hat, conv]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  by_cases hs : s ∈ Ioi a
  · simp only [indicator_of_mem hs]
  · simp only [indicator_of_notMem hs, hx s (not_lt.1 hs)]

theorem conv_before {g x : ℝ → ℝ} (h0 : ∀ u < 0, g u = 0) {a t : ℝ} (hx : ∀ s ≤ a, x s = 0) (hat : t ≤ a) :
    conv g x t = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
  rcases le_or_gt s a with hs | hs
  · simp [hx s hs]
  · simp [h0 (t - s) (by linarith)]

theorem conv_nonneg {g x : ℝ → ℝ} (hg : ∀ u, 0 ≤ g u) (hx : ∀ s, 0 ≤ x s) (t : ℝ) : 0 ≤ conv g x t :=
  integral_nonneg fun s => mul_nonneg (hg _) (hx s)

theorem integral_kernel (g : ℝ → ℝ) (t : ℝ) : ∫ s, g (t - s) = ∫ u, g u :=
  integral_sub_left_eq_self (fun u => g u) volume t

theorem abs_conv_le {g x : ℝ → ℝ} (hg : Integrable g) (hg0 : ∀ u, 0 ≤ g u) {M : ℝ}
    (hM : ∀ s, |x s| ≤ M) (t : ℝ) : |conv g x t| ≤ M * ∫ u, g u := by
  have h1 : |conv g x t| ≤ ∫ s, M * g (t - s) := by
    refine norm_integral_le_of_norm_le (f := fun s => g (t - s) * x s) ((hg.comp_sub_left t).const_mul M)
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s) (hg0 _)
  rwa [integral_const_mul, integral_kernel] at h1

theorem conv_mono {g x y : ℝ → ℝ} (hg : Integrable g) (hg0 : ∀ u, 0 ≤ g u) {M : ℝ} (hx : Measurable x)
    (hy : Measurable y) (hMx : ∀ s, |x s| ≤ M) (hMy : ∀ s, |y s| ≤ M) (h : ∀ s, x s ≤ y s) (t : ℝ) :
    conv g x t ≤ conv g y t :=
  integral_mono (conv_integrable hg hx.aestronglyMeasurable hMx t) (conv_integrable hg hy.aestronglyMeasurable hMy t)
    fun s => mul_le_mul_of_nonneg_left (h s) (hg0 _)

theorem conv_sub {g x y : ℝ → ℝ} (hg : Integrable g) {M : ℝ} (hx : Measurable x)
    (hy : Measurable y) (hMx : ∀ s, |x s| ≤ M) (hMy : ∀ s, |y s| ≤ M) (t : ℝ) :
    conv g (fun s => x s - y s) t = conv g x t - conv g y t := by
  rw [conv, conv, conv, ← integral_sub (conv_integrable hg hx.aestronglyMeasurable hMx t)
    (conv_integrable hg hy.aestronglyMeasurable hMy t)]
  exact integral_congr_ae (ae_of_all _ fun s => by ring)

theorem conv_add {g x y : ℝ → ℝ} (hg : Integrable g) {M : ℝ} (hx : Measurable x)
    (hy : Measurable y) (hMx : ∀ s, |x s| ≤ M) (hMy : ∀ s, |y s| ≤ M) (t : ℝ) :
    conv g (fun s => x s + y s) t = conv g x t + conv g y t := by
  rw [conv, conv, conv, ← integral_add (conv_integrable hg hx.aestronglyMeasurable hMx t)
    (conv_integrable hg hy.aestronglyMeasurable hMy t)]
  exact integral_congr_ae (ae_of_all _ fun s => by ring)

theorem conv_uc {g x : ℝ → ℝ} (hg : Integrable g) {M : ℝ} (hx : Measurable x) (hM : ∀ s, |x s| ≤ M) :
    UniformContinuous (conv g x) := uniformContinuous_conv hg hx.aestronglyMeasurable hM

namespace Law

variable {f P : ℝ → ℝ} {T C κ : ℝ}

theorem prim_cont (L : Law f P T C κ) : Continuous fun u => ∫ v in 0..u, f v :=
  intervalIntegral.continuous_primitive (fun _ _ => L.f_int.intervalIntegrable) 0

theorem P_form (L : Law f P T C κ) : P = (Ici 0).indicator fun u => 1 - ∫ v in 0..u, f v := by
  funext u
  by_cases hu : u ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem hu, L.P_eq u hu]
  · rw [indicator_of_notMem hu, L.P_neg u (not_le.1 hu)]

theorem decays (L : Law f P T C κ) : Decays P C κ :=
  ⟨by rw [L.P_form]; exact (continuous_const.sub L.prim_cont).measurable.indicator measurableSet_Ici,
    L.P_nonneg, L.P_neg, L.P_exp, L.κ_pos⟩

theorem P_int (L : Law f P T C κ) : Integrable P := L.decays.integrable

theorem P_zero (L : Law f P T C κ) : P 0 = 1 := by rw [L.P_eq 0 le_rfl]; simp

theorem P_cont (L : Law f P T C κ) : ContinuousOn P (Ici 0) :=
  (continuous_const.sub L.prim_cont).continuousOn.congr fun u hu => L.P_eq u hu

theorem P_sub (L : Law f P T C κ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : P u - P v = ∫ w in u..v, f w := by
  rw [L.P_eq u hu, L.P_eq v (hu.trans huv), ← intervalIntegral.integral_add_adjacent_intervals (b := u)
    L.f_int.intervalIntegrable (L.f_int.intervalIntegrable (a := u) (b := v))]
  ring

theorem P_anti (L : Law f P T C κ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : P v ≤ P u := by
  have h1 := L.P_sub hu huv
  have h2 : 0 ≤ ∫ w in u..v, f w := intervalIntegral.integral_nonneg huv fun w _ => L.f_nonneg w
  linarith

theorem P_le_one (L : Law f P T C κ) (u : ℝ) : P u ≤ 1 := by
  rcases le_or_gt 0 u with hu | hu
  · rw [← L.P_zero]; exact L.P_anti le_rfl hu
  · rw [L.P_neg u hu]; exact zero_le_one

theorem P_tendsto (L : Law f P T C κ) : Tendsto P atTop (𝓝 0) := by
  have h1 : Tendsto (fun u => C * Real.exp (-(κ * u))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop L.κ_pos)).const_mul C
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall L.P_nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with u hu using L.P_exp u hu

theorem f_Ioi (L : Law f P T C κ) : ∫ v in Ioi 0, f v = 1 := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 (L.f_int.integrableOn (s := Ioi 0)) tendsto_id
  have h2 : Tendsto (fun u => 1 - P u) atTop (𝓝 1) := by simpa using L.P_tendsto.const_sub 1
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with u hu
  rw [L.P_eq u hu, id]; ring

theorem f_integral (L : Law f P T C κ) : ∫ v, f v = 1 := by
  rw [← L.f_Ioi, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases h : u ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, L.f_neg u (not_le.1 h)]

theorem P_pos (L : Law f P T C κ) {u : ℝ} (hu : 0 ≤ u) : 0 < P u := by
  have h1 : 0 < ∫ w in u..u + 1, f w :=
    intervalIntegral.intervalIntegral_pos_of_pos_on L.f_int.intervalIntegrable
      (fun w hw => L.f_pos w (hu.trans_lt hw.1)) (by linarith)
  linarith [L.P_sub hu (show u ≤ u + 1 by linarith), L.P_nonneg (u + 1)]

theorem T_pos (L : Law f P T C κ) : 0 < T := by
  rw [← L.P_integral, ← L.decays.integral_Ioi]
  have h1 : 0 < ∫ w in (0 : ℝ)..1, P w :=
    intervalIntegral.intervalIntegral_pos_of_pos_on L.P_int.intervalIntegrable (fun w hw => L.P_pos hw.1.le) one_pos
  rw [intervalIntegral.integral_of_le zero_le_one] at h1
  exact h1.trans_le (setIntegral_mono_set L.P_int.integrableOn (ae_of_all _ L.P_nonneg)
    (ae_of_all _ Ioc_subset_Ioi_self))

/-- **Balance.** For everything that starts at time `a`: those protected are those infected, minus those whose protection has
ended. -/
theorem balance (L : Law f P T C κ) {x : ℝ → ℝ} {M a t : ℝ} (hx : Measurable x) (hM : ∀ s, |x s| ≤ M)
    (h0 : ∀ s ≤ a, x s = 0) (hat : a ≤ t) : conv P x t = ∫ s in a..t, (x s - conv f x s) := by
  have hxi : ∀ b c, b ≤ c → IntervalIntegrable x volume b c := fun b c h =>
    intervalIntegrable_of_bounded hx h fun s _ => hM s
  have h1 := integral_past L.f_int L.f_neg hat (hxi a t hat)
  have e1 : ∫ s in a..t, conv f x s = ∫ s in a..t, ∫ q in a..s, f (s - q) * x q :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hat] at hs
      exact conv_from L.f_neg h0 hs.1
  have hc : Continuous fun q => ∫ u in 0..t - q, f u := L.prim_cont.comp (by fun_prop : Continuous fun q => t - q)
  rw [intervalIntegral.integral_sub (hxi a t hat) ((conv_uc L.f_int hx hM).continuous.intervalIntegrable _ _), e1, h1.2,
    ← intervalIntegral.integral_sub (hxi a t hat) ((hxi a t hat).continuousOn_mul hc.continuousOn),
    conv_from L.P_neg h0 hat]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hat] at hs
  simp only [L.P_eq (t - s) (by linarith [hs.2])]
  ring

theorem conv_deriv (L : Law f P T C κ) {x : ℝ → ℝ} {M a b : ℝ} (hx : Measurable x) (hM : ∀ s, |x s| ≤ M)
    (h0 : ∀ s ≤ a, x s = 0) (hab : a ≤ b) : AEDeriv (conv P x) (fun s => x s - conv f x s) a b := by
  have hi : IntervalIntegrable (fun s => x s - conv f x s) volume a b :=
    (intervalIntegrable_of_bounded hx hab fun s _ => hM s).sub
      ((conv_uc L.f_int hx hM).continuous.intervalIntegrable _ _)
  exact (AEDeriv.integral hi hab).congr_fun hab fun t ht => (L.balance hx hM h0 ht.1).symm

end Law

end SIRS.GammaProtection
