module

public import SIRS.GammaProtection.Law
public import SIRS.MixedProtection.Statement

@[expose] public section

/-!
# The kernels of the mixed protection

`Ker K k A`: `K` is zero before time `0`, starts there with the value `A` and has the derivative `-k` afterwards. Then
`conv K x` has the derivative `A * x - conv k x` (`Ker.deriv`), for every bounded `x` with any past.

`expo κ` is the exponential kernel, `later κ g` the one for what comes after an exponential time with rate `κ` and ends with rate `g`.
`Params.Valid.law` in `Protection.lean` shows that the probability of being still protected, for admissible parameters, is a `GammaProtection.Law`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.AgeStructure SIRS.InfectionAge SIRS.GammaProtection

/-- `K` jumps to `A` at time `0` and has the derivative `-k` afterwards. -/
structure Ker (K k : ℝ → ℝ) (A : ℝ) : Prop where
  K_neg : ∀ u < 0, K u = 0
  K_eq : ∀ u, 0 ≤ u → K u = A - ∫ v in 0..u, k v
  k_neg : ∀ u < 0, k u = 0
  k_meas : Measurable k
  k_int : Integrable k
  K_int : Integrable K

namespace Ker

variable {K k : ℝ → ℝ} {A : ℝ}

theorem prim_neg (H : Ker K k A) {u : ℝ} (hu : u ≤ 0) : ∫ v in 0..u, k v = 0 := by
  rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun v hv => H.k_neg v hv.2

/-- What changes between two times. -/
theorem K_sub (H : Ker K k A) {a t : ℝ} (hat : a ≤ t) (s : ℝ) :
    K (t - s) - K (a - s) = (Ioc a t).indicator (fun _ => A) s - ∫ τ in a..t, k (τ - s) := by
  have e1 : ∫ τ in a..t, k (τ - s) = (∫ v in 0..t - s, k v) - ∫ v in 0..a - s, k v := by
    rw [intervalIntegral.integral_comp_sub_right (fun u => k u) s,
      intervalIntegral.integral_interval_sub_left H.k_int.intervalIntegrable H.k_int.intervalIntegrable]
  rw [e1]
  rcases le_or_gt s a with h1 | h1
  · rw [H.K_eq _ (by linarith), H.K_eq _ (by linarith), indicator_of_notMem (show s ∉ Ioc a t from fun h => absurd h.1 (not_lt.2 h1))]; ring
  rw [H.K_neg (a - s) (by linarith), H.prim_neg (show a - s ≤ 0 by linarith)]
  rcases le_or_gt s t with h2 | h2
  · rw [H.K_eq _ (by linarith), indicator_of_mem (show s ∈ Ioc a t from ⟨h1, h2⟩)]; ring
  · rw [H.K_neg _ (by linarith), H.prim_neg (by linarith), indicator_of_notMem (show s ∉ Ioc a t from fun h => absurd h.2 (not_le.2 h2))]; ring

theorem balance (H : Ker K k A) {x : ℝ → ℝ} {M a t : ℝ} (hx : Measurable x) (hM : ∀ s, |x s| ≤ M) (hat : a ≤ t) :
    conv K x t - conv K x a = ∫ s in a..t, (A * x s - conv k x s) := by
  have hxi : IntervalIntegrable x volume a t := intervalIntegrable_of_bounded hx hat fun s _ => hM s
  have hprod : Integrable (Function.uncurry fun τ s => k (τ - s) * x s) ((volume.restrict (Ioc a t)).prod volume) := by
    have hm : Measurable (Function.uncurry fun τ s => k (τ - s) * x s) :=
      (H.k_meas.comp (measurable_fst.sub measurable_snd)).mul (hx.comp measurable_snd)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun τ => conv_integrable H.k_int hx.aestronglyMeasurable hM τ, ?_⟩
    have h1 : Continuous (conv (fun u => |k u|) fun s => |x s|) :=
      (conv_uc H.k_int.abs hx.abs (M := M) fun s => by rw [abs_abs]; exact hM s).continuous
    refine ((h1.integrableOn_Icc (a := a) (b := t)).mono_set Ioc_subset_Icc_self).congr (ae_of_all _ fun τ => ?_)
    simp only [conv, Function.uncurry, Real.norm_eq_abs, abs_mul]
  have hswap := integral_integral_swap hprod
  have e1 : ∫ τ in a..t, conv k x τ = ∫ s, (∫ τ in a..t, k (τ - s)) * x s := by
    rw [intervalIntegral.integral_of_le hat]
    simp only [conv]
    rw [hswap]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [intervalIntegral.integral_of_le hat, integral_mul_const]
  have i1 : Integrable fun s => (∫ τ in a..t, k (τ - s)) * x s := by
    refine hprod.integral_prod_right.congr (ae_of_all _ fun s => ?_)
    simp only [Function.uncurry, intervalIntegral.integral_of_le hat, integral_mul_const]
  have i2 : Integrable ((Ioc a t).indicator fun s => A * x s) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hxi).const_mul A
  rw [intervalIntegral.integral_sub (hxi.const_mul A) ((conv_uc H.k_int hx hM).continuous.intervalIntegrable _ _), e1,
    intervalIntegral.integral_of_le hat, ← integral_indicator measurableSet_Ioc, ← integral_sub i2 i1, conv, conv,
    ← integral_sub (conv_integrable H.K_int hx.aestronglyMeasurable hM t) (conv_integrable H.K_int hx.aestronglyMeasurable hM a)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only []
  rw [← sub_mul, H.K_sub hat s, sub_mul]
  congr 1
  by_cases hs : s ∈ Ioc a t
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]

theorem deriv (H : Ker K k A) {x : ℝ → ℝ} {M a b : ℝ} (hx : Measurable x) (hM : ∀ s, |x s| ≤ M) (hab : a ≤ b) :
    AEDeriv (conv K x) (fun s => A * x s - conv k x s) a b := by
  have hi : IntervalIntegrable (fun s => A * x s - conv k x s) volume a b :=
    ((intervalIntegrable_of_bounded hx hab fun s _ => hM s).const_mul A).sub
      ((conv_uc H.k_int hx hM).continuous.intervalIntegrable _ _)
  refine (((AEDeriv.const (conv K x a) a b).add (AEDeriv.integral hi hab)).congr_deriv fun t => zero_add _).congr_fun hab
    fun t ht => ?_
  simp only []
  rw [← H.balance hx hM ht.1]; ring

/-- If `K` tends to zero, the integral of `k` is the jump. -/
theorem integral_k (H : Ker K k A) (h : Tendsto K atTop (𝓝 0)) : ∫ u, k u = A := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 (H.k_int.integrableOn (s := Ioi 0)) tendsto_id
  have h2 : Tendsto (fun u => A - K u) atTop (𝓝 A) := by simpa using h.const_sub A
  have h3 := tendsto_nhds_unique h1 (h2.congr' (by
    filter_upwards [eventually_ge_atTop 0] with u hu
    rw [H.K_eq u hu, id]; ring))
  rw [← h3, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem hu]
  · rw [indicator_of_notMem hu, H.k_neg u (not_le.1 hu)]

end Ker

/-! ## The two kernels -/

/-- The infectious stage. -/
noncomputable def expo (κ : ℝ) : ℝ → ℝ := (Ici 0).indicator fun u => Real.exp (-(κ * u))

/-- `∫ exp (-κ s) * exp (-g (u - s))` over `0 ≤ s ≤ u`. -/
noncomputable def laterFun (κ g u : ℝ) : ℝ := ∫ s in 0..u, Real.exp (-(κ * s)) * Real.exp (-(g * (u - s)))

/-- What comes after an exponential time with rate `κ` and ends with rate `g`. -/
noncomputable def later (κ g : ℝ) : ℝ → ℝ := (Ici 0).indicator (laterFun κ g)

theorem laterFun_deriv (κ g u : ℝ) : HasDerivAt (laterFun κ g) (Real.exp (-(κ * u)) - g * laterFun κ g u) u := by
  have e : laterFun κ g = fun u => Real.exp (-(g * u)) * ∫ s in 0..u, Real.exp (-(κ * s)) * Real.exp (g * s) := by
    funext u
    rw [laterFun, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [show -(g * (u - s)) = -(g * u) + g * s by ring, Real.exp_add]; ring
  have hc : Continuous fun s : ℝ => Real.exp (-(κ * s)) * Real.exp (g * s) := by fun_prop
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u) (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt
  have h2 : HasDerivAt (fun u => Real.exp (-(g * u))) (Real.exp (-(g * u)) * -g) u := by
    simpa using ((hasDerivAt_id u).const_mul g).neg.exp
  rw [e]
  refine (h2.mul h1).congr_deriv ?_
  have h3 : Real.exp (-(g * u)) * Real.exp (g * u) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp (-(κ * u)) * h3

theorem laterFun_cont (κ g : ℝ) : Continuous (laterFun κ g) :=
  continuous_iff_continuousAt.2 fun u => (laterFun_deriv κ g u).continuousAt

theorem laterFun_nonneg (κ g : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ laterFun κ g u :=
  intervalIntegral.integral_nonneg hu fun s _ => by positivity

theorem laterFun_pos (κ g : ℝ) {u : ℝ} (hu : 0 < u) : 0 < laterFun κ g u :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous fun s =>
    Real.exp (-(κ * s)) * Real.exp (-(g * (u - s)))).intervalIntegrable _ _) (fun s _ => by positivity) hu

theorem laterFun_le {κ g l u : ℝ} (hl : 0 < l) (hκ : 2 * l ≤ κ) (hg : 2 * l ≤ g) (hu : 0 ≤ u) :
    laterFun κ g u ≤ 1 / l * Real.exp (-(l * u)) := by
  have h1 : laterFun κ g u ≤ ∫ _ in 0..u, Real.exp (-(2 * l * u)) := by
    refine intervalIntegral.integral_mono_on hu ((by fun_prop : Continuous fun s =>
      Real.exp (-(κ * s)) * Real.exp (-(g * (u - s)))).intervalIntegrable _ _) (by simp) fun s hs => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_right hκ hs.1
    have h3 := mul_le_mul_of_nonneg_right hg (sub_nonneg.2 hs.2)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  refine h1.trans ?_
  have h2 : l * u ≤ Real.exp (l * u) := by linarith [Real.add_one_le_exp (l * u)]
  have h3 : Real.exp (-(2 * l * u)) = Real.exp (-(l * u)) * Real.exp (-(l * u)) := by rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (l * u) * Real.exp (-(l * u)) = 1 := by rw [← Real.exp_add]; simp
  have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(l * u))).le
  rw [h4] at h5
  rw [h3, one_div, ← div_eq_inv_mul, le_div_iff₀ hl]
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(l * u))).le
  linarith

theorem expo_decays {κ l : ℝ} (hl : 0 < l) (hκ : l ≤ κ) : Decays (expo κ) 1 l :=
  ⟨(by fun_prop : Measurable fun u => Real.exp (-(κ * u))).indicator measurableSet_Ici,
    indicator_nonneg fun u _ => (Real.exp_pos _).le, fun u hu => indicator_of_notMem (show u ∉ Ici 0 from not_le.2 hu) _,
    fun u hu => by
      rw [expo, indicator_of_mem (show u ∈ Ici 0 from hu), one_mul]
      exact Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hκ hu; linarith), hl⟩

theorem later_decays {κ g l : ℝ} (hl : 0 < l) (hκ : 2 * l ≤ κ) (hg : 2 * l ≤ g) : Decays (later κ g) (1 / l) l :=
  ⟨(laterFun_cont κ g).measurable.indicator measurableSet_Ici, indicator_nonneg fun u hu => laterFun_nonneg κ g hu,
    fun u hu => indicator_of_notMem (show u ∉ Ici 0 from not_le.2 hu) _, fun u hu => by
      rw [later, indicator_of_mem (show u ∈ Ici 0 from hu)]; exact laterFun_le hl hκ hg hu, hl⟩

theorem expo_eq {κ u : ℝ} (hu : 0 ≤ u) : expo κ u = Real.exp (-(κ * u)) := indicator_of_mem (show u ∈ Ici 0 from hu) _
theorem later_eq {κ g u : ℝ} (hu : 0 ≤ u) : later κ g u = laterFun κ g u := indicator_of_mem (show u ∈ Ici 0 from hu) _
theorem expo_neg {κ u : ℝ} (hu : u < 0) : expo κ u = 0 := indicator_of_notMem (show u ∉ Ici 0 from not_le.2 hu) _
theorem later_neg {κ g u : ℝ} (hu : u < 0) : later κ g u = 0 := indicator_of_notMem (show u ∉ Ici 0 from not_le.2 hu) _

theorem expo_ker {κ : ℝ} (hκ : 0 < κ) : Ker (expo κ) (fun u => κ * expo κ u) 1 := by
  have D := expo_decays hκ le_rfl
  refine ⟨fun u hu => expo_neg hu, fun u hu => ?_, fun u hu => by simp only [expo_neg hu, mul_zero], D.meas.const_mul κ,
    D.integrable.const_mul κ, D.integrable⟩
  have h1 : ∀ v, HasDerivAt (fun v => -Real.exp (-(κ * v))) (κ * Real.exp (-(κ * v))) v := fun v => by
    have : HasDerivAt (fun u => Real.exp (-(κ * u))) (Real.exp (-(κ * v)) * -κ) v := by
      simpa using ((hasDerivAt_id v).const_mul κ).neg.exp
    exact this.neg.congr_deriv (by ring)
  have h2 : ∫ v in 0..u, κ * expo κ v = ∫ v in 0..u, κ * Real.exp (-(κ * v)) :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le hu] at hv
      simp only [expo_eq hv.1]
  rw [h2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h1 v)
    ((by fun_prop : Continuous fun v => κ * Real.exp (-(κ * v))).intervalIntegrable _ _), expo_eq hu]
  simp

theorem later_ker {κ g : ℝ} (hκ : 0 < κ) (hg : 0 < g) : Ker (later κ g) (fun u => g * later κ g u - expo κ u) 0 := by
  have D := expo_decays hκ le_rfl
  have D' := later_decays (κ := κ) (g := g) (l := min κ g / 2) (by positivity) (by linarith [min_le_left κ g])
    (by linarith [min_le_right κ g])
  refine ⟨fun u hu => later_neg hu, fun u hu => ?_, fun u hu => by simp only [expo_neg hu, later_neg hu, mul_zero, sub_zero],
    (D'.meas.const_mul g).sub D.meas, (D'.integrable.const_mul g).sub D.integrable, D'.integrable⟩
  have h2 : ∫ v in 0..u, (g * later κ g v - expo κ v) = ∫ v in 0..u, -(Real.exp (-(κ * v)) - g * laterFun κ g v) :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le hu] at hv
      simp only [expo_eq hv.1, later_eq hv.1]; ring
  rw [h2, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => laterFun_deriv κ g v)
    ((by have := laterFun_cont κ g; fun_prop : Continuous fun v =>
      Real.exp (-(κ * v)) - g * laterFun κ g v).intervalIntegrable _ _), later_eq hu]
  simp [laterFun]

theorem decays_tendsto {q : ℝ → ℝ} {C l : ℝ} (D : Decays q C l) : Tendsto q atTop (𝓝 0) := by
  have h1 : Tendsto (fun u => C * Real.exp (-(l * u))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop D.κ_pos)).const_mul C
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall D.nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with u hu using D.le_exp u hu

theorem expo_integral {κ : ℝ} (hκ : 0 < κ) : ∫ u, expo κ u = 1 / κ := by
  have h := (expo_ker hκ).integral_k (decays_tendsto (expo_decays hκ le_rfl))
  rw [integral_const_mul] at h
  field_simp
  linarith

theorem later_integral {κ g : ℝ} (hκ : 0 < κ) (hg : 0 < g) : ∫ u, later κ g u = 1 / (κ * g) := by
  have D' := later_decays (κ := κ) (g := g) (l := min κ g / 2) (by positivity) (by linarith [min_le_left κ g])
    (by linarith [min_le_right κ g])
  have h := (later_ker hκ hg).integral_k (decays_tendsto D')
  rw [integral_sub (D'.integrable.const_mul g) (expo_ker hκ).K_int, integral_const_mul, expo_integral hκ] at h
  have h2 : g * ∫ u, later κ g u = 1 / κ := by linarith
  field_simp at h2 ⊢
  linarith

end SIRS.MixedProtection
