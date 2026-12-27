module

public import SIRS.GammaProtection.Core
public import SIRS.InfectionAge.Inequality

@[expose] public section

/-!
# The gap condition with a falling memory

`Memory f P T N`: the difference between `P` and `T * f` is the derivative of the convolution of `f` with a function `N` that is
nonnegative, falling and integrable. This holds for the gamma distribution of shape between `1` and `2`. Then the gap condition of
`Core.lean` holds: the convolution of `N` with a convex function of the return rate is a storage (`memory_bound`), and what is
left is the inequality `SIRS.InfectionAge.gap_bound` for two stages of protection.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.GammaProtection

open SIRS.AgeStructure SIRS.InfectionAge

/-! ## Storage in a falling memory -/

/-- A nonnegative, falling, integrable function on the positive times. -/
structure Falling (N : ℝ → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ N u
  neg : ∀ u < 0, N u = 0
  int : Integrable N
  anti : AntitoneOn N (Ioi 0)

theorem conv_comm (g x : ℝ → ℝ) (t : ℝ) : conv g x t = ∫ v, g v * x (t - v) := by
  rw [conv, ← integral_sub_left_eq_self (fun v => g v * x (t - v)) volume t]
  exact integral_congr_ae (ae_of_all _ fun s => by simp)

/-- The increase of a convolution with a falling function. -/
theorem falling_step {N : ℝ → ℝ} (H : Falling N) {x : ℝ → ℝ} {X : ℝ} (hx : Continuous x) (hX : ∀ s, |x s| ≤ X) (s h : ℝ) :
    Integrable (fun v => (N v - N (v + h)) * (x s - x (s - v))) ∧
      conv N x (s + h) - conv N x s = ∫ v, (N v - N (v + h)) * (x s - x (s - v)) := by
  have hNh : Integrable fun v => N (v + h) := H.int.comp_add_right h
  have hD : Integrable fun v => N v - N (v + h) := H.int.sub hNh
  have hb : ∀ {g : ℝ → ℝ}, Integrable g → Integrable fun v => g v * x (s - v) := fun hg =>
    hg.mul_bdd (c := X) (hx.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun v => hX _)
  have e0 : ∫ v, (N v - N (v + h)) = 0 := by
    rw [integral_sub H.int hNh, integral_add_right_eq_self (fun v => N v) h, sub_self]
  have e1 : conv N x (s + h) = ∫ v, N (v + h) * x (s - v) := by
    rw [conv_comm, ← integral_add_right_eq_self (fun v => N v * x (s + h - v)) h]
    exact integral_congr_ae (ae_of_all _ fun v => by simp only; rw [show s + h - (v + h) = s - v by ring])
  have e : (fun v => (N v - N (v + h)) * (x s - x (s - v))) =
      fun v => (N v - N (v + h)) * x s - (N v * x (s - v) - N (v + h) * x (s - v)) := by funext v; ring
  rw [e]
  refine ⟨(hD.mul_const _).sub ((hb H.int).sub (hb hNh)), ?_⟩
  have e2 : ∫ v, (N v * x (s - v) - N (v + h) * x (s - v)) = conv N x s - conv N x (s + h) := by
    rw [integral_sub (hb H.int) (hb hNh), ← e1, ← conv_comm]
  have e3 := integral_sub (hD.mul_const (x s)) ((hb H.int).sub (hb hNh))
  simp only [Pi.sub_apply] at e3
  rw [e3, e2, integral_mul_const, e0]
  ring

/-- One step of the storage. -/
theorem storage_step {N : ℝ → ℝ} (H : Falling N) {y A μ : ℝ → ℝ} {Y A₀ m ℓ : ℝ} (hy : Continuous y) (hA : Continuous A)
    (hY : ∀ s, |y s| ≤ Y) (hA₀ : ∀ s, |A s| ≤ A₀) (hm : ∀ s, |μ s| ≤ m) (hℓ : ∀ s q, |y s - y q| ≤ ℓ * |s - q|)
    (hle : ∀ s q, A s - A q ≤ μ s * (y s - y q)) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    conv N A (s + h) - conv N A s ≤ μ s * (conv N y (s + h) - conv N y s) + 2 * (m * (ℓ * h)) * ∫ v in 0..h, N v := by
  obtain ⟨i1, e1⟩ := falling_step H hA hA₀ s h
  obtain ⟨i2, e2⟩ := falling_step H hy hY s h
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hℓ0 : 0 ≤ ℓ := by simpa using (abs_nonneg _).trans (hℓ 1 0)
  have hNh : Integrable fun v => N (v + h) := H.int.comp_add_right h
  have i3 : Integrable ((Icc (-h) 0).indicator fun v => N (v + h)) := hNh.indicator measurableSet_Icc
  have e3 : ∫ v, (Icc (-h) 0).indicator (fun v => N (v + h)) v = ∫ v in 0..h, N v := by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun v => N v) h]
    congr 1 <;> ring
  rw [e1, e2, ← e3, ← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i3.const_mul _)]
  refine integral_mono_ae i1 ((i2.const_mul _).add (i3.const_mul _)) ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with v hv
  rcases lt_or_gt_of_ne (show v ≠ 0 from hv) with h0 | h0
  · by_cases h1 : v ∈ Icc (-h) 0
    · rw [indicator_of_mem h1, H.neg v h0]
      have hN := H.nonneg (v + h)
      have b1 : |y s - y (s - v)| ≤ ℓ * h := (hℓ _ _).trans (mul_le_mul_of_nonneg_left (by
        rw [show s - (s - v) = v by ring, abs_of_neg h0]; linarith [h1.1]) hℓ0)
      have b2 : A (s - v) - A s ≤ m * (ℓ * h) := by
        refine (hle _ _).trans ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_sub_comm (y (s - v))]
        exact mul_le_mul (hm _) b1 (abs_nonneg _) hm0
      have b3 : μ s * (y s - y (s - v)) ≤ m * (ℓ * h) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (hm _) b1 (abs_nonneg _) hm0
      have c1 := mul_le_mul_of_nonneg_left b2 hN
      have c2 := mul_le_mul_of_nonneg_left b3 hN
      linarith
    · have h2 : v < -h := by
        by_contra! h3
        exact h1 ⟨h3, h0.le⟩
      rw [indicator_of_notMem h1, H.neg v h0, H.neg (v + h) (by linarith)]; simp
  · rw [indicator_of_notMem (fun h1 : v ∈ Icc (-h) 0 => absurd h1.2 (not_le.2 h0)), mul_zero, add_zero]
    have h1 : 0 ≤ N v - N (v + h) :=
      sub_nonneg.2 (H.anti (show v ∈ Ioi 0 from h0) (show v + h ∈ Ioi 0 from add_pos h0 hh) (by linarith))
    have := mul_le_mul_of_nonneg_left (hle s (s - v)) h1
    linarith

/-- **The storage.** `A` is the part of a convex function of `y` that is above its value at the start, and `μ` its derivative. If the
convolution of `N` and `y` is the integral of `w`, the integral of `μ * w` is bounded from below. -/
theorem memory_bound {N : ℝ → ℝ} (H : Falling N) {y A μ w : ℝ → ℝ} {Y A₀ m ℓ B a t : ℝ} (hy : Continuous y)
    (hA : Continuous A) (hY : ∀ s, |y s| ≤ Y) (hA₀ : ∀ s, |A s| ≤ A₀) (hm : ∀ s, |μ s| ≤ m)
    (hℓ : ∀ s q, |y s - y q| ≤ ℓ * |s - q|) (hle : ∀ s q, A s - A q ≤ μ s * (y s - y q)) (hAa : ∀ s ≤ a, A s = 0)
    (hB : ∀ s, -B ≤ A s) (hw : Continuous w) (hμ : Continuous μ) (hat : a ≤ t)
    (hW : ∀ s, a ≤ s → s ≤ t + 1 → conv N y s = ∫ q in a..s, w q) : -(B * ∫ u, N u) ≤ ∫ s in a..t, μ s * w s := by
  have hVc : Continuous (conv N A) := (conv_uc H.int hA.measurable hA₀).continuous
  have hc : Continuous fun s => μ s * w s := hμ.mul hw
  have hV0 : conv N A a = 0 := conv_before H.neg hAa le_rfl
  have hlow : -(B * ∫ u, N u) ≤ conv N A t := by
    have h1 : ∫ s, N (t - s) * -B ≤ conv N A t :=
      integral_mono ((H.int.comp_sub_left t).mul_const _) (conv_integrable H.int hA.aestronglyMeasurable hA₀ t)
        fun s => mul_le_mul_of_nonneg_left (hB s) (H.nonneg _)
    rw [integral_mul_const, integral_kernel] at h1
    linarith
  refine hlow.trans ?_
  have hN0 : Tendsto (fun z => ∫ v in 0..z, N v) (𝓝 0) (𝓝 0) := by
    have := (intervalIntegral.continuous_primitive (fun _ _ => H.int.intervalIntegrable) 0).tendsto 0 (f := fun z => ∫ v in 0..z, N v)
    simpa using this
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := conv N A) (a := a) (b := t)
    (B := fun s => ∫ q in a..s, μ q * w q) (B' := fun s => μ s * w s) hVc.continuousOn (by simp [hV0])
    (intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) a).continuousOn
    (fun x _ => (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasDerivWithinAt) (fun x hx r hr => ?_)
    (right_mem_Icc.2 hat)
  refine Eventually.frequently ?_
  have hd : HasDerivAt (fun s => ∫ q in a..s, w q) (w x) x :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have h1 : Tendsto (slope (fun s => ∫ q in a..s, w q) x) (𝓝[>] x) (𝓝 (w x)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
  have h2 : Tendsto (fun z => ∫ v in 0..z - x, N v) (𝓝[>] x) (𝓝 0) := by
    refine hN0.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    have : Continuous fun z : ℝ => z - x := by fun_prop
    simpa using this.tendsto x
  have h3 := (h1.const_mul (μ x)).add (h2.const_mul (2 * (m * ℓ)))
  rw [mul_zero, add_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds hr), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show x < t + 1 by linarith [hx.2]))] with z hz hxz hzt
  have hh : 0 < z - x := sub_pos.2 hxz
  refine lt_of_le_of_lt ?_ hz
  have h4 := storage_step H hy hA hY hA₀ hm hℓ hle x hh
  rw [show x + (z - x) = z by ring, hW z (hx.1.trans (le_of_lt hxz)) (le_of_lt hzt), hW x hx.1 (by linarith [hx.2])] at h4
  rw [slope_def_field, slope_def_field, div_le_iff₀ hh]
  refine h4.trans (le_of_eq ?_)
  field_simp

/-! ## The memory of the protection -/

/-- The difference of `P` and `T * f` is the derivative of the convolution of `N` and `f`, and `f` is the integral of `f'`. -/
structure Memory (f f' P : ℝ → ℝ) (T : ℝ) (N : ℝ → ℝ) : Prop where
  falling : Falling N
  f'_int : Integrable f'
  f'_neg : ∀ u < 0, f' u = 0
  f_eq : ∀ u, 0 ≤ u → f u = ∫ v in 0..u, f' v
  conv_eq : ∀ u, 0 ≤ u → conv N f u = ∫ v in 0..u, (P v - T * f v)

variable {f f' P N : ℝ → ℝ} {T C κ : ℝ}

/-- The return rate is Lipschitz. -/
theorem return_lipschitz (Y : Memory f f' P T N) (hfn : ∀ u < 0, f u = 0) {x : ℝ → ℝ} {M a : ℝ} (hx : Measurable x)
    (hM : ∀ s, |x s| ≤ M) (h0 : ∀ s ≤ a, x s = 0) (s q : ℝ) :
    |conv f x s - conv f x q| ≤ M * (∫ u, |f' u|) * |s - q| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hf'c : Continuous (conv f' x) := (conv_uc Y.f'_int hx hM).continuous
  have hbd : ∀ t, |conv f' x t| ≤ M * ∫ u, |f' u| := fun t => by
    have h1 : |conv f' x t| ≤ ∫ s, M * |f' (t - s)| := by
      refine norm_integral_le_of_norm_le (f := fun s => f' (t - s) * x s) ((Y.f'_int.abs.comp_sub_left t).const_mul M)
        (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM s) (abs_nonneg _)
    rwa [integral_const_mul, integral_kernel (fun u => |f' u|)] at h1
  have heq : ∀ t, conv f x t = ∫ q in a..t, conv f' x q := fun t => by
    rcases le_total a t with ht | ht
    · have h1 := (integral_past Y.f'_int Y.f'_neg ht (intervalIntegrable_of_bounded hx ht fun s _ => hM s)).2
      have e1 : ∫ s in a..t, conv f' x s = ∫ s in a..t, ∫ q in a..s, f' (s - q) * x q :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le ht] at hs
          exact conv_from Y.f'_neg h0 hs.1
      rw [e1, h1, conv_from hfn h0 ht]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      simp only [Y.f_eq (t - s) (by linarith [hs.2])]
    · rw [conv_before hfn h0 ht, intervalIntegral.integral_symm, eq_comm, neg_eq_zero]
      refine (intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_).trans (by simp)
      rw [uIcc_of_le ht] at hs
      exact conv_before Y.f'_neg h0 hs.2
  rw [heq s, heq q, intervalIntegral.integral_interval_sub_left (hf'c.intervalIntegrable _ _) (hf'c.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := q) (b := s) (f := conv f' x) fun t _ => hbd t
  simpa using this

/-- What `Memory` means for a course that starts at time `a`. -/
theorem memory_integral (L : Law f P T C κ) (Y : Memory f f' P T N) {x : ℝ → ℝ} {M a t : ℝ} (hx : Measurable x)
    (hM : ∀ s, |x s| ≤ M) (h0 : ∀ s ≤ a, x s = 0) (hat : a ≤ t) :
    conv N (conv f x) t = ∫ s in a..t, (conv P x s - T * conv f x s) := by
  -- exchange of the integrals
  have hNi := Y.falling.int
  have h1 : Integrable (fun p : ℝ × ℝ => N (t - p.1) * f (p.1 - p.2)) (volume.prod volume) := by
    have h2 := (hNi.comp_sub_left t).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (L.f_int.comp_neg)
      (μ := volume) (ν := volume)
    simp only [ContinuousLinearMap.mul_apply'] at h2
    refine (h2.swap).congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, neg_sub]
  have h2 : Integrable (fun p : ℝ × ℝ => N (t - p.1) * f (p.1 - p.2) * x p.2) (volume.prod volume) :=
    h1.mul_bdd (c := M) (hx.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hM _)
  have h3 := integral_integral_swap (f := fun s q => N (t - s) * f (s - q) * x q) h2
  have e1 : conv N (conv f x) t = ∫ s, ∫ q, N (t - s) * f (s - q) * x q := by
    rw [conv]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [conv, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun q => by ring)
  have e2 : ∀ q, ∫ s, N (t - s) * f (s - q) * x q = conv N f (t - q) * x q := fun q => by
    rw [integral_mul_const, conv, ← integral_sub_right_eq_self (fun s => N (t - q - s) * f s) q]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun s => by simp only; rw [show t - q - (s - q) = t - s by ring])
  rw [e1, h3]
  simp only [e2]
  -- the kernel of the right-hand side
  set k : ℝ → ℝ := fun v => P v - T * f v with hk
  have hki : Integrable k := L.P_int.sub (L.f_int.const_mul T)
  have hkn : ∀ u < 0, k u = 0 := fun u hu => by simp [hk, L.P_neg u hu, L.f_neg u hu]
  have h4 := (integral_past hki hkn hat (intervalIntegrable_of_bounded hx hat fun s _ => hM s)).2
  have e3 : ∀ s, conv P x s - T * conv f x s = conv k x s := fun s => by
    simp only [conv]
    rw [← integral_const_mul, ← integral_sub (conv_integrable L.P_int hx.aestronglyMeasurable hM s)
      ((conv_integrable L.f_int hx.aestronglyMeasurable hM s).const_mul T)]
    exact integral_congr_ae (ae_of_all _ fun q => by simp only [hk]; ring)
  have e4 : ∫ s in a..t, conv k x s = ∫ s in a..t, ∫ q in a..s, k (s - q) * x q :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hat] at hs
      exact conv_from hkn h0 hs.1
  simp only [e3]
  rw [e4, h4]
  have hK0 : ∀ u < 0, conv N f u = 0 := fun u hu => conv_before Y.falling.neg (a := u) (fun s hs => L.f_neg s (by linarith)) le_rfl
  have e5 := conv_from hK0 h0 hat (t := t)
  rw [conv] at e5
  rw [e5]
  refine intervalIntegral.integral_congr fun q hq => ?_
  rw [uIcc_of_le hat] at hq
  simp only [Y.conv_eq (t - q) (by linarith [hq.2]), hk]

/-! ## The gap condition -/

variable {g j S F : ℝ → ℝ} {C' B M a : ℝ}

theorem return_pos (L : Law f P T C κ) (R : Regular P g j S F B M) {j₀ : ℝ} (hj : 0 < j₀) (t : ℝ) :
    0 < conv f (virtual a j₀ j) t := by
  have h0 : ∀ s, 0 ≤ f (t - s) * virtual a j₀ j s := fun s => mul_nonneg (L.f_nonneg _) (R.v_nonneg hj.le s)
  rw [conv, integral_pos_iff_support_of_nonneg h0
    (conv_integrable L.f_int R.v_meas.aestronglyMeasurable (R.v_abs hj.le) t)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Iio (min a t)) fun s hs => ?_)
  · rw [Real.volume_Iio]; exact ENNReal.zero_lt_top
  · have h1 : s < min a t := hs
    rw [Function.mem_support, virtual_of_le (h1.le.trans (min_le_left _ _))]
    exact (mul_pos (L.f_pos _ (sub_pos.2 (h1.trans_le (min_le_right _ _)))) hj).ne'

theorem gap_middle (L : Law f P T C κ) (Y : Memory f f' P T N) (R : Regular P g j S F B M) {ρ s₀ j₀ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs₀ : 0 < s₀) (hS : ∀ t, a ≤ t → s₀ ≤ S t) (hj : 0 < j₀) (hj' : T * j₀ ≤ s₀ / 2) :
    Gap f P T a j₀ ρ j fun x => (1 - ρ) / T * (x * (√(ρ / x) - 1) ^ 2) := by
  have hT := L.T_pos
  set v := virtual a j₀ j with hv
  set x : ℝ → ℝ := fun s => v s - j₀ with hx
  have hxm : Measurable x := R.v_meas.sub_const j₀
  have hxb : ∀ s, |x s| ≤ M + j₀ := R.v_sub_abs hj.le
  have hx0 : ∀ s ≤ a, x s = 0 := fun s hs => by rw [hx]; simp only; rw [hv, virtual_of_le hs, sub_self]
  set y := conv f x with hy
  set r := conv f v with hr
  have hry : ∀ s, r s = j₀ + y s := fun s => by rw [hr, R.conv_virtual hj.le L.f_int, L.f_integral, mul_one]
  have hr0 : ∀ s, 0 < r s := return_pos L R hj
  have hrc : Continuous r := (conv_uc L.f_int R.v_meas (R.v_abs hj.le)).continuous
  have hyc : Continuous y := (conv_uc L.f_int hxm hxb).continuous
  have hy0 : ∀ s ≤ a, y s = 0 := fun s hs => conv_before L.f_neg hx0 hs
  set c := (1 - ρ) / T with hc
  have hc0 : 0 < c := div_pos (by linarith) hT
  -- the convex function
  set Q : ℝ → ℝ := fun u => u - c * Real.log u with hQ
  have hQ1 : ∀ u w, 0 < u → 0 < w → Q u - Q w ≤ (1 - c / u) * (u - w) := fun u w hu hw => by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hu hw)
    rw [inv_div, Real.log_div hu.ne' hw.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    have e : (1 - c / u) * (u - w) = (u - w) - c * (1 - w / u) := by field_simp
    simp only [hQ]
    rw [e]
    linarith
  have hQmin : ∀ u, 0 < u → Q c ≤ Q u := fun u hu => by
    have := hQ1 c u hc0 hu
    rw [div_self hc0.ne', sub_self, zero_mul] at this
    linarith
  set B₀ := Q j₀ - Q c with hB₀
  set w : ℝ → ℝ := fun s => conv P x s - T * y s with hw
  have hwc : Continuous w := (conv_uc L.P_int hxm hxb).continuous.sub (continuous_const.mul hyc)
  have hwe : ∀ s, w s = conv P v s - T * r s := fun s => by
    rw [hry s, R.conv_virtual hj.le L.P_int, L.P_integral]; simp only [hw]; ring
  set ℓ := (M + j₀) * ∫ u, |f' u| with hℓ
  have hyl : ∀ s q, |y s - y q| ≤ ℓ * |s - q| := return_lipschitz Y L.f_neg hxm hxb hx0
  have hℓ0 : 0 ≤ ℓ := by simpa using (abs_nonneg _).trans (hyl 1 0)
  have hkey : ∀ t, a ≤ t → -(B₀ * ∫ u, N u) ≤ ∫ s in a..t, (1 - c / r s) * w s := by
    intro t ht
    -- everything is stopped at time `t + 1`
    set e : ℝ → ℝ := fun s => max a (min s (t + 1)) with he
    have hec : Continuous e := by fun_prop
    have hea : ∀ s, e s ∈ Icc a (t + 1) := fun s =>
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hel : ∀ s q, |e s - e q| ≤ |s - q| := fun s q => by
      have h1 := abs_max_sub_max_le_max a (min s (t + 1)) a (min q (t + 1))
      have h2 := abs_min_sub_min_le_max s (t + 1) q (t + 1)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min s (t + 1) - min q (t + 1)))] at h1
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg (s - q))] at h2
      exact h1.trans h2
    have hee : ∀ s, a ≤ s → s ≤ t + 1 → e s = s := fun s h1 h2 => by
      simp only [he]; rw [min_eq_left h2, max_eq_right h1]
    have heb : ∀ s ≤ a, e s = a := fun s h1 => max_eq_left ((min_le_left _ _).trans h1)
    have hbd : ∀ {q : ℝ → ℝ}, Continuous q → ∃ K, ∀ s, |q (e s)| ≤ K := fun {q} hq => by
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq.continuousOn (s := Icc a (t + 1)))
      exact ⟨K, fun s => hK _ (hea s)⟩
    have hμc : Continuous fun s => 1 - c / r s := continuous_const.sub (continuous_const.div hrc fun s => (hr0 s).ne')
    have hAc : Continuous fun s => Q (r s) - Q j₀ :=
      (hrc.sub (continuous_const.mul (hrc.log fun s => (hr0 s).ne'))).sub continuous_const
    obtain ⟨Y₁, hY₁⟩ := hbd hyc
    obtain ⟨m, hm⟩ := hbd hμc
    obtain ⟨A₀, hA₀⟩ := hbd hAc
    have h1 := memory_bound Y.falling (y := fun s => y (e s)) (A := fun s => Q (r (e s)) - Q j₀)
      (μ := fun s => 1 - c / r (e s)) (w := w) (a := a) (t := t) (ℓ := ℓ) (B := B₀) (hyc.comp hec) (hAc.comp hec) hY₁ hA₀ hm
      (fun s q => (hyl _ _).trans (mul_le_mul_of_nonneg_left (hel s q) hℓ0))
      (fun s q => by
        have h2 := hQ1 (r (e s)) (r (e q)) (hr0 _) (hr0 _)
        have e2 : r (e s) - r (e q) = y (e s) - y (e q) := by rw [hry, hry]; ring
        rw [e2] at h2
        linarith)
      (fun s hs => by simp only [heb s hs]; rw [hry a, hy0 a le_rfl, add_zero, sub_self])
      (fun s => by linarith [hQmin _ (hr0 (e s))]) hwc (hμc.comp hec) ht fun s hs hs' => by
        rw [← memory_integral L Y hxm hxb hx0 hs]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        rcases le_or_gt q s with h2 | h2
        · rcases le_total q a with h3 | h3
          · simp only [heb q h3]; rw [hy0 a le_rfl]; rw [show conv f x q = 0 from hy0 q h3]
          · simp only [hee q h3 (h2.trans hs')]; rfl
        · simp [Y.falling.neg (s - q) (by linarith)]
    refine h1.trans (le_of_eq (intervalIntegral.integral_congr fun s hs => ?_))
    rw [uIcc_of_le ht] at hs
    simp only [hee s hs.1 (by linarith [hs.2])]
  refine ⟨c * (B₀ * ∫ u, N u), fun t ht => ?_⟩
  set Z := conv P v with hZ
  have hZc : Continuous Z := (conv_uc L.P_int R.v_meas (R.v_abs hj.le)).continuous
  have hZb : ∀ s ∈ uIcc a t, 0 < 1 - Z s := fun s hs => by
    rw [uIcc_of_le ht] at hs
    have h : s₀ / 2 ≤ 1 - Z s := (R.v_bounds L hj.le hj' (hS s hs.1)).1
    linarith
  have hSc : ContinuousOn (fun s => 1 - Z s) (uIcc a t) := (continuous_const.sub hZc).continuousOn
  have hDi : IntervalIntegrable (fun s => c * ((1 - Z s) * (√(ρ / (1 - Z s)) - 1) ^ 2)) volume a t :=
    ContinuousOn.intervalIntegrable (continuousOn_const.mul (hSc.mul (((continuousOn_const.div hSc fun s hs =>
      (hZb s hs).ne').sqrt.sub continuousOn_const).pow 2)))
  have hμi : IntervalIntegrable (fun s => c * ((1 - c / r s) * w s)) volume a t :=
    (continuous_const.mul ((continuous_const.sub (continuous_const.div hrc fun s => (hr0 s).ne')).mul hwc)).intervalIntegrable _ _
  have h3 : ∫ s in a..t, (c * ((1 - Z s) * (√(ρ / (1 - Z s)) - 1) ^ 2) + c * ((1 - c / r s) * w s)) ≤
      ∫ s in a..t, (c * Real.log ((1 - Z s) / ρ) - r s * (1 - ρ / (1 - Z s))) := by
    refine intervalIntegral.integral_mono_on ht (hDi.add hμi) ?_ fun s hs => ?_
    · exact ContinuousOn.intervalIntegrable ((continuousOn_const.mul ((hSc.div_const ρ).log fun s hs =>
        div_ne_zero (hZb s hs).ne' hρ0.ne')).sub (hrc.continuousOn.mul (continuousOn_const.sub
          (continuousOn_const.div hSc fun s hs => (hZb s hs).ne'))))
    · have b0 := hZb s (by rw [uIcc_of_le ht]; exact hs)
      have b1 := hr0 s
      have b2 := conv_nonneg L.P_nonneg (R.v_nonneg (a := a) hj.le) s
      rw [hwe s]
      change 0 ≤ Z s at b2
      set X := 1 - Z s with hX
      have h4 := gap_bound (f := T * r s) hρ0 hρ1 b0 (mul_pos hT b1)
      have h5 : (1 - ρ) * (T * r s) * X * (√(ρ / X) - 1) ^ 2 ≤
          T * r s * ((1 - ρ) * Real.log (X / ρ) + (1 - ρ) * (T * r s - (1 - ρ)) * (T * r s - (1 - X)) / (T * r s) -
            T * r s * (1 - ρ / X)) := by
        have h6 : 0 ≤ (1 - X) * (√(ρ / X) * (T * r s) - (1 - ρ)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      have h7 : T * r s * ((1 - ρ) * (X * (√(ρ / X) - 1) ^ 2)) ≤ T * r s * ((1 - ρ) * Real.log (X / ρ) +
          (1 - ρ) * (T * r s - (1 - ρ)) * (T * r s - (1 - X)) / (T * r s) - T * r s * (1 - ρ / X)) := by linarith
      have h8 := le_of_mul_le_mul_left h7 (mul_pos hT b1)
      have h9 := mul_le_mul_of_nonneg_left h8 (inv_pos.2 hT).le
      have e1 : c * ((1 - c / r s) * (Z s - T * r s)) =
          -(T⁻¹ * ((1 - ρ) * (T * r s - (1 - ρ)) * (T * r s - (1 - X)) / (T * r s))) := by
        rw [show Z s = 1 - X by rw [hX]; ring, hc]
        field_simp
        ring
      have e2 : c * (X * (√(ρ / X) - 1) ^ 2) = T⁻¹ * ((1 - ρ) * (X * (√(ρ / X) - 1) ^ 2)) := by rw [hc]; ring
      have e3 : c * Real.log (X / ρ) = T⁻¹ * ((1 - ρ) * Real.log (X / ρ)) := by rw [hc]; ring
      have e4 : r s * (1 - ρ / X) = T⁻¹ * (T * r s * (1 - ρ / X)) := by field_simp
      rw [e1, e2, e3, e4]
      linarith
  rw [intervalIntegral.integral_add hDi hμi, intervalIntegral.integral_const_mul c fun s => (1 - c / r s) * w s] at h3
  have h4 := mul_le_mul_of_nonneg_left (hkey t ht) hc0.le
  change ∫ s in a..t, c * ((1 - Z s) * (√(ρ / (1 - Z s)) - 1) ^ 2) ≤ _
  linarith

end SIRS.GammaProtection
