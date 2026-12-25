module

public import Mathlib

@[expose] public section

/-!
# Differential equations with measurable coefficients

`AEDeriv f f' a b`: `f` is absolutely continuous on `[a, b]` and has the derivative `f'` at almost every
point. Such functions obey the usual rules, and `f' ≥ 0` almost everywhere makes `f` monotone.

`Sys g w l φ T x y`: `(x, y)` solves the linear system `x' = φ - l * (x + y) - g * x`, `y' = g * x - w * y`
on `[0, T]` with start `(0, 0)`. It has a solution for bounded measurable coefficients (`exists_sys`), and
the solution is at most a constant times the forcing `φ` (`Sys.bound`).
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- `f` is absolutely continuous on `[a, b]` with derivative `f'` almost everywhere. -/
def AEDeriv (f f' : ℝ → ℝ) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f a b ∧ ∀ᵐ t, t ∈ Ioo a b → HasDerivAt f (f' t) t

namespace AEDeriv

variable {f f' h h' : ℝ → ℝ} {a b c d : ℝ}

theorem continuousOn (H : AEDeriv f f' a b) (hab : a ≤ b) : ContinuousOn f (Icc a b) := by
  have := H.1.continuousOn
  rwa [uIcc_of_le hab] at this

theorem mono (H : AEDeriv f f' a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : AEDeriv f f' c d := by
  refine ⟨H.1.mono ?_, ?_⟩
  · rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb
  · filter_upwards [H.2] with t ht ht'
    exact ht ⟨hac.trans_lt ht'.1, ht'.2.trans_le hdb⟩

theorem congr' (H : AEDeriv f f' a b) (e : ∀ᵐ t, t ∈ Ioo a b → f' t = h' t) : AEDeriv f h' a b := by
  refine ⟨H.1, ?_⟩
  filter_upwards [H.2, e] with t h1 h2 ht
  rw [← h2 ht]; exact h1 ht

theorem congr_deriv (H : AEDeriv f f' a b) (e : ∀ t, f' t = h' t) : AEDeriv f h' a b :=
  H.congr' (ae_of_all _ fun t _ => e t)

theorem congr_fun (H : AEDeriv f f' a b) (hab : a ≤ b) (e : EqOn f h (Icc a b)) : AEDeriv h f' a b := by
  refine ⟨H.1.congr (by rwa [uIcc_of_le hab]), ?_⟩
  filter_upwards [H.2] with t h1 ht
  exact (h1 ht).congr_of_eventuallyEq
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun x hx => (e hx).symm)

theorem const (c : ℝ) (a b : ℝ) : AEDeriv (fun _ => c) (fun _ => 0) a b :=
  ⟨(contDiff_const.contDiffOn (n := 1)).absolutelyContinuousOnInterval,
    ae_of_all _ fun t _ => hasDerivAt_const t c⟩

theorem add (H : AEDeriv f f' a b) (K : AEDeriv h h' a b) :
    AEDeriv (fun t => f t + h t) (fun t => f' t + h' t) a b := by
  refine ⟨H.1.add K.1, ?_⟩
  filter_upwards [H.2, K.2] with t h1 h2 ht using (h1 ht).add (h2 ht)

theorem sub (H : AEDeriv f f' a b) (K : AEDeriv h h' a b) :
    AEDeriv (fun t => f t - h t) (fun t => f' t - h' t) a b := by
  refine ⟨H.1.sub K.1, ?_⟩
  filter_upwards [H.2, K.2] with t h1 h2 ht using (h1 ht).sub (h2 ht)

theorem mul (H : AEDeriv f f' a b) (K : AEDeriv h h' a b) :
    AEDeriv (fun t => f t * h t) (fun t => f' t * h t + f t * h' t) a b := by
  refine ⟨H.1.mul K.1, ?_⟩
  filter_upwards [H.2, K.2] with t h1 h2 ht using (h1 ht).mul (h2 ht)

theorem const_mul (H : AEDeriv f f' a b) (c : ℝ) :
    AEDeriv (fun t => c * f t) (fun t => c * f' t) a b := by
  refine ⟨H.1.const_mul c, ?_⟩
  filter_upwards [H.2] with t h1 ht using (h1 ht).const_mul c

/-- The chain rule with a continuously differentiable function outside. -/
theorem comp {F F' : ℝ → ℝ} {s : Set ℝ} (H : AEDeriv f f' a b) (hab : a ≤ b) (hs : IsOpen s)
    (hF : ∀ x ∈ s, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' s) (hm : MapsTo f (Icc a b) s) :
    AEDeriv (fun t => F (f t)) (fun t => F' (f t) * f' t) a b := by
  have hc : ContDiffOn ℝ 1 F s := by
    have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := 0) (f := F) hs).2
      ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (hF'.congr fun x hx => (hF x hx).deriv)⟩
    simpa using this
  -- the image is a compact interval
  have hK : f '' Icc a b = Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)) :=
    (H.continuousOn hab).image_Icc hab
  have hsub : Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)) ⊆ s := by
    rw [← hK]; exact hm.image_subset
  obtain ⟨K, hK'⟩ := (hc.mono hsub).exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  refine ⟨hK'.comp_absolutelyContinuousOnInterval (g := f) ?_ H.1, ?_⟩
  · intro t ht
    rw [← hK]; rw [uIcc_of_le hab] at ht; exact mem_image_of_mem f ht
  · filter_upwards [H.2] with t h1 ht
    exact (hF _ (hm (Ioo_subset_Icc_self ht))).comp t (h1 ht)

theorem exp (H : AEDeriv f f' a b) (hab : a ≤ b) :
    AEDeriv (fun t => Real.exp (f t)) (fun t => Real.exp (f t) * f' t) a b :=
  H.comp hab isOpen_univ (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
    (mapsTo_univ _ _)

theorem id_mul (c a b : ℝ) : AEDeriv (fun t => c * t) (fun _ => c) a b :=
  ⟨(by fun_prop : ContDiff ℝ 1 fun t : ℝ => c * t).contDiffOn.absolutelyContinuousOnInterval,
    ae_of_all _ fun t _ => by simpa using (hasDerivAt_id t).const_mul c⟩

/-- An integral has the integrand as its derivative. -/
theorem integral (hf : IntervalIntegrable f' volume a b) (hab : a ≤ b) :
    AEDeriv (fun t => ∫ τ in a..t, f' τ) f' a b := by
  refine ⟨hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc, ?_⟩
  filter_upwards [hf.ae_hasDerivAt_integral] with t h1 ht
  exact h1 (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht) a left_mem_uIcc

theorem intervalIntegrable (H : AEDeriv f f' a b) (hab : a ≤ b) :
    IntervalIntegrable f' volume a b := by
  refine H.1.intervalIntegrable_deriv.congr_ae ?_
  rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [H.2] with t h1 ht using (h1 ht).deriv

theorem integral_eq (H : AEDeriv f f' a b) (hab : a ≤ b) : ∫ t in a..b, f' t = f b - f a := by
  rw [← H.1.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [H.2] with t h1 ht using (h1 ht).deriv.symm

/-- A derivative that is nonnegative almost everywhere makes the function larger. -/
theorem le_of_nonneg (H : AEDeriv f f' a b) (hab : a ≤ b)
    (h0 : ∀ᵐ t, t ∈ Ioo a b → 0 ≤ f' t) : f a ≤ f b := by
  have h1 := H.integral_eq hab
  have h2 : 0 ≤ ∫ t in a..b, f' t := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' measurableSet_Ioo).2 h0)
  linarith

theorem eq_of_zero (H : AEDeriv f f' a b) (hab : a ≤ b)
    (h0 : ∀ᵐ t, t ∈ Ioo a b → f' t = 0) : f b = f a := by
  have h1 := H.le_of_nonneg hab (h0.mono fun t h ht => (h ht).ge)
  have h2 := (H.const_mul (-1)).le_of_nonneg hab (h0.mono fun t h ht => by simp [h ht])
  linarith

/-- If `f' ≥ -K * f`, then `f * exp (K * t)` does not decrease. -/
theorem exp_le (H : AEDeriv f f' a b) (hab : a ≤ b) {K : ℝ}
    (h0 : ∀ᵐ t, t ∈ Ioo a b → -K * f t ≤ f' t) :
    f a * Real.exp (K * a) ≤ f b * Real.exp (K * b) := by
  refine (H.mul ((id_mul K a b).exp hab)).le_of_nonneg hab ?_
  filter_upwards [h0] with t h1 ht
  have := mul_nonneg (sub_nonneg.2 (h1 ht)) (Real.exp_pos (K * t)).le
  nlinarith

theorem pos_of_pos (H : AEDeriv f f' a b) (hab : a ≤ b) {K : ℝ}
    (h0 : ∀ᵐ t, t ∈ Ioo a b → -K * f t ≤ f' t) (ha : 0 < f a) : 0 < f b := by
  have := (mul_pos ha (Real.exp_pos _)).trans_le (H.exp_le hab h0)
  exact pos_of_mul_pos_left this (Real.exp_pos _).le

theorem nonneg_of_nonneg (H : AEDeriv f f' a b) (hab : a ≤ b) {K : ℝ}
    (h0 : ∀ᵐ t, t ∈ Ioo a b → -K * f t ≤ f' t) (ha : 0 ≤ f a) : 0 ≤ f b := by
  have := (mul_nonneg ha (Real.exp_pos _).le).trans (H.exp_le hab h0)
  exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)

end AEDeriv

/-- If `f a ≤ c < f b`, there is a last point with value `c` before `b`. -/
theorem exists_last {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ c) (hb : c < f b) : ∃ x ∈ Ico a b, f x = c ∧ ∀ y ∈ Ioc x b, c < f y := by
  set A := Icc a b ∩ f ⁻¹' Iic c with hA
  have hAc : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : A.Nonempty := ⟨a, left_mem_Icc.2 hab, ha⟩
  have hbd : BddAbove A := ⟨b, fun x hx => hx.1.2⟩
  have hx := hAc.csSup_mem hne hbd
  set x := sSup A
  have hlt : ∀ y ∈ Ioc x b, c < f y := fun y hy => by
    by_contra h
    exact absurd (le_csSup hbd ⟨⟨hx.1.1.trans hy.1.le, hy.2⟩, not_lt.1 h⟩) (not_le.2 hy.1)
  have hxb : x < b := lt_of_le_of_ne hx.1.2 fun h => by
    have : f x ≤ c := hx.2
    rw [h] at this; linarith
  refine ⟨x, ⟨hx.1.1, hxb⟩, le_antisymm hx.2 ?_, hlt⟩
  have h1 : ContinuousWithinAt f (Ioc x b) x :=
    (hf x hx.1).mono fun y hy => ⟨hx.1.1.trans hy.1.le, hy.2⟩
  have : (𝓝[Ioc x b] x).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hxb]; infer_instance
  exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun y hy => (hlt y hy).le)

/-- If `f 0 ≥ 0` and `f' ≥ -K * |f|` wherever `f < 0`, then `f ≥ 0`. -/
theorem AEDeriv.nonneg_of_neg {f f' : ℝ → ℝ} {a b K : ℝ} (H : AEDeriv f f' a b) (hab : a ≤ b)
    (h0 : ∀ᵐ t, t ∈ Ioo a b → f t < 0 → K * f t ≤ f' t) (ha : 0 ≤ f a) : 0 ≤ f b := by
  by_contra hb
  push Not at hb
  obtain ⟨x, hx, hx0, hlt⟩ := exists_last hab ((H.continuousOn hab).neg) (c := 0)
    (by simpa using ha) (by simpa using hb)
  have h1 := (H.mono hx.1 hx.2.le le_rfl).nonneg_of_nonneg hx.2.le (K := -K) (by
    filter_upwards [h0] with t h1 ht
    rw [neg_neg]
    exact h1 ⟨hx.1.trans_lt ht.1, ht.2⟩ (by simpa using hlt t ⟨ht.1, ht.2.le⟩))
    (by simp only [neg_eq_zero, Pi.neg_apply] at hx0; exact hx0.ge)
  linarith

/-! ### The linear system -/

/-- A measurable function with values between `0` and `C`. -/
structure Rate (C : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ t, 0 ≤ f t
  le : ∀ t, f t ≤ C

theorem Rate.intervalIntegrable {C : ℝ} {f : ℝ → ℝ} (h : Rate C f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun h.measurable.aestronglyMeasurable
    (ae_of_all _ fun t => by
      change ‖f t‖ ≤ ‖C‖
      rw [Real.norm_of_nonneg (h.nonneg t)]; exact (h.le t).trans (le_abs_self C))

/-- `(x, y)` solves the linear system on `[0, T]` with forcing `φ` and start `(0, 0)`. -/
structure Sys (g w l φ : ℝ → ℝ) (T : ℝ) (x y : ℝ → ℝ) : Prop where
  x_zero : x 0 = 0
  y_zero : y 0 = 0
  dx : AEDeriv x (fun t => φ t - l t * (x t + y t) - g t * x t) 0 T
  dy : AEDeriv y (fun t => g t * x t - w t * y t) 0 T

theorem Sys.mono {g w l φ : ℝ → ℝ} {T a : ℝ} {x y : ℝ → ℝ} (h : Sys g w l φ T x y) (ha : a ∈ Icc 0 T) :
    Sys g w l φ a x y :=
  ⟨h.x_zero, h.y_zero, h.dx.mono le_rfl ha.1 ha.2, h.dy.mono le_rfl ha.1 ha.2⟩

theorem exists_sys {C D T : ℝ} {g w l φ : ℝ → ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hg : Rate C g)
    (hw : Rate C w) (hl : Rate C l) (hφ : Measurable φ) (hD : ∀ t, |φ t| ≤ D) :
    ∃ x y, Sys g w l φ T x y := by
  have hgm := hg.measurable
  have hwm := hw.measurable
  have hlm := hl.measurable
  set L : ℝ := 3 * C + 1 with hL
  have hL0 : 0 < L := by positivity
  set K : ℝ := 2 * L with hK
  have hK0 : 0 < K := by positivity
  -- the right-hand side
  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => (φ t - l t * (p.1 + p.2) - g t * p.1, g t * p.1 - w t * p.2)
  have hGL : ∀ t p q, ‖G t p - G t q‖ ≤ L * ‖p - q‖ := by
    intro t p q
    have a1 : |p.1 - q.1| ≤ ‖p - q‖ := norm_fst_le (p - q)
    have a2 : |p.2 - q.2| ≤ ‖p - q‖ := norm_snd_le (p - q)
    have n0 := norm_nonneg (p - q)
    have b1 : |l t * ((p.1 - q.1) + (p.2 - q.2))| ≤ C * (2 * ‖p - q‖) := by
      rw [abs_mul, abs_of_nonneg (hl.nonneg t)]
      exact mul_le_mul (hl.le t) ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hC
    have b2 : |g t * (p.1 - q.1)| ≤ C * ‖p - q‖ := by
      rw [abs_mul, abs_of_nonneg (hg.nonneg t)]
      exact mul_le_mul (hg.le t) a1 (abs_nonneg _) hC
    have b3 : |w t * (p.2 - q.2)| ≤ C * ‖p - q‖ := by
      rw [abs_mul, abs_of_nonneg (hw.nonneg t)]
      exact mul_le_mul (hw.le t) a2 (abs_nonneg _) hC
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have e : (G t p - G t q).1
          = -(l t * ((p.1 - q.1) + (p.2 - q.2))) - g t * (p.1 - q.1) := by simp [G]; ring
      rw [e, Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, hL]; nlinarith
    · have e : (G t p - G t q).2 = g t * (p.1 - q.1) - w t * (p.2 - q.2) := by simp [G]; ring
      rw [e, Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [hL]; nlinarith
  have hGi : ∀ u : ℝ → ℝ × ℝ, Continuous u → ∀ a b, IntervalIntegrable (fun t => G t (u t)) volume a b := by
    intro u hu a b
    have hm : Measurable fun t => G t (u t) := by
      have := hu.measurable; fun_prop
    have hb : ∀ t, ‖G t (u t)‖ ≤ D + L * ‖u t‖ := fun t => by
      have h1 := hGL t (u t) 0
      have h2 : ‖G t 0‖ ≤ D := by
        have : 0 ≤ D := (abs_nonneg _).trans (hD t)
        simpa [G, Prod.norm_def, this] using hD t
      calc ‖G t (u t)‖ = ‖(G t (u t) - G t 0) + G t 0‖ := by simp
        _ ≤ _ := (norm_add_le _ _).trans (by rw [sub_zero] at h1; linarith)
    have hc : Continuous fun t => D + L * ‖u t‖ := by fun_prop
    exact (hc.intervalIntegrable a b).mono_fun hm.aestronglyMeasurable
      (ae_of_all _ fun t => (hb t).trans (le_abs_self _))
  -- the contraction, in the variable `exp (-K * t) * u t`
  let ext : C(Icc 0 T, ℝ × ℝ) → ℝ → ℝ × ℝ := fun u t => Real.exp (K * t) • u (projIcc 0 T hT t)
  have hext : ∀ u, Continuous (ext u) := fun u => by
    have : Continuous fun t => u (projIcc 0 T hT t) := u.continuous.comp continuous_projIcc
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (K * t)).smul this
  let Φ : C(Icc 0 T, ℝ × ℝ) → C(Icc 0 T, ℝ × ℝ) := fun u =>
    ⟨fun t => Real.exp (-(K * t)) • ∫ τ in (0 : ℝ)..t, G τ (ext u τ), by
      have h1 := intervalIntegral.continuous_primitive (hGi _ (hext u)) 0
      exact (by fun_prop : Continuous fun t : Icc 0 T => Real.exp (-(K * (t : ℝ)))).smul
        (h1.comp continuous_subtypeVal)⟩
  have hΦ : ContractingWith (1 / 2) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have ht := t.2.1
    have e : Φ u t - Φ v t
        = Real.exp (-(K * t)) • ∫ τ in (0 : ℝ)..t, (G τ (ext u τ) - G τ (ext v τ)) := by
      rw [intervalIntegral.integral_sub (hGi _ (hext u) _ _) (hGi _ (hext v) _ _), smul_sub]; rfl
    have hi : ‖∫ τ in (0 : ℝ)..t, (G τ (ext u τ) - G τ (ext v τ))‖
        ≤ ∫ τ in (0 : ℝ)..t, L * dist u v * Real.exp (K * τ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun τ _ => ?_)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      refine (hGL _ _ _).trans ?_
      have h1 : ext u τ - ext v τ
          = Real.exp (K * τ) • (u (projIcc 0 T hT τ) - v (projIcc 0 T hT τ)) := by simp [ext, smul_sub]
      rw [h1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm]
      have h2 := mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f := u) (g := v) (projIcc 0 T hT τ))
        (mul_nonneg hL0.le (Real.exp_pos (K * τ)).le)
      linarith
    have hv : ∫ τ in (0 : ℝ)..t, L * dist u v * Real.exp (K * τ)
        = L * dist u v * ((Real.exp (K * t) - 1) / K) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x => Real.exp x)
        hK0.ne', integral_exp]
      simp [div_eq_inv_mul]
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hv] at hi
    calc Real.exp (-(K * t)) * _
        ≤ Real.exp (-(K * t)) * (L * dist u v * ((Real.exp (K * t) - 1) / K)) :=
          mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * dist u v * (1 - Real.exp (-(K * t))) := by
          have : Real.exp (-(K * t)) * Real.exp (K * t) = 1 := by rw [← Real.exp_add]; simp
          rw [hK]; field_simp
          rw [← hK]; linear_combination dist u v * this
      _ ≤ (1 / 2 : ℝ) * dist u v * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(K * t))]) (by positivity)
      _ = _ := by simp
  -- the fixed point
  obtain ⟨u, hu⟩ : ∃ u, Φ u = u := ⟨_, hΦ.fixedPoint_isFixedPt⟩
  let z : ℝ → ℝ × ℝ := fun t => ∫ τ in (0 : ℝ)..t, G τ (ext u τ)
  have hz : ∀ t ∈ Icc 0 T, ext u t = z t := fun t ht => by
    have h1 : Φ u ⟨t, ht⟩ = u ⟨t, ht⟩ := by rw [hu]
    have h2 : Φ u ⟨t, ht⟩ = Real.exp (-(K * t)) • z t := rfl
    simp only [ext]
    rw [projIcc_of_mem hT ht, ← h1, h2, smul_smul, ← Real.exp_add]; simp
  have hi := hGi _ (hext u)
  have h1 : ∀ t, (z t).1 = ∫ τ in (0 : ℝ)..t, (G τ (ext u τ)).1 := fun t =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm (hi 0 t)).symm
  have h2 : ∀ t, (z t).2 = ∫ τ in (0 : ℝ)..t, (G τ (ext u τ)).2 := fun t =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (hi 0 t)).symm
  have i1 : IntervalIntegrable (fun τ => (G τ (ext u τ)).1) volume 0 T :=
    ⟨(hi 0 T).1.fst, (hi 0 T).2.fst⟩
  have i2 : IntervalIntegrable (fun τ => (G τ (ext u τ)).2) volume 0 T :=
    ⟨(hi 0 T).1.snd, (hi 0 T).2.snd⟩
  refine ⟨fun t => (z t).1, fun t => (z t).2, by simp [z], by simp [z], ?_, ?_⟩
  · have := AEDeriv.integral i1 hT
    simp only [← h1] at this
    exact this.congr' (ae_of_all _ fun t ht => by rw [hz t (Ioo_subset_Icc_self ht)])
  · have := AEDeriv.integral i2 hT
    simp only [← h2] at this
    exact this.congr' (ae_of_all _ fun t ht => by rw [hz t (Ioo_subset_Icc_self ht)])

/-- The solution is at most a constant times the forcing. -/
noncomputable def sysConst (C T : ℝ) : ℝ := T * Real.exp ((1 + 4 * C) * T)

theorem Sys.sq_bound {C T ε : ℝ} {g w l φ x y : ℝ → ℝ} (h : Sys g w l φ T x y) (hg : Rate C g)
    (hw : Rate C w) (hl : Rate C l) (hφ : ∀ᵐ t, t ∈ Ioo 0 T → |φ t| ≤ ε) {a : ℝ} (ha : a ∈ Icc 0 T) :
    x a ^ 2 + y a ^ 2 ≤ sysConst C T * ε ^ 2 := by
  have hC : 0 ≤ C := (hg.nonneg 0).trans (hg.le 0)
  set K := 1 + 4 * C with hK
  have hx := h.dx.mono le_rfl ha.1 ha.2
  have hy := h.dy.mono le_rfl ha.1 ha.2
  -- `ε ^ 2 * t - (x ^ 2 + y ^ 2) * exp (-K * t)` does not decrease
  have H := ((AEDeriv.id_mul (ε ^ 2) 0 a).sub
    (((hx.mul hx).add (hy.mul hy)).mul ((AEDeriv.id_mul (-K) 0 a).exp ha.1))).le_of_nonneg ha.1 (by
      filter_upwards [hφ] with t ht hta
      have h1 := ht ⟨hta.1, hta.2.trans_le ha.2⟩
      have hl0 := hl.nonneg t
      have hlC := hl.le t
      have hg0 := hg.nonneg t
      have hgC := hg.le t
      have hw0 := hw.nonneg t
      have hφ2 : φ t ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [neg_abs_le (φ t)]) ((le_abs_self _).trans h1)
      have e1 : Real.exp (-K * t) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_nonneg (by positivity : 0 ≤ K) hta.1.le; linarith)
      have e0 := Real.exp_pos (-K * t)
      have key : 2 * (φ t - l t * (x t + y t) - g t * x t) * x t + 2 * (g t * x t - w t * y t) * y t
          - K * (x t ^ 2 + y t ^ 2) ≤ ε ^ 2 := by
        have b1 : 2 * φ t * x t ≤ φ t ^ 2 + x t ^ 2 := by nlinarith [sq_nonneg (φ t - x t)]
        have b2 : -(2 * l t * (x t * y t)) ≤ l t * (x t ^ 2 + y t ^ 2) := by
          nlinarith [mul_nonneg hl0 (sq_nonneg (x t + y t))]
        have b3 : 2 * g t * (x t * y t) ≤ g t * (x t ^ 2 + y t ^ 2) := by
          nlinarith [mul_nonneg hg0 (sq_nonneg (x t - y t))]
        have n : 0 ≤ x t ^ 2 + y t ^ 2 := by positivity
        have b4 := mul_le_mul_of_nonneg_right hlC n
        have b5 := mul_le_mul_of_nonneg_right hgC n
        have b6 := mul_nonneg hl0 (sq_nonneg (x t))
        have b7 := mul_nonneg hg0 (sq_nonneg (x t))
        have b8 := mul_nonneg hw0 (sq_nonneg (y t))
        have b9 := mul_nonneg hC n
        rw [hK]; nlinarith
      have h2 := mul_le_mul_of_nonneg_right key e0.le
      have h3 : ε ^ 2 * Real.exp (-K * t) ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg _) e1
      nlinarith)
  simp only [h.x_zero, h.y_zero, mul_zero, add_zero, zero_mul, sub_zero, sub_nonneg] at H
  have h4 : (x a ^ 2 + y a ^ 2) ≤ ε ^ 2 * a * Real.exp (K * a) := by
    have h5 := mul_le_mul_of_nonneg_right H (Real.exp_pos (K * a)).le
    rwa [mul_assoc (_ + _), ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one, ← sq,
      ← sq] at h5
  refine h4.trans ?_
  have h6 : Real.exp (K * a) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ha.2 (by positivity))
  have h7 := mul_le_mul ha.2 h6 (Real.exp_pos _).le (ha.1.trans ha.2)
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ε)
  unfold sysConst; rw [← hK]; linarith

/-- A constant for `Sys.bound`. -/
noncomputable def sysBound (C T : ℝ) : ℝ := Real.sqrt (sysConst C T)

theorem Sys.bound {C T ε : ℝ} {g w l φ x y : ℝ → ℝ} (h : Sys g w l φ T x y) (hg : Rate C g)
    (hw : Rate C w) (hl : Rate C l) (hε : 0 ≤ ε) (hφ : ∀ᵐ t, t ∈ Ioo 0 T → |φ t| ≤ ε) {a : ℝ}
    (ha : a ∈ Icc 0 T) : |x a| ≤ sysBound C T * ε ∧ |y a| ≤ sysBound C T * ε := by
  have h1 := h.sq_bound hg hw hl hφ ha
  have hc : 0 ≤ sysConst C T := mul_nonneg (ha.1.trans ha.2) (Real.exp_pos _).le
  have h2 : (sysBound C T * ε) ^ 2 = sysConst C T * ε ^ 2 := by
    rw [mul_pow, sysBound, Real.sq_sqrt hc]
  have h3 : 0 ≤ sysBound C T * ε := mul_nonneg (Real.sqrt_nonneg _) hε
  constructor <;> refine abs_le_of_sq_le_sq ?_ h3 <;> rw [h2]
  · nlinarith [sq_nonneg (y a)]
  · nlinarith [sq_nonneg (x a)]

end SIRS.AgeStructure
