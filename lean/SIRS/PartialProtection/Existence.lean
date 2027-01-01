module

public import SIRS.InfectionAge.Existence
public import SIRS.PartialProtection.Statement

@[expose] public section

/-!
# Every start has exactly one course

The integral equation is solved for the pair of the two rates of infection, of the fully susceptible and of the partially
protected people. `Regular P A p z F J M`: `p`, `z`, `F` is a course, `J` is the rate of all infections, no fraction is negative,
and all functions are regular on the whole real line. `exists_regular` constructs it, `IsCourse.eqOn` is uniqueness.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtection

open SIRS.AgeStructure SIRS.InfectionAge

/-- The model with the same infectivity in `SIRS.InfectionAge`. Only the facts about its infectivity are used. -/
def Params.toAge (P : Params) : InfectionAge.Params := ⟨P.c, P.d, 0, P.lam⟩

variable {P : Params} {A : Start}

theorem Params.toAge_kernel (P : Params) (a : ℝ) : P.toAge.kernel a = P.lam a := by
  simp [InfectionAge.Params.kernel, Params.toAge]

theorem Params.toAge_R0 (P : Params) : P.toAge.R0 = P.R0 := by
  simp only [InfectionAge.Params.R0, P.toAge_kernel, Params.R0]

/-- The infectivity decays with the rate `c` at which full protection ends. -/
theorem Params.Valid.exists_decay (hP : P.Valid) : ∃ C, P.toAge.Decay C P.c := by
  obtain ⟨C, hC⟩ := hP.lam_le
  have e : P.toAge.kernel = P.lam := funext P.toAge_kernel
  refine ⟨|C|, abs_nonneg _, hP.c_pos, ?_, ?_, fun u hu => indicator_of_notMem (by simpa using hu) _, fun u hu => ?_⟩
  · rw [InfectionAge.Params.past, e]; exact hP.lam_measurable.indicator measurableSet_Ici
  · rw [InfectionAge.Params.past, e]; exact indicator_nonneg fun u hu => hP.lam_nonneg u hu
  · rw [InfectionAge.Params.past_of_nonneg hu, e, ← neg_mul]
    exact (hC u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

/-- A course that is regular on the whole real line. -/
structure Regular (P : Params) (A : Start) (p z F J : ℝ → ℝ) (M : ℝ) : Prop where
  course : IsCourse P A p z F
  p_cont : Continuous p
  z_cont : Continuous z
  J_meas : Measurable J
  J_bound : ∀ t, |J t| ≤ M
  J_eq : ∀ t, 0 ≤ t → J t = P.susceptibility (p t) (z t) * F t
  p_nonneg : ∀ t, 0 ≤ t → 0 ≤ p t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ z t
  x_nonneg : ∀ t, 0 ≤ t → 0 ≤ 1 - p t - z t
  F_nonneg : ∀ t, 0 ≤ t → 0 ≤ F t
  F_le : ∀ t, 0 ≤ t → F t ≤ M
  dp : ∀ T, 0 ≤ T → AEDeriv p (fun t => P.c * z t - P.d * p t - P.σ * F t * p t) 0 T
  dz : ∀ T, 0 ≤ T → AEDeriv z (fun t => J t - P.c * z t) 0 T

/-- How the two protected fractions depend on the rates of infection. -/
theorem stages_sub_le {c d z₀ p₀ t D : ℝ} {J J' I I' : ℝ → ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 ≤ t)
    (hJ : IntervalIntegrable J volume 0 t) (hJ' : IntervalIntegrable J' volume 0 t)
    (hI : IntervalIntegrable I volume 0 t) (hI' : IntervalIntegrable I' volume 0 t)
    (h1 : ∫ s in 0..t, |J s - J' s| ≤ D) (h2 : ∫ s in 0..t, |I s - I' s| ≤ D) :
    |relax c z₀ J t - relax c z₀ J' t| ≤ D ∧
      |relax d p₀ (fun s => c * relax c z₀ J s - I s) t - relax d p₀ (fun s => c * relax c z₀ J' s - I' s) t| ≤
        c * D / d + D := by
  have hD : 0 ≤ D := (intervalIntegral.integral_nonneg ht fun _ _ => abs_nonneg _).trans h1
  have hsub : ∀ {K : ℝ → ℝ}, IntervalIntegrable K volume 0 t → ∀ s ∈ Icc 0 t, IntervalIntegrable K volume 0 s :=
    fun hK s hs => hK.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2)
  have hz : ∀ s ∈ Icc 0 t, |relax c z₀ J s - relax c z₀ J' s| ≤ D := fun s hs =>
    ((relax_sub_le hs.1 hc.le (hsub hJ s hs) (hsub hJ' s hs)).trans
      (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ => abs_nonneg _) (hJ.sub hJ').abs)).trans h1
  have hr : ∀ {K : ℝ → ℝ}, IntervalIntegrable K volume 0 t →
      IntervalIntegrable (fun s => c * relax c z₀ K s) volume 0 t := fun hK => by
    have h := (relax_deriv (α := c) (y₀ := z₀) ht hK).continuousOn ht
    rw [← uIcc_of_le ht] at h
    exact h.intervalIntegrable.const_mul c
  refine ⟨hz t ⟨ht, le_rfl⟩, (abs_sub_le _ (relax d p₀ (fun s => c * relax c z₀ J' s - I s) t) _).trans (add_le_add ?_ ?_)⟩
  · refine relax_sub_le_of_le ht hd ((hr hJ).sub hI) ((hr hJ').sub hI) (by positivity) fun s hs => ?_
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hz s hs) hc.le
  · refine (relax_sub_le ht hd.le ((hr hJ').sub hI) ((hr hJ').sub hI')).trans (le_trans (le_of_eq ?_) h2)
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- How the force of infection depends on the rate of infections. -/
theorem force_sub_le {C κ t D : ℝ} {Q : InfectionAge.Params} (H : Q.Decay C κ) {J J' : ℝ → ℝ} (ht : 0 ≤ t)
    (hJ : IntervalIntegrable J volume 0 t) (hJ' : IntervalIntegrable J' volume 0 t) (h1 : ∫ s in 0..t, |J s - J' s| ≤ D) :
    |(∫ s in 0..t, Q.past (t - s) * J s) - ∫ s in 0..t, Q.past (t - s) * J' s| ≤ C * D := by
  have hmul : ∀ {J : ℝ → ℝ}, IntervalIntegrable J volume 0 t →
      IntervalIntegrable (fun s => Q.past (t - s) * J s) volume 0 t := fun hJ => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hJ ⊢
    exact hJ.bdd_mul (c := C) (H.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun s => by
        change ‖Q.past (t - s)‖ ≤ C
        rw [Real.norm_of_nonneg (H.nonneg _)]; exact H.le _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 H.C_nonneg)
  rw [← intervalIntegral.integral_sub (hmul hJ) (hmul hJ'), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (f := fun s => Q.past (t - s) * J s - Q.past (t - s) * J' s) ht
    (ae_of_all _ fun s _ => ?_) ((hJ.sub hJ').abs.const_mul C)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (H.nonneg _)]
  exact mul_le_mul_of_nonneg_right (H.le _) (abs_nonneg _)

theorem exists_regular (hP : P.Valid) (hA : A.Valid) : ∃ p z F J : ℝ → ℝ, ∃ M, Regular P A p z F J M := by
  obtain ⟨C, H⟩ := hP.exists_decay
  obtain ⟨C₀, hC₀⟩ := hA.F₀_bounded
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hσ := hP.σ_pos
  have hσ1 := hP.σ_lt_one
  have hC := H.C_nonneg
  set M := |C₀| + C * (1 + P.c / P.c) with hM
  have hM0 : 0 ≤ M := by positivity
  let T : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun v t => (v t).1 + (v t).2
  let Z : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun v => relax P.c A.z₀ (T v)
  let Y : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun v => relax P.d A.p₀ fun t => P.c * Z v t - (v t).2
  let N : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun v t => ∫ s, P.toAge.past (t - s) * (Ioi 0).indicator (T v) s
  let G : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun v t => A.F₀ t + N v t
  let Ψ : (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun v t =>
    (clip 1 (1 - Y v t - Z v t) * clip M (G v t), P.σ * (clip 1 (Y v t) * clip M (G v t)))
  have hv1 : ∀ {v : ℝ → ℝ × ℝ}, (∀ t, ‖v t‖ ≤ M) → ∀ t, |(v t).1| ≤ M := fun hb t => (norm_fst_le _).trans (hb t)
  have hv2 : ∀ {v : ℝ → ℝ × ℝ}, (∀ t, ‖v t‖ ≤ M) → ∀ t, |(v t).2| ≤ M := fun hb t => (norm_snd_le _).trans (hb t)
  have hTm : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → Measurable (T v) := fun hv => hv.fst.add hv.snd
  have hTb : ∀ {v : ℝ → ℝ × ℝ}, (∀ t, ‖v t‖ ≤ M) → ∀ t, |T v t| ≤ 2 * M := fun hb t => by
    have := (abs_add_le _ _).trans (add_le_add (hv1 hb t) (hv2 hb t))
    simp only [T]; linarith
  have hii : ∀ {J : ℝ → ℝ} {B : ℝ}, Measurable J → (∀ t, |J t| ≤ B) → ∀ a b, IntervalIntegrable J volume a b := by
    intro J B hJ hb a b
    rcases le_total a b with h | h
    · exact intervalIntegrable_of_bounded hJ h fun t _ => hb t
    · exact (intervalIntegrable_of_bounded hJ h fun t _ => hb t).symm
  have hTi : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → ∀ a b, IntervalIntegrable (T v) volume a b :=
    fun hv hb => hii (hTm hv) (hTb hb)
  have hIi : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → ∀ a b, IntervalIntegrable (fun t => (v t).2) volume a b :=
    fun hv hb => hii hv.snd (hv2 hb)
  have hZc : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → Continuous (Z v) := fun hv hb =>
    relax_continuous (hTi hv hb)
  have hYi : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → ∀ a b,
      IntervalIntegrable (fun t => P.c * Z v t - (v t).2) volume a b := fun hv hb a b =>
    (((hZc hv hb).const_mul P.c).intervalIntegrable a b).sub (hIi hv hb a b)
  have hYc : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → Continuous (Y v) := fun hv hb =>
    relax_continuous (hYi hv hb)
  have hNc : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → Continuous (N v) := fun {v} hv hb =>
    (uniformContinuous_conv H.integrable ((hTm hv).indicator measurableSet_Ioi).aestronglyMeasurable (M := 2 * M) fun s => by
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hs]; exact hTb hb s
      · rw [indicator_of_notMem hs, abs_zero]; positivity).continuous
  have hNe : ∀ (v : ℝ → ℝ × ℝ) {t : ℝ}, 0 ≤ t → N v t = ∫ s in 0..t, P.toAge.past (t - s) * T v s := fun v t ht =>
    (conv_eq H.neg (T v) ht).symm
  have hGm : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → Measurable (G v) := fun hv hb =>
    hA.F₀_measurable.add (hNc hv hb).measurable
  have hclip : ∀ M' : ℝ, Continuous (clip M') := fun M' => by unfold clip; fun_prop
  have hcl : ∀ (x y : ℝ), 0 ≤ clip 1 x * clip M y ∧ clip 1 x * clip M y ≤ M := fun x y => by
    have h4 := clip_mem hM0 y
    have h5 := clip_mem zero_le_one x
    exact ⟨mul_nonneg h5.1 h4.1, (mul_le_of_le_one_left h4.1 h5.2).trans h4.2⟩
  have hcl' : ∀ (x y : ℝ), 0 ≤ P.σ * (clip 1 x * clip M y) ∧ P.σ * (clip 1 x * clip M y) ≤ M := fun x y =>
    ⟨mul_nonneg hσ.le (hcl x y).1, (mul_le_of_le_one_left (hcl x y).1 hσ1.le).trans (hcl x y).2⟩
  have hcd : ∀ x y x' y' : ℝ, |clip 1 x * clip M y - clip 1 x' * clip M y'| ≤ M * |x - x'| + |y - y'| := fun x y x' y' => by
    have h4 := clip_mem hM0 y
    have h5 := clip_mem zero_le_one x'
    exact (abs_mul_sub_mul_le (M := M) (by rw [abs_of_nonneg h4.1]; exact h4.2) (by rw [abs_of_nonneg h5.1]; exact h5.2)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (clip_lip _ _ _) hM0) (clip_lip _ _ _))
  -- the difference of two courses
  have hlip : ∀ v v' : ℝ → ℝ × ℝ, Measurable v → Measurable v' → (∀ t, ‖v t‖ ≤ M) → (∀ t, ‖v' t‖ ≤ M) → ∀ t, 0 ≤ t →
      ‖Ψ v t - Ψ v' t‖ ≤ 2 * (M * (2 + P.c / P.d) + C) * ∫ s in 0..t, ‖v s - v' s‖ := by
    intro v v' hv hv' hb hb' t ht
    set D := 2 * ∫ s in 0..t, ‖v s - v' s‖ with hD
    have hn : IntervalIntegrable (fun s => ‖v s - v' s‖) volume 0 t :=
      (intervalIntegrable_of_bounded (hv.sub hv') ht (M := M + M) fun s _ =>
        (norm_sub_le _ _).trans (add_le_add (hb s) (hb' s))).norm
    have hn0 : 0 ≤ ∫ s in 0..t, ‖v s - v' s‖ := intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
    have hD0 : 0 ≤ D := by positivity
    have g1 : ∀ s, |(v s).1 - (v' s).1| ≤ ‖v s - v' s‖ := fun s => norm_fst_le (v s - v' s)
    have g2 : ∀ s, |(v s).2 - (v' s).2| ≤ ‖v s - v' s‖ := fun s => norm_snd_le (v s - v' s)
    have h1 : ∫ s in 0..t, |T v s - T v' s| ≤ D := by
      rw [hD, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht ((hTi hv hb 0 t).sub (hTi hv' hb' 0 t)).abs (hn.const_mul 2) fun s _ => ?_
      have e : T v s - T v' s = ((v s).1 - (v' s).1) + ((v s).2 - (v' s).2) := by simp only [T]; ring
      rw [e]
      linarith [abs_add_le ((v s).1 - (v' s).1) ((v s).2 - (v' s).2), g1 s, g2 s]
    have h2 : ∫ s in 0..t, |(v s).2 - (v' s).2| ≤ D := by
      refine (intervalIntegral.integral_mono_on ht ((hIi hv hb 0 t).sub (hIi hv' hb' 0 t)).abs hn fun s _ => g2 s).trans ?_
      linarith
    obtain ⟨h3, h4⟩ := stages_sub_le (z₀ := A.z₀) (p₀ := A.p₀) hc hd ht (hTi hv hb 0 t) (hTi hv' hb' 0 t) (hIi hv hb 0 t)
      (hIi hv' hb' 0 t) h1 h2
    have h5 : |G v t - G v' t| ≤ C * D := by
      simp only [G]
      rw [add_sub_add_left_eq_sub, hNe v ht, hNe v' ht]
      exact force_sub_le H ht (hTi hv hb 0 t) (hTi hv' hb' 0 t) h1
    have h6 : |1 - Y v t - Z v t - (1 - Y v' t - Z v' t)| ≤ P.c * D / P.d + D + D := by
      have e : 1 - Y v t - Z v t - (1 - Y v' t - Z v' t) = -(Y v t - Y v' t) - (Z v t - Z v' t) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      exact add_le_add h4 h3
    have e : 2 * (M * (2 + P.c / P.d) + C) * ∫ s in 0..t, ‖v s - v' s‖ = M * (P.c * D / P.d + D + D) + C * D := by
      rw [hD]; ring
    rw [e]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact (hcd _ _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_left h6 hM0) h5)
    · change |P.σ * _ - P.σ * _| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos hσ]
      refine (mul_le_of_le_one_left (abs_nonneg _) hσ1.le).trans ((hcd _ _ _ _).trans
        (add_le_add (mul_le_mul_of_nonneg_left (h4.trans ?_) hM0) h5))
      linarith
  obtain ⟨v, hv, hb, hfix⟩ := exists_volterra (E := ℝ × ℝ) (Ψ := Ψ) (M := M) (by positivity)
    (fun v hv hb => by
      have m1 := ((hclip 1).measurable.comp ((continuous_const (y := (1 : ℝ))).sub (hYc hv hb) |>.sub (hZc hv hb)).measurable)
      have m2 := (hclip 1).measurable.comp (hYc hv hb).measurable
      have m3 := (hclip M).measurable.comp (hGm hv hb)
      exact (m1.mul m3).prodMk ((m2.mul m3).const_mul P.σ))
    (fun v _ _ t => norm_prod_le_iff.2 ⟨by
      rw [Real.norm_of_nonneg (hcl _ _).1]; exact (hcl _ _).2, by
      rw [Real.norm_of_nonneg (hcl' _ _).1]; exact (hcl' _ _).2⟩) hlip hM0
  -- nothing was cut off
  have f1 : ∀ t, 0 ≤ t → (v t).1 = clip 1 (1 - Y v t - Z v t) * clip M (G v t) := fun t ht => congrArg Prod.fst (hfix t ht)
  have f2 : ∀ t, 0 ≤ t → (v t).2 = P.σ * (clip 1 (Y v t) * clip M (G v t)) := fun t ht => congrArg Prod.snd (hfix t ht)
  have hT0 : ∀ t, 0 ≤ t → 0 ≤ T v t := fun t ht => by
    simp only [T]; rw [f1 t ht, f2 t ht]; exact add_nonneg (hcl _ _).1 (hcl' _ _).1
  have hz0 : ∀ t, 0 ≤ t → 0 ≤ Z v t := fun t ht => relax_nonneg ht hA.z₀_nonneg fun s hs => hT0 s hs.1
  have hdz : ∀ S, 0 ≤ S → AEDeriv (Z v) (fun t => T v t - P.c * Z v t) 0 S := fun S hS => relax_deriv hS (hTi hv hb _ _)
  have hdy : ∀ S, 0 ≤ S → AEDeriv (Y v) (fun t => P.c * Z v t - (v t).2 - P.d * Y v t) 0 S := fun S hS =>
    relax_deriv hS (hYi hv hb _ _)
  have hy0 : ∀ t, 0 ≤ t → 0 ≤ Y v t := fun t ht => by
    refine AEDeriv.nonneg_of_neg (hdy t ht) ht (K := 0) (ae_of_all _ fun s hs hneg => ?_) ?_
    · have h1 : (v s).2 = 0 := by rw [f2 s hs.1.le, clip_neg hneg.le, zero_mul, mul_zero]
      have h2 := mul_nonneg hc.le (hz0 s hs.1.le)
      have h3 := mul_neg_of_pos_of_neg hd hneg
      rw [h1]; linarith
    · simp only [Y, relax_zero]; exact hA.p₀_nonneg
  have hS0 : ∀ t, 0 ≤ t → 0 ≤ 1 - Y v t - Z v t := fun t ht => by
    have hdS := ((AEDeriv.const 1 0 t).sub (hdy t ht)).sub (hdz t ht)
    refine AEDeriv.nonneg_of_neg (f := fun t => 1 - Y v t - Z v t) hdS ht (K := 0) (ae_of_all _ fun s hs hneg => ?_) ?_
    · have h1 : (v s).1 = 0 := by rw [f1 s hs.1.le, clip_neg hneg.le, zero_mul]
      have h3 := mul_nonneg hd.le (hy0 s hs.1.le)
      simp only [T]
      rw [h1]
      linarith
    · simp only [Y, Z, relax_zero]; linarith [hA.sum_le_one]
  have hG : ∀ t, 0 ≤ t → 0 ≤ G v t ∧ G v t ≤ M := fun t ht => by
    simp only [G]
    rw [hNe v ht]
    refine ⟨add_nonneg (hA.F₀_nonneg t ht) (intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (H.nonneg _) (hT0 s hs.1)), add_le_add ((hC₀ t ht).trans (le_abs_self _)) ?_⟩
    exact force_bound H ht hc.le (hTi hv hb _ _) (fun s hs => hT0 s hs.1) (hdz t ht)
      (fun s hs => ⟨hz0 s hs.1, by linarith [hS0 s hs.1, hy0 s hs.1]⟩)
      (past_mul_integrable H (hTm hv) ht fun s _ => hTb hb s)
  have e2 : ∀ t, 0 ≤ t → (v t).2 = P.σ * G v t * Y v t := fun t ht => by
    rw [f2 t ht, clip_eq (hy0 t ht) (by linarith [hS0 t ht, hz0 t ht]), clip_eq (hG t ht).1 (hG t ht).2]; ring
  have hJeq : ∀ t, 0 ≤ t → T v t = P.susceptibility (Y v t) (Z v t) * G v t := fun t ht => by
    simp only [T]
    rw [e2 t ht, f1 t ht, clip_eq (hS0 t ht) (by linarith [hy0 t ht, hz0 t ht]), clip_eq (hG t ht).1 (hG t ht).2,
      Params.susceptibility]
    ring
  have hdy' : ∀ S, 0 ≤ S → AEDeriv (Y v) (fun t => P.c * Z v t - P.d * Y v t - P.σ * G v t * Y v t) 0 S := fun S hS =>
    (hdy S hS).congr' (ae_of_all _ fun t ht => by rw [e2 t ht.1.le]; ring)
  refine ⟨Y v, Z v, G v, T v, 2 * M, ⟨(hYc hv hb).continuousOn, (hZc hv hb).continuousOn, hGm hv hb,
    fun T => ⟨M, fun t ht => by rw [abs_of_nonneg (hG t ht.1).1]; exact (hG t ht.1).2⟩, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩, hYc hv hb, hZc hv hb, hTm hv, hTb hb, hJeq, hy0, hz0, hS0, fun t ht => (hG t ht).1,
    fun t ht => (hG t ht).2.trans (by linarith), hdy', hdz⟩
  · rw [(hdy' t ht).integral_eq ht]
    simp only [Y, relax_zero]; ring
  · have h1 := (hdz t ht).integral_eq ht
    have h2 : ∫ s in 0..t, (P.susceptibility (Y v s) (Z v s) * G v s - P.c * Z v s) = ∫ s in 0..t, (T v s - P.c * Z v s) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs
        simp only [hJeq s hs.1]
    rw [h2, h1]
    simp only [Z, relax_zero]; ring
  · have h1 := H.past_integral (T v) ht
    simp only [P.toAge_kernel] at h1
    have h2 : G v t = A.F₀ t + N v t := rfl
    rw [h2, hNe v ht, ← h1]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hJeq s hs.1]

/-- Uniqueness. -/
theorem IsCourse.eqOn (hP : P.Valid) {p z F p' z' F' : ℝ → ℝ} (h : IsCourse P A p z F) (h' : IsCourse P A p' z' F') :
    EqOn p' p (Ici 0) ∧ EqOn z' z (Ici 0) ∧ EqOn F' F (Ici 0) := by
  obtain ⟨C, H⟩ := hP.exists_decay
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hσ := hP.σ_pos
  have hσ1 := hP.σ_lt_one
  have hC := H.C_nonneg
  -- facts about one course
  have key : ∀ {p z F : ℝ → ℝ}, IsCourse P A p z F → ∀ T, 0 ≤ T →
      IntervalIntegrable (fun s => P.susceptibility (p s) (z s) * F s) volume 0 T ∧
      IntervalIntegrable (fun s => P.σ * F s * p s) volume 0 T ∧
      z T = relax P.c A.z₀ (fun s => P.susceptibility (p s) (z s) * F s) T ∧
      p T = relax P.d A.p₀ (fun s => P.c * relax P.c A.z₀ (fun s => P.susceptibility (p s) (z s) * F s) s -
        P.σ * F s * p s) T ∧
      ∃ B ≥ 0, ∀ s ∈ Icc 0 T, |P.susceptibility (p s) (z s)| ≤ B ∧ |p s| ≤ B := by
    intro p z F h T hT
    have hz' : ∀ T, 0 ≤ T → IntervalIntegrable (fun s => P.susceptibility (p s) (z s) * F s) volume 0 T ∧
        IntervalIntegrable (fun s => P.σ * F s * p s) volume 0 T ∧ ContinuousOn p (uIcc 0 T) ∧ ContinuousOn z (uIcc 0 T) ∧
        z T = relax P.c A.z₀ (fun s => P.susceptibility (p s) (z s) * F s) T := by
      intro T hT
      have hsub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
      have hy := h.p_continuous.mono hsub
      have hz := h.z_continuous.mono hsub
      obtain ⟨B, hB⟩ := h.F_bounded T
      have hF : IntervalIntegrable F volume 0 T := intervalIntegrable_of_bounded h.F_measurable hT hB
      have hJ : IntervalIntegrable (fun s => P.susceptibility (p s) (z s) * F s) volume 0 T :=
        hF.continuousOn_mul (((continuousOn_const.sub hy).sub hz).add (continuousOn_const.mul hy))
      have hI : IntervalIntegrable (fun s => P.σ * F s * p s) volume 0 T := (hF.const_mul P.σ).mul_continuousOn hy
      have hz1 : IntervalIntegrable (fun s => P.c * z s) volume 0 T := (hz.intervalIntegrable).const_mul _
      refine ⟨hJ, hI, hy, hz, eq_relax hT hJ ?_ ?_⟩
      · refine (((AEDeriv.const A.z₀ 0 T).add (AEDeriv.integral (hJ.sub hz1) hT)).congr_fun hT fun t ht =>
          (h.z_eq t ht.1).symm).congr_deriv fun t => by simp
      · simpa using h.z_eq 0 le_rfl
    obtain ⟨hJ, hI, hy, hz, e1⟩ := hz' T hT
    have hy1 : IntervalIntegrable (fun s => P.d * p s) volume 0 T := (hy.intervalIntegrable).const_mul _
    have hz1 : IntervalIntegrable (fun s => P.c * z s) volume 0 T := (hz.intervalIntegrable).const_mul _
    have e3 : ∀ s ∈ uIcc 0 T, P.c * z s - P.σ * F s * p s =
        P.c * relax P.c A.z₀ (fun s => P.susceptibility (p s) (z s) * F s) s - P.σ * F s * p s := fun s hs => by
      rw [uIcc_of_le hT] at hs
      rw [(hz' s hs.1).2.2.2.2]
    have e2 : p T = relax P.d A.p₀ (fun s => P.c * z s - P.σ * F s * p s) T := by
      refine eq_relax hT (hz1.sub hI) ?_ ?_
      · refine (((AEDeriv.const A.p₀ 0 T).add (AEDeriv.integral ((hz1.sub hy1).sub hI) hT)).congr_fun hT fun t ht =>
          (h.p_eq t ht.1).symm).congr_deriv fun t => by ring
      · simpa using h.p_eq 0 le_rfl
    refine ⟨hJ, hI, e1, ?_, ?_⟩
    · rw [e2, relax, relax]
      congr 2
      exact intervalIntegral.integral_congr fun s hs => by simp only [e3 s hs]
    · rw [uIcc_of_le hT] at hy hz
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (((continuousOn_const (c := (1 : ℝ))).sub hy |>.sub hz).add ((continuousOn_const (c := P.σ)).mul hy))
      obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
      refine ⟨max (max B B') 0, le_max_right _ _, fun s hs => ⟨(hB s hs).trans ?_, (hB' s hs).trans ?_⟩⟩
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
  have hzero : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T,
      |P.susceptibility (p t) (z t) * F t - P.susceptibility (p' t) (z' t) * F' t| + |P.σ * F t * p t - P.σ * F' t * p' t| = 0 := by
    intro T hT
    obtain ⟨hJ, hI, -⟩ := key h T hT
    obtain ⟨hJ', hI', -, -, B', hB'0, hB'⟩ := key h' T hT
    obtain ⟨B, hB⟩ := h.F_bounded T
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
    have d1 := (hJ.sub hJ').abs
    have d2 := (hI.sub hI').abs
    refine fun t ht => eq_zero_of_le_integral (w := fun t => |P.susceptibility (p t) (z t) * F t -
      P.susceptibility (p' t) (z' t) * F' t| + |P.σ * F t * p t - P.σ * F' t * p' t|)
      (L := 2 * ((P.c / P.d + 2) * B + B' * C)) (d1.add d2) (fun _ _ => by positivity) (fun t ht => ?_) ht
    have hst : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have c1 := d1.mono_set hst
    have c2 := d2.mono_set hst
    set D := ∫ s in 0..t, (|P.susceptibility (p s) (z s) * F s - P.susceptibility (p' s) (z' s) * F' s| +
      |P.σ * F s * p s - P.σ * F' s * p' s|) with hD
    have h1 : ∫ s in 0..t, |P.susceptibility (p s) (z s) * F s - P.susceptibility (p' s) (z' s) * F' s| ≤ D :=
      intervalIntegral.integral_mono_on ht.1 c1 (c1.add c2) fun s _ => le_add_of_nonneg_right (abs_nonneg _)
    have h2 : ∫ s in 0..t, |P.σ * F s * p s - P.σ * F' s * p' s| ≤ D :=
      intervalIntegral.integral_mono_on ht.1 c2 (c1.add c2) fun s _ => le_add_of_nonneg_left (abs_nonneg _)
    have hD0 : 0 ≤ D := (intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _).trans h1
    obtain ⟨j1, i1, e1, e2, -⟩ := key h t ht.1
    obtain ⟨j2, i2, e1', e2', -⟩ := key h' t ht.1
    obtain ⟨h3, h4⟩ := stages_sub_le (z₀ := A.z₀) (p₀ := A.p₀) hc hd ht.1 j1 j2 i1 i2 h1 h2
    rw [← e1, ← e1'] at h3
    rw [← e2, ← e2'] at h4
    have h5 : |F t - F' t| ≤ C * D := by
      have q1 := H.past_integral (fun s => P.susceptibility (p s) (z s) * F s) ht.1
      have q2 := H.past_integral (fun s => P.susceptibility (p' s) (z' s) * F' s) ht.1
      simp only [P.toAge_kernel] at q1 q2
      rw [h.F_eq t ht.1, h'.F_eq t ht.1, add_sub_add_left_eq_sub, q1, q2]
      exact force_sub_le H ht.1 j1 j2 h1
    have gen : ∀ a a' E : ℝ, |a - a'| ≤ E → |a'| ≤ B' → |a * F t - a' * F' t| ≤ E * B + B' * (C * D) := by
      intro a a' E g1 g2
      have e : a * F t - a' * F' t = (a - a') * F t + a' * (F t - F' t) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul g1 (hB t ht) (abs_nonneg _) ((abs_nonneg _).trans g1))
        (mul_le_mul g2 h5 (abs_nonneg _) hB'0)
    have h6 : |P.susceptibility (p t) (z t) - P.susceptibility (p' t) (z' t)| ≤ P.c * D / P.d + D + D := by
      have e : P.susceptibility (p t) (z t) - P.susceptibility (p' t) (z' t) =
          -((1 - P.σ) * (p t - p' t)) - (z t - z' t) := by unfold Params.susceptibility; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 1 - P.σ)]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h4) h3
    have h7 := gen _ _ _ h6 (hB' t ht).1
    have h8 : |P.σ * F t * p t - P.σ * F' t * p' t| ≤ (P.c * D / P.d + D + D) * B + B' * (C * D) := by
      have e : P.σ * F t * p t - P.σ * F' t * p' t = P.σ * (p t * F t - p' t * F' t) := by ring
      rw [e, abs_mul, abs_of_pos hσ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hσ1.le).trans (gen _ _ _ (h4.trans (by linarith)) (hB' t ht).2)
    calc _ ≤ _ := add_le_add h7 h8
      _ = _ := by ring
  have hsum : ∀ {a b : ℝ}, |a| + |b| = 0 → a = 0 ∧ b = 0 := fun {a b} h => by
    have h1 := abs_nonneg a
    have h2 := abs_nonneg b
    exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  have hJJ : ∀ t, 0 ≤ t → ∀ s ∈ uIcc 0 t, P.susceptibility (p' s) (z' s) * F' s = P.susceptibility (p s) (z s) * F s ∧
      P.σ * F' s * p' s = P.σ * F s * p s := fun t ht s hs => by
    rw [uIcc_of_le ht] at hs
    have := hsum (hzero t ht s hs)
    exact ⟨(sub_eq_zero.1 this.1).symm, (sub_eq_zero.1 this.2).symm⟩
  have hrr : ∀ t, 0 ≤ t → relax P.c A.z₀ (fun s => P.susceptibility (p' s) (z' s) * F' s) t =
      relax P.c A.z₀ (fun s => P.susceptibility (p s) (z s) * F s) t := fun t ht => by
    rw [relax, relax]
    congr 2
    exact intervalIntegral.integral_congr fun s hs => by simp only [(hJJ t ht s hs).1]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [(key h t ht).2.2.2.1, (key h' t ht).2.2.2.1, relax, relax]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' := hs
    rw [uIcc_of_le ht] at hs'
    simp only [hrr s hs'.1, (hJJ t ht s hs).2]
  · rw [(key h t ht).2.2.1, (key h' t ht).2.2.1]
    exact hrr t ht
  · rw [h.F_eq t ht, h'.F_eq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun s hs => by simp only [(hJJ t ht s hs).1]

end SIRS.PartialProtection
