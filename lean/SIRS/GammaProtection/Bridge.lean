module

public import SIRS.GammaProtection.Convergence
public import SIRS.GammaProtection.GammaLaw
public import SIRS.GammaProtection.Statement
public import SIRS.FixedProtection.Compare

@[expose] public section

/-!
# From the statement to the regular courses

Every course in the sense of `Statement.lean` is the one constructed in `Existence.lean`. Also the constant past and the values of
the gamma distribution of shape `1` and `2`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SIRS.GammaProtection

open SIRS.FixedProtection SIRS.ProtectionSpread SIRS.AgeStructure SIRS.InfectionAge

/-- The infectivity, set to `0` before the infection. -/
noncomputable def cut (lam : ℝ → ℝ) : ℝ → ℝ := (Ici 0).indicator lam

theorem cut_eq {lam : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) : cut lam u = lam u := indicator_of_mem (show u ∈ Ici 0 from hu) _
theorem cut_neg {lam : ℝ → ℝ} {u : ℝ} (hu : u < 0) : cut lam u = 0 := indicator_of_notMem (show u ∉ Ici 0 from not_le.2 hu) _

theorem integral_cut (lam : ℝ → ℝ) : ∫ u, cut lam u = R0 lam := by
  rw [cut, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, R0]

variable {k r : ℝ} {lam J₀ : ℝ → ℝ}

theorem still_of_nonneg {u : ℝ} (hu : 0 ≤ u) : still k r u = stillProtected (gammaMeasure k r) u := cut_eq hu

theorem stillProtected_measurable (hk : 0 < k) (hr : 0 < r) : Measurable (stillProtected (gammaMeasure k r)) := by
  have := isProbabilityMeasure_gammaMeasure hk hr
  exact Antitone.measurable fun a b hab => measureReal_mono (Ioi_subset_Ioi hab)

/-- The infectivity decays like the protection. -/
theorem infectivity {C : ℝ} (L : Law (dens k r) (still k r) (k / r) C (r / 2))
    (hl : IsInfectivity (stillProtected (gammaMeasure k r)) lam) :
    ∃ B ≥ 0, (∀ u, cut lam u ≤ B * still k r u) ∧ Decays (cut lam) (B * C) (r / 2) := by
  obtain ⟨B₀, hB₀⟩ := hl.le
  have h1 : ∀ u, cut lam u ≤ max B₀ 0 * still k r u := fun u => by
    rcases le_or_gt 0 u with hu | hu
    · rw [cut_eq hu]
      refine (hB₀ u hu).trans ?_
      rw [← still_of_nonneg hu]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (L.P_nonneg u)
    · rw [cut_neg hu, L.P_neg u hu, mul_zero]
  refine ⟨max B₀ 0, le_max_right _ _, h1, hl.measurable.indicator measurableSet_Ici,
    indicator_nonneg fun u hu => hl.nonneg u hu, fun u hu => cut_neg hu, fun u hu => ?_, L.κ_pos⟩
  rw [mul_assoc]
  exact (h1 u).trans (mul_le_mul_of_nonneg_left (L.P_exp u hu) (le_max_right _ _))

/-- A regular course is a course, and there is no other one. -/
theorem Regular.isCourse {C B M C' : ℝ} {j S F : ℝ → ℝ} (R : Regular (still k r) (cut lam) j S F B M)
    (L : Law (dens k r) (still k r) (k / r) C (r / 2)) (H : Decays (cut lam) C' (r / 2)) (hj : ∀ u < 0, j u = J₀ u) :
    IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S F := by
  have key : ∀ {q q' : ℝ → ℝ}, Integrable q → (∀ u < 0, q u = 0) → (∀ u, 0 ≤ u → q u = q' u) → ∀ t, 0 ≤ t →
      conv q j t = (∫ u in Iio 0, q' (t - u) * J₀ u) + ∫ s in 0..t, q' (t - s) * (S s * F s) := by
    intro q q' hq h0 he t ht
    rw [conv_split h0 hq R.j_meas R.j_abs ht]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
      have hu' : u < 0 := hu
      simp only [he (t - u) (by linarith), hj u hu]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      simp only [he (t - s) (by linarith [hs.2]), R.j_eq s hs.1]
  refine ⟨(R.S_uc L).continuous.continuousOn, (R.F_uc H).continuous.measurable, fun b => ⟨B, fun t ht => ?_⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [abs_of_nonneg (R.F_nonneg H t)]; exact R.F_le L H ht.1
  · rw [R.S_eq t, key L.P_int L.P_neg (fun u hu => still_of_nonneg hu) t ht]; ring
  · rw [R.F_eq t, key H.integrable H.neg (fun u hu => cut_eq hu) t ht]

/-- Two courses with the same past are equal. -/
theorem course_unique (hk : 0 < k) (hr : 0 < r) (hl : IsInfectivity (stillProtected (gammaMeasure k r)) lam)
    {S F S' F' : ℝ → ℝ} (h : IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S F)
    (h' : IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S' F') : EqOn S' S (Ici 0) ∧ EqOn F' F (Ici 0) := by
  have := isProbabilityMeasure_gammaMeasure hk hr
  have hQ : ∀ a, |stillProtected (gammaMeasure k r) a| ≤ 1 := fun a => by
    rw [stillProtected, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  obtain ⟨C, hC⟩ := hl.le
  refine uniqueCourse _ lam (stillProtected_measurable hk hr) hl.measurable ⟨1, fun a _ => hQ a⟩ ⟨|C|, fun a ha => ?_⟩
    J₀ S F S' F' h h'
  rw [abs_of_nonneg (hl.nonneg a ha)]
  refine (hC a ha).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg C) (hQ a)

/-- Every admissible past has a regular course. -/
theorem past_regular {C : ℝ} (L : Law (dens k r) (still k r) (k / r) C (r / 2))
    (hl : IsInfectivity (stillProtected (gammaMeasure k r)) lam) (hJ : IsPast (stillProtected (gammaMeasure k r)) J₀) :
    ∃ (j S F : ℝ → ℝ) (B M C' : ℝ), Regular (still k r) (cut lam) j S F B M ∧ Decays (cut lam) C' (r / 2) ∧
      ∀ u < 0, j u = J₀ u := by
  obtain ⟨B, hB, hg, H⟩ := infectivity L hl
  obtain ⟨D, hD⟩ := hJ.bounded
  obtain ⟨j, S, F, R, hj⟩ := exists_regular L H hB hg hJ.measurable hJ.nonneg hD (by
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Iio fun u hu => ?_) hJ.protected_le_one
    have hu' : u < 0 := hu
    simp only [still_of_nonneg (show 0 ≤ -u by linarith)])
  exact ⟨j, S, F, B, _, _, R, H, hj⟩

/-- If the past contains infection, the force of infection is positive at some positive time. -/
theorem Regular.exists_F_pos {C' B M : ℝ} {j S F : ℝ → ℝ} (R : Regular (still k r) (cut lam) j S F B M)
    (H : Decays (cut lam) C' (r / 2)) (hj : ∀ u < 0, j u = J₀ u) (hI : Infected lam J₀) : ∃ p > 0, 0 < F p := by
  by_contra! hno
  refine hI ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have h1 := hno t ht
  rw [R.F_eq t, conv_split H.neg H.integrable R.j_meas R.j_abs ht'.le] at h1
  have h2 : 0 ≤ ∫ s in 0..t, cut lam (t - s) * j s :=
    intervalIntegral.integral_nonneg ht'.le fun s _ => mul_nonneg (H.nonneg _) (R.j_nonneg s)
  have h3 : 0 ≤ ∫ u in Iio 0, cut lam (t - u) * j u :=
    setIntegral_nonneg measurableSet_Iio fun u _ => mul_nonneg (H.nonneg _) (R.j_nonneg u)
  have h4 : ∫ u in Iio 0, cut lam (t - u) * j u = ∫ u in Iio 0, lam (t - u) * J₀ u := by
    refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
    have hu' : u < 0 := hu
    simp only [cut_eq (show 0 ≤ t - u by linarith), hj u hu]
  rw [← h4]; linarith

/-! ## The constant past -/

/-- For a constant number `c` of infections per unit of time, the sum over all earlier infections. -/
theorem constant_split {q q' : ℝ → ℝ} (hq : Integrable q) (h0 : ∀ u < 0, q u = 0) (he : ∀ u, 0 ≤ u → q u = q' u) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : c * ∫ u, q u = (∫ u in Iio 0, q' (t - u) * c) + ∫ s in 0..t, q' (t - s) * c := by
  have h1 := conv_split (x := fun _ => c) h0 hq measurable_const (fun _ => le_refl |c|) ht
  rw [conv, integral_mul_const, integral_kernel] at h1
  rw [mul_comm, h1]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
    have hu' : u < 0 := hu
    simp only [he (t - u) (by linarith)]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [he (t - s) (by linarith [hs.2])]

theorem constant_past {C : ℝ} (L : Law (dens k r) (still k r) (k / r) C (r / 2)) (c : ℝ) :
    ∫ u in Iio 0, stillProtected (gammaMeasure k r) (-u) * c = c * (k / r) := by
  have h1 := constant_split L.P_int L.P_neg (fun u hu => still_of_nonneg hu) c le_rfl
  rw [L.P_integral, intervalIntegral.integral_same, add_zero] at h1
  simp only [zero_sub] at h1
  exact h1.symm

theorem constant_isPast {C c : ℝ} (L : Law (dens k r) (still k r) (k / r) C (r / 2)) (hc : 0 ≤ c) (hc1 : c * (k / r) ≤ 1) :
    IsPast (stillProtected (gammaMeasure k r)) fun _ => c :=
  ⟨measurable_const, fun _ _ => hc, ⟨c, fun _ _ => le_rfl⟩, by rw [constant_past L]; exact hc1⟩

theorem constant_infected {C c : ℝ} (L : Law (dens k r) (still k r) (k / r) C (r / 2))
    (hl : IsInfectivity (stillProtected (gammaMeasure k r)) lam) (hR : 0 < R0 lam) (hc : 0 < c) : Infected lam fun _ => c := by
  intro h0
  obtain ⟨B, hB, -, H⟩ := infectivity L hl
  have hC' := H.C_nonneg
  set C' := B * C
  set δ := R0 lam / (C' + 1) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  -- a time before `δ` at which the past exerts no force of infection
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Ioo 0 δ, ∫ u in Iio 0, lam (t - u) * c = 0 := by
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo 0 δ), t ∈ Ioo 0 δ ∧ ∫ u in Iio 0, lam (t - u) * c = 0 :=
      (ae_restrict_mem measurableSet_Ioo).and (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) h0)
    have : NeZero (volume.restrict (Ioo 0 δ)) := ⟨by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; simp [hδ0]⟩
    exact h1.exists
  have h1 := constant_split H.integrable H.neg (fun u hu => cut_eq hu) c ht.1.le
  rw [ht0, zero_add, integral_cut] at h1
  have h2 : ∫ s in 0..t, lam (t - s) * c ≤ ∫ s in 0..t, C' * c := by
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    refine integral_mono_of_nonneg ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (hl.nonneg _ (by linarith [hs.2])) hc.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h3 := H.le (t - s)
      rw [cut_eq (show 0 ≤ t - s by linarith [hs.2])] at h3
      exact mul_le_mul_of_nonneg_right h3 hc.le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← h1] at h2
  have h3 : R0 lam ≤ t * C' := by
    refine le_of_mul_le_mul_left (a := c) ?_ hc
    linarith
  have h4 : t * C' ≤ δ * (C' + 1) := mul_le_mul ht.2.le (by linarith) hC' hδ0.le
  have h5 : δ * (C' + 1) = R0 lam / 2 := by rw [hδ]; field_simp
  linarith

theorem constant_course {C S₁ F₁ : ℝ} (L : Law (dens k r) (still k r) (k / r) C (r / 2))
    (hl : IsInfectivity (stillProtected (gammaMeasure k r)) lam) (h1 : S₁ = 1 - k / r * (S₁ * F₁))
    (h2 : F₁ = R0 lam * (S₁ * F₁)) :
    IsCourse (stillProtected (gammaMeasure k r)) lam (fun _ => S₁ * F₁) (fun _ => S₁) fun _ => F₁ := by
  obtain ⟨B, hB, -, H⟩ := infectivity L hl
  refine ⟨continuousOn_const, measurable_const, fun _ => ⟨|F₁|, fun _ _ => le_rfl⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have h3 := constant_split L.P_int L.P_neg (fun u hu => still_of_nonneg hu) (S₁ * F₁) ht
    rw [L.P_integral] at h3
    linarith
  · have h3 := constant_split H.integrable H.neg (fun u hu => cut_eq hu) (S₁ * F₁) ht
    rw [integral_cut] at h3
    linarith

/-! ## Shape `1` and shape `2` -/

theorem still_one (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) : stillProtected (gammaMeasure 1 r) a = Real.exp (-(r * a)) := by
  have h1 : ∀ v, HasDerivAt (fun v => -Real.exp (-(r * v))) (r * Real.exp (-(r * v))) v := fun v => by
    refine ((hasDerivAt_id v).const_mul r).neg.exp.neg.congr_deriv ?_
    simp only [id, Pi.neg_apply]; ring
  have h2 : ∫ v in 0..a, dens 1 r v = ∫ v in 0..a, r * Real.exp (-(r * v)) :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le ha] at hv
      rw [dens_eq hv.1, Real.rpow_one, Real.Gamma_one, sub_self, Real.rpow_zero, div_one, one_mul]
  rw [still_eq one_pos hr ha, h2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h1 v)
    ((by fun_prop : Continuous fun v => r * Real.exp (-(r * v))).intervalIntegrable _ _)]
  simp

theorem still_two (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    stillProtected (gammaMeasure 2 r) a = (1 + r * a) * Real.exp (-(r * a)) := by
  have h1 : ∀ v, HasDerivAt (fun v => -((1 + r * v) * Real.exp (-(r * v)))) (r ^ 2 * (v * Real.exp (-(r * v)))) v := fun v => by
    refine ((((hasDerivAt_id v).const_mul r).const_add 1).mul ((hasDerivAt_id v).const_mul r).neg.exp).neg.congr_deriv ?_
    simp only [id, Pi.neg_apply]; ring
  have h2 : ∫ v in 0..a, dens 2 r v = ∫ v in 0..a, r ^ 2 * (v * Real.exp (-(r * v))) :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le ha] at hv
      rw [dens_eq hv.1, Real.Gamma_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_one]
      norm_num
  rw [still_eq two_pos hr ha, h2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h1 v)
    ((by fun_prop : Continuous fun v => r ^ 2 * (v * Real.exp (-(r * v)))).intervalIntegrable _ _)]
  simp

/-- Two exponential stages with the same rate. -/
theorem stages (r m : ℝ) (lam : ℝ → ℝ) (a : ℝ) :
    InfectionAge.Params.stillProtected ⟨r, r, m, lam⟩ a = (1 + r * a) * Real.exp (-(r * a)) := by
  have h1 : ∀ s, r * Real.exp (-r * s) * Real.exp (-r * (a - s)) = r * Real.exp (-(r * a)) := fun s => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [InfectionAge.Params.stillProtected]
  simp only [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [neg_mul]
  ring

end SIRS.GammaProtection
