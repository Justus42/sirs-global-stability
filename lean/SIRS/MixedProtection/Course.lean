module

public import SIRS.GammaProtection.Main
public import SIRS.MixedProtection.Statement

@[expose] public section

/-!
# Courses for any protection that is a `Law`

The results of `SIRS/GammaProtection/Bridge.lean` and `SIRS/GammaProtection/Main.lean` for any `Q` such that `cut Q`, which is `Q` from time
`0` on and `0` before, is a `GammaProtection.Law`. The proofs are the same as there.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.FixedProtection SIRS.ProtectionSpread SIRS.AgeStructure SIRS.InfectionAge SIRS.GammaProtection

variable {Q f lam J₀ : ℝ → ℝ} {T C l : ℝ}

/-- The infectivity decays like the protection. -/
theorem infectivity (L : Law f (cut Q) T C l)
    (hl : IsInfectivity Q lam) :
    ∃ B ≥ 0, (∀ u, cut lam u ≤ B * cut Q u) ∧ Decays (cut lam) (B * C) l := by
  obtain ⟨B₀, hB₀⟩ := hl.le
  have h1 : ∀ u, cut lam u ≤ max B₀ 0 * cut Q u := fun u => by
    rcases le_or_gt 0 u with hu | hu
    · rw [cut_eq hu]
      refine (hB₀ u hu).trans ?_
      rw [← cut_eq (lam := Q) hu]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (L.P_nonneg u)
    · rw [cut_neg hu, L.P_neg u hu, mul_zero]
  refine ⟨max B₀ 0, le_max_right _ _, h1, hl.measurable.indicator measurableSet_Ici,
    indicator_nonneg fun u hu => hl.nonneg u hu, fun u hu => cut_neg hu, fun u hu => ?_, L.κ_pos⟩
  rw [mul_assoc]
  exact (h1 u).trans (mul_le_mul_of_nonneg_left (L.P_exp u hu) (le_max_right _ _))

/-- A regular course is a course, and there is no other one. -/
theorem isCourse {C B M C' : ℝ} {j S F : ℝ → ℝ} (R : Regular (cut Q) (cut lam) j S F B M)
    (L : Law f (cut Q) T C l) (H : Decays (cut lam) C' l) (hj : ∀ u < 0, j u = J₀ u) :
    IsCourse Q lam J₀ S F := by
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
  · rw [R.S_eq t, key L.P_int L.P_neg (fun u hu => cut_eq hu) t ht]; ring
  · rw [R.F_eq t, key H.integrable H.neg (fun u hu => cut_eq hu) t ht]

/-- Two courses with the same past are equal. -/
theorem course_unique (L : Law f (cut Q) T C l) (hl : IsInfectivity Q lam) {S F S' F' : ℝ → ℝ} (h : IsCourse Q lam J₀ S F)
    (h' : IsCourse Q lam J₀ S' F') : EqOn S' S (Ici 0) ∧ EqOn F' F (Ici 0) := by
  have hQ : ∀ a, |cut Q a| ≤ 1 := fun a => by rw [abs_of_nonneg (L.P_nonneg a)]; exact L.P_le_one a
  have hc : ∀ a, 0 ≤ a → Q a = cut Q a := fun a ha => (cut_eq ha).symm
  obtain ⟨B, hB⟩ := hl.le
  refine uniqueCourse _ lam L.decays.meas hl.measurable ⟨1, fun a _ => hQ a⟩ ⟨|B|, fun a ha => ?_⟩
    J₀ S F S' F' (isCourse_congr hc h) (isCourse_congr hc h')
  rw [abs_of_nonneg (hl.nonneg a ha)]
  refine (hB a ha).trans ((le_abs_self _).trans ?_)
  rw [abs_mul, hc a ha]
  exact mul_le_of_le_one_right (abs_nonneg B) (hQ a)

/-- Every admissible past has a regular course. -/
theorem past_regular (L : Law f (cut Q) T C l)
    (hl : IsInfectivity Q lam) (hJ : IsPast Q J₀) :
    ∃ (j S F : ℝ → ℝ) (B M C' : ℝ), Regular (cut Q) (cut lam) j S F B M ∧ Decays (cut lam) C' l ∧
      ∀ u < 0, j u = J₀ u := by
  obtain ⟨B, hB, hg, H⟩ := infectivity L hl
  obtain ⟨D, hD⟩ := hJ.bounded
  obtain ⟨j, S, F, R, hj⟩ := exists_regular L H hB hg hJ.measurable hJ.nonneg hD (by
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Iio fun u hu => ?_) hJ.protected_le_one
    have hu' : u < 0 := hu
    simp only [cut_eq (show 0 ≤ -u by linarith)])
  exact ⟨j, S, F, B, _, _, R, H, hj⟩

/-- If the past contains infection, the force of infection is positive at some positive time. -/
theorem exists_F_pos {C' B M : ℝ} {j S F : ℝ → ℝ} (R : Regular (cut Q) (cut lam) j S F B M)
    (H : Decays (cut lam) C' l) (hj : ∀ u < 0, j u = J₀ u) (hI : Infected lam J₀) : ∃ p > 0, 0 < F p := by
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

theorem constant_past (L : Law f (cut Q) T C l) (c : ℝ) :
    ∫ u in Iio 0, Q (-u) * c = c * T := by
  have h1 := constant_split L.P_int L.P_neg (fun u hu => cut_eq hu) c le_rfl
  rw [L.P_integral, intervalIntegral.integral_same, add_zero] at h1
  simp only [zero_sub] at h1
  exact h1.symm

theorem constant_isPast {C c : ℝ} (L : Law f (cut Q) T C l) (hc : 0 ≤ c) (hc1 : c * T ≤ 1) :
    IsPast Q fun _ => c :=
  ⟨measurable_const, fun _ _ => hc, ⟨c, fun _ _ => le_rfl⟩, by rw [constant_past L]; exact hc1⟩

theorem constant_infected {C c : ℝ} (L : Law f (cut Q) T C l)
    (hl : IsInfectivity Q lam) (hR : 0 < R0 lam) (hc : 0 < c) : Infected lam fun _ => c := by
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

theorem constant_course {C S₁ F₁ : ℝ} (L : Law f (cut Q) T C l)
    (hl : IsInfectivity Q lam) (h1 : S₁ = 1 - T * (S₁ * F₁))
    (h2 : F₁ = R0 lam * (S₁ * F₁)) :
    IsCourse Q lam (fun _ => S₁ * F₁) (fun _ => S₁) fun _ => F₁ := by
  obtain ⟨B, hB, -, H⟩ := infectivity L hl
  refine ⟨continuousOn_const, measurable_const, fun _ => ⟨|F₁|, fun _ _ => le_rfl⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have h3 := constant_split L.P_int L.P_neg (fun u hu => cut_eq hu) (S₁ * F₁) ht
    rw [L.P_integral] at h3
    linarith
  · have h3 := constant_split H.integrable H.neg (fun u hu => cut_eq hu) (S₁ * F₁) ht
    rw [integral_cut] at h3
    linarith

/-- If the gap condition holds from every time on, every course with infection settles. -/
theorem settles_of_gap (L : Law f (cut Q) T C l) (hl : IsInfectivity Q lam) (hR : 1 < R0 lam)
    (hJ : IsPast Q J₀) (hI : Infected lam J₀) {S F : ℝ → ℝ}
    (hc : IsCourse Q lam J₀ S F)
    (hgap : ∀ {j S F : ℝ → ℝ} {B M C' a s₀ : ℝ},
      Regular (cut Q) (cut lam) j S F B M → Decays (cut lam) C' l → 0 ≤ a → 0 < s₀ → (∀ t, a ≤ t → s₀ ≤ S t) →
      ∃ j₀, 0 ≤ j₀ ∧ T * j₀ ≤ s₀ / 2 ∧ ∃ D : ℝ → ℝ, ContinuousOn D (Icc (s₀ / 2) 1) ∧ (∀ x ∈ Icc (s₀ / 2) 1, 0 ≤ D x) ∧
        (∀ x ∈ Icc (s₀ / 2) 1, D x = 0 → x = 1 / R0 lam) ∧
        Gap f (cut Q) T a j₀ (1 / R0 lam) j D) :
    Tendsto S atTop (𝓝 (1 / R0 lam)) ∧ Tendsto F atTop (𝓝 ((R0 lam - 1) / T)) := by
  have hR0 : 0 < R0 lam := one_pos.trans hR
  obtain ⟨j, S₁, F₁, B, M, C', R, H, hj⟩ := past_regular L hl hJ
  obtain ⟨eS, eF⟩ := course_unique L hl (isCourse R L H hj) hc
  obtain ⟨p, hp, hFp⟩ := exists_F_pos R H hj hI
  obtain ⟨a, ha, s₀, hs₀, C₁, C₂, h⟩ := R.state L H (by rw [integral_cut]; exact hR0) hp hFp
  obtain ⟨j₀, hj0, hj1, D, hD1, hD2, hD3, hgap'⟩ := hgap R H ha hs₀ fun t ht => (h t ht).1
  have hρ : 0 < 1 / R0 lam := by positivity
  have hS := R.S_tendsto L H hρ ((div_lt_one hR0).2 hR) (by rw [integral_cut]; field_simp) ha hs₀ (fun t ht => (h t ht).1)
    (fun t ht => (h t ht).2.1) (fun t ht => (h t ht).2.2) hj0 hj1 hD1 hD2 hD3 hgap'
  have hF := R.F_tendsto L H hρ hS
  have e : (1 - 1 / R0 lam) / T / (1 / R0 lam) = (R0 lam - 1) / T := by field_simp
  rw [e] at hF
  constructor
  · refine hS.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (eS ht).symm
  · refine hF.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (eF ht).symm

/-- The assumptions on the infectivity and the past can be satisfied together. -/
theorem exists_example (L : Law f (cut Q) T C l) {R τ : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) :
    ∃ lam : ℝ → ℝ, IsInfectivity Q lam ∧ R0 lam = R ∧ (∀ a ∈ Ico 0 τ, lam a = 0) ∧
      ∃ J₀ : ℝ → ℝ, IsPast Q J₀ ∧ Infected lam J₀ ∧ ∫ u in Iio 0, Q (-u) * J₀ u < 1 := by
  have hT := L.T_pos
  set I := ∫ v in Ioi τ, cut Q v with hI
  have hI0 : 0 < I := by
    have h1 : 0 < ∫ v in τ..τ + 1, cut Q v := intervalIntegral.intervalIntegral_pos_of_pos_on
      L.P_int.intervalIntegrable (fun v hv => L.P_pos (hτ.trans hv.1.le)) (by linarith)
    rw [intervalIntegral.integral_of_le (by linarith)] at h1
    exact h1.trans_le (setIntegral_mono_set L.P_int.integrableOn (ae_of_all _ L.P_nonneg) (ae_of_all _ Ioc_subset_Ioi_self))
  set lam : ℝ → ℝ := fun a => R / I * (Ici τ).indicator (cut Q) a with hlam
  have h0 : ∀ a, 0 ≤ (Ici τ).indicator (cut Q) a := indicator_nonneg fun a _ => L.P_nonneg a
  have hl : IsInfectivity Q lam :=
    ⟨(L.decays.meas.indicator measurableSet_Ici).const_mul _, fun a _ => mul_nonneg (by positivity) (h0 a), R / I, fun a ha => by
      rw [← cut_eq (lam := Q) ha]
      exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun a _ => L.P_nonneg a) a) (by positivity)⟩
  have hlR : R0 lam = R := by
    rw [R0, hlam, integral_const_mul, ← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ici,
      Ici_inter_Ici, sup_eq_right.2 hτ, integral_Ici_eq_integral_Ioi, ← hI]
    field_simp
  refine ⟨lam, hl, hlR, fun a ha => ?_, fun _ => 1 / (2 * T), ?_, ?_, ?_⟩
  · rw [hlam]
    simp only [indicator_of_notMem (show a ∉ Ici τ from not_le.2 ha.2), mul_zero]
  · refine constant_isPast L (by positivity) ?_
    field_simp
    norm_num
  · exact constant_infected L hl (by rw [hlR]; exact hR) (by positivity)
  · rw [constant_past L]
    field_simp
    norm_num

end SIRS.MixedProtection
