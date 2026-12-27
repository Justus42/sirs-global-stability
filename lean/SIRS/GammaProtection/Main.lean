module

public import SIRS.GammaProtection.Bridge
public import SIRS.GammaProtection.SmallShape
public import SIRS.InfectionAge.Main

@[expose] public section

/-!
# SIRS with a gamma distributed time of protection of shape at most 2: the proofs

`exactlyOneCourse`, `settling`, `noWave`, `oneEquilibrium`, `meanAndVariation`, `specialShapes` and `exampleTheorem` prove the
statements of the same name in `Statement.lean`. `border` and `border_settling` put `settling` and
`ProtectionSpread.GammaWaves` together; the latter is an assumption there.

`wave_infected`, `noWave`, `border`, `border_settling` and `constant_state` are taken, with small changes, from the check of
the statement by another session, `pruefungen/schutzschwankung-gamma-lean-aussagen/code/GammaCheck.lean.txt`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SIRS.GammaProtection

open SIRS.FixedProtection SIRS.ProtectionSpread SIRS.AgeStructure SIRS.InfectionAge

theorem exactlyOneCourse : ExactlyOneCourse := by
  intro k hk r hr lam hl J₀ hJ
  obtain ⟨C, L⟩ := gamma_law hk hr
  obtain ⟨j, S, F, B, M, C', R, H, hj⟩ := past_regular L hl hJ
  have hc := R.isCourse L H hj
  exact ⟨S, F, hc, fun t ht => ⟨R.S_nonneg t ht, R.S_le_one L t, R.F_nonneg H t⟩, fun S' F' h' => course_unique hk hr hl hc h'⟩

/-! ## Settling -/

/-- If the gap condition holds from every time on, every course with infection settles. -/
theorem settles_of_gap {k r : ℝ} (hk : 0 < k) (hr : 0 < r) {lam J₀ : ℝ → ℝ}
    (hl : IsInfectivity (stillProtected (gammaMeasure k r)) lam) (hR : 1 < R0 lam)
    (hJ : IsPast (stillProtected (gammaMeasure k r)) J₀) (hI : Infected lam J₀) {S F : ℝ → ℝ}
    (hc : IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S F)
    (hgap : ∀ {C : ℝ}, Law (dens k r) (still k r) (k / r) C (r / 2) → ∀ {j S F : ℝ → ℝ} {B M C' a s₀ : ℝ},
      Regular (still k r) (cut lam) j S F B M → Decays (cut lam) C' (r / 2) → 0 ≤ a → 0 < s₀ → (∀ t, a ≤ t → s₀ ≤ S t) →
      ∃ j₀, 0 ≤ j₀ ∧ k / r * j₀ ≤ s₀ / 2 ∧ ∃ D : ℝ → ℝ, ContinuousOn D (Icc (s₀ / 2) 1) ∧ (∀ x ∈ Icc (s₀ / 2) 1, 0 ≤ D x) ∧
        (∀ x ∈ Icc (s₀ / 2) 1, D x = 0 → x = 1 / R0 lam) ∧
        Gap (dens k r) (still k r) (k / r) a j₀ (1 / R0 lam) j D) :
    Tendsto S atTop (𝓝 (1 / R0 lam)) ∧ Tendsto F atTop (𝓝 ((R0 lam - 1) / (k / r))) := by
  have hR0 : 0 < R0 lam := one_pos.trans hR
  obtain ⟨C, L⟩ := gamma_law hk hr
  obtain ⟨j, S₁, F₁, B, M, C', R, H, hj⟩ := past_regular L hl hJ
  obtain ⟨eS, eF⟩ := course_unique hk hr hl (R.isCourse L H hj) hc
  obtain ⟨p, hp, hFp⟩ := R.exists_F_pos H hj hI
  obtain ⟨a, ha, s₀, hs₀, C₁, C₂, h⟩ := R.state L H (by rw [integral_cut]; exact hR0) hp hFp
  obtain ⟨j₀, hj0, hj1, D, hD1, hD2, hD3, hgap'⟩ := hgap L R H ha hs₀ fun t ht => (h t ht).1
  have hρ : 0 < 1 / R0 lam := by positivity
  have hS := R.S_tendsto L H hρ ((div_lt_one hR0).2 hR) (by rw [integral_cut]; field_simp) ha hs₀ (fun t ht => (h t ht).1)
    (fun t ht => (h t ht).2.1) (fun t ht => (h t ht).2.2) hj0 hj1 hD1 hD2 hD3 hgap'
  have hF := R.F_tendsto L H hρ hS
  have e : (1 - 1 / R0 lam) / (k / r) / (1 / R0 lam) = (R0 lam - 1) / (k / r) := by field_simp
  rw [e] at hF
  constructor
  · refine hS.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (eS ht).symm
  · refine hF.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (eF ht).symm

theorem isCourse_congr {Q Q' lam J₀ S F : ℝ → ℝ} (h : ∀ a, 0 ≤ a → Q a = Q' a) (H : IsCourse Q lam J₀ S F) :
    IsCourse Q' lam J₀ S F := by
  refine ⟨H.S_continuous, H.F_measurable, H.F_bounded, fun t ht => ?_, H.F_eq⟩
  rw [H.S_eq t ht]
  congr 1
  · congr 1
    refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
    have hu' : u < 0 := hu
    simp only [h (t - u) (by linarith)]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [h (t - s) (by linarith [hs.2])]

theorem settling : Settling := by
  intro k hk hk2 r hr lam hl hR J₀ hJ hI S F hc
  have hR0 : 0 < R0 lam := one_pos.trans hR
  have hρ : 0 < 1 / R0 lam := by positivity
  have hρ1 : 1 / R0 lam < 1 := (div_lt_one hR0).2 hR
  have hT : 0 < k / r := by positivity
  rcases le_or_gt k 1 with hk1 | hk1
  · -- shapes up to `1`
    refine settles_of_gap hk hr hl hR hJ hI hc fun {C} L {j S F B M C' a s₀} R H ha hs₀ hS => ?_
    refine ⟨0, le_rfl, by linarith, _, ?_, ?_, ?_,
      gap_small L R H (fun s t h hs hst hh => gamma_quotients hk hk1 hr hs hst hh) hρ hρ1 ha hs₀ hS⟩
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
      have : 0 < x := by linarith [hx.1]
      positivity
    · intro x hx
      have : 0 < x := by linarith [hx.1]
      positivity
    · intro x hx h0
      have : 0 < x := by linarith [hx.1]
      have h1 := (div_eq_zero_iff.1 h0).resolve_right (by positivity)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  rcases hk2.lt_or_eq with hk2 | rfl
  · -- shapes between `1` and `2`
    obtain ⟨f', Y⟩ := gamma_memory hk1 hk2 hr
    refine settles_of_gap hk hr hl hR hJ hI hc fun {C} L {j S F B M C' a s₀} R H ha hs₀ hS => ?_
    have hj : k / r * (s₀ / 2 / (k / r)) = s₀ / 2 := by field_simp
    refine ⟨s₀ / 2 / (k / r), by positivity, hj.le, _, ?_, ?_, ?_, gap_middle L Y R hρ hρ1 hs₀ hS (by positivity) hj.le⟩
    · refine continuousOn_const.mul (continuousOn_id.mul (((ContinuousOn.sqrt (continuousOn_const.div continuousOn_id
        fun x hx => ?_)).sub continuousOn_const).pow 2))
      have : 0 < x := by linarith [hx.1]
      exact this.ne'
    · intro x hx
      have : 0 < x := by linarith [hx.1]
      exact mul_nonneg (div_nonneg (by linarith) hT.le) (by positivity)
    · intro x hx h0
      have hx0 : 0 < x := by linarith [hx.1]
      have h1 := (mul_eq_zero.1 h0).resolve_left (div_pos (by linarith) hT).ne'
      have h2 := (mul_eq_zero.1 h1).resolve_left hx0.ne'
      have h3 : √(1 / R0 lam / x) = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
      rw [Real.sqrt_eq_one, div_eq_one_iff_eq hx0.ne'] at h3
      exact h3.symm
  · -- shape `2` is the ordinary SIRS model
    set P : InfectionAge.Params := ⟨r, r, 0, lam⟩ with hP
    have hQ : ∀ a, 0 ≤ a → P.stillProtected a = stillProtected (gammaMeasure 2 r) a := fun a ha => by
      rw [still_two hr ha, hP, stages]
    have hPv : P.Valid := ⟨hr, hr, le_rfl, hl.measurable, hl.nonneg, by
      obtain ⟨C, hC⟩ := hl.le
      exact ⟨C, fun a ha => by rw [hQ a ha]; exact hC a ha⟩⟩
    have hPR : P.R0 = R0 lam := by simp [InfectionAge.Params.R0, InfectionAge.Params.kernel, hP, R0]
    have hPJ : IsPast P.stillProtected J₀ := ⟨hJ.measurable, hJ.nonneg, hJ.bounded, by
      refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Iio fun u hu => ?_) hJ.protected_le_one
      have hu' : u < 0 := hu
      simp only [hQ (-u) (by linarith)]⟩
    obtain ⟨hA, hcourse⟩ := ordinaryCase P hPv rfl J₀ hPJ
    obtain ⟨y, z, F₁, hy, -, -⟩ := InfectionAge.exactlyOneCourse P hPv _ hA
    obtain ⟨-, -, h1, h2⟩ := InfectionAge.settling P hPv (by rw [hPR]; exact hR) _ hA hI y z F₁ hy
    obtain ⟨eS, eF⟩ := course_unique hk hr hl (isCourse_congr hQ (hcourse y z F₁ hy)) hc
    have e : P.endemicF = (R0 lam - 1) / (2 / r) := by
      rw [InfectionAge.Params.endemicF, hPR, InfectionAge.Params.duration, hP]
      congr 1
      simp only [add_zero]
      field_simp
      norm_num
    rw [hPR] at h1
    rw [e] at h2
    constructor
    · refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht using (eS ht).symm
    · refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht using (eF ht).symm

/-! ## No permanent wave -/

/-- The past of a permanent wave always contains infection, for every distribution of the time of protection. -/
theorem wave_infected {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam J₀ S F : ℝ → ℝ} {p : ℝ}
    (hl : IsInfectivity (stillProtected μ) lam) (W : ProtectionSpread.IsWave (stillProtected μ) lam p J₀ S F) :
    Infected lam J₀ := by
  intro h0
  obtain ⟨C₀, hC₀⟩ := hl.le
  set C := max C₀ 0 + 1 with hC
  have hCpos : 0 < C := by positivity
  have hlam : ∀ a, 0 ≤ a → lam a ≤ C := fun a ha => by
    have h1 : stillProtected μ a ≤ 1 := measureReal_le_one
    have h2 : 0 ≤ stillProtected μ a := measureReal_nonneg
    calc lam a ≤ C₀ * stillProtected μ a := hC₀ a ha
      _ ≤ max C₀ 0 * 1 := mul_le_mul (le_max_left _ _) h1 h2 (le_max_right _ _)
      _ ≤ C := by linarith
  set δ := 1 / (2 * C) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨B, hB⟩ := W.course.F_bounded δ
  have hFi : IntervalIntegrable F volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le]
    refine Measure.integrableOn_of_bounded (M := B) (by simp) W.course.F_measurable.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => hB t ⟨ht.1.le, ht.2⟩)
  set I := ∫ t in 0..δ, F t with hI
  have hIpos : 0 < I := intervalIntegral.intervalIntegral_pos_of_pos_on hFi (fun t ht => W.F_pos t ht.1.le) hδ0
  -- for almost every `t` up to `δ`, only infections after time `0` count
  have h1 : ∀ᵐ t ∂volume.restrict (Ioc 0 δ), F t ≤ C * I := by
    have h2 := ae_mono (Measure.restrict_mono (fun t (ht : t ∈ Ioc 0 δ) => (ht.1 : t ∈ Ioi (0:ℝ))) le_rfl) h0
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with t ht hm
    rw [W.course.F_eq t hm.1.le, ht, zero_add]
    have hsub : IntervalIntegrable F volume 0 t := hFi.mono_set (by
      rw [uIcc_of_le hm.1.le, uIcc_of_le hδ0.le]; exact Icc_subset_Icc_right hm.2)
    calc ∫ s in 0..t, lam (t - s) * (S s * F s) ≤ ∫ s in 0..t, C * F s := by
          rw [intervalIntegral.integral_of_le hm.1.le, intervalIntegral.integral_of_le hm.1.le]
          refine integral_mono_of_nonneg ?_ (hsub.1.const_mul C) ?_
          · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
            exact mul_nonneg (hl.nonneg _ (sub_nonneg.2 hs.2)) (mul_nonneg (W.S_pos s hs.1.le).le (W.F_pos s hs.1.le).le)
          · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
            have hF := (W.F_pos s hs.1.le).le
            exact mul_le_mul (hlam _ (sub_nonneg.2 hs.2)) (mul_le_of_le_one_left hF (W.S_lt_one s hs.1.le).le)
              (mul_nonneg (W.S_pos s hs.1.le).le hF) hCpos.le
      _ = C * ∫ s in 0..t, F s := intervalIntegral.integral_const_mul _ _
      _ ≤ C * I := by
          refine mul_le_mul_of_nonneg_left ?_ hCpos.le
          rw [hI, intervalIntegral.integral_of_le hm.1.le, intervalIntegral.integral_of_le hδ0.le]
          refine setIntegral_mono_set hFi.1 ?_ (Eventually.of_forall (Ioc_subset_Ioc_right hm.2))
          exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => (W.F_pos s hs.1.le).le)
  have h3 : I ≤ ∫ t in 0..δ, C * I := by
    have h2 := integral_mono_ae hFi.1 (integrableOn_const (C := C * I) (by simp)) h1
    rwa [← intervalIntegral.integral_of_le hδ0.le, ← intervalIntegral.integral_of_le hδ0.le] at h2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h3
  have h4 : δ * (C * I) = I / 2 := by rw [hδ]; field_simp
  linarith

theorem noWave : NoWave := by
  rintro k hk hk2 r hr R hR p ⟨lam, J₀, S, F, hl, hlR, W⟩
  have := isProbabilityMeasure_gammaMeasure hk hr
  have hlR' : R0 lam = R := hlR
  exact W.S_no_limit ⟨_, (settling k hk hk2 r hr lam hl (hlR' ▸ hR) J₀ W.past (wave_infected hl W) S F W.course).1⟩

/-- **The exact border**, if `GammaWaves` holds: there is no permanent wave for any `R > 1` if and only if `k ≤ 2`. -/
theorem border (h2 : GammaWaves) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (∀ R > 1, ∀ p, ¬ HasWave (gammaMeasure k r) R p) ↔ k ≤ 2 := by
  refine ⟨fun h => ?_, fun h => noWave k hk h r hr⟩
  by_contra hk2
  obtain ⟨-, -, -, ω, -, R₁, hR₁, hW⟩ := h2 k (not_le.1 hk2) r hr
  obtain ⟨R, hR, hR'⟩ := exists_between hR₁
  exact h R hR _ (hW R hR hR')

/-- The same border for `Settling`: if `GammaWaves` holds, every course with infection settles, for every infectivity, if and only if
`k ≤ 2`. -/
theorem border_settling (h2 : GammaWaves) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (∀ lam : ℝ → ℝ, IsInfectivity (stillProtected (gammaMeasure k r)) lam → 1 < R0 lam →
      ∀ J₀ : ℝ → ℝ, IsPast (stillProtected (gammaMeasure k r)) J₀ → Infected lam J₀ →
        ∀ S F : ℝ → ℝ, IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S F →
          Tendsto S atTop (𝓝 (1 / R0 lam)) ∧ Tendsto F atTop (𝓝 ((R0 lam - 1) / (k / r)))) ↔ k ≤ 2 := by
  refine ⟨fun h => ?_, fun h => settling k hk h r hr⟩
  by_contra hk2
  have := isProbabilityMeasure_gammaMeasure hk hr
  obtain ⟨-, -, -, ω, -, R₁, hR₁, hW⟩ := h2 k (not_le.1 hk2) r hr
  obtain ⟨R, hR, hR'⟩ := exists_between hR₁
  obtain ⟨lam, J₀, S, F, hl, hlR, W⟩ := hW R hR hR'
  have hlR' : R0 lam = R := hlR
  exact W.S_no_limit ⟨_, (h lam hl (hlR' ▸ hR) J₀ W.past (wave_infected hl W) S F W.course).1⟩

/-! ## The equilibrium and the controls -/

/-- The constant state in `OneEquilibrium`. -/
theorem constant_state {T R S F : ℝ} (hT : 0 < T) (hR : 1 < R) :
    (S = 1 - T * (S * F) ∧ F = R * (S * F) ∧ F ≠ 0) ↔ S = 1 / R ∧ F = (R - 1) / T := by
  have hR0 : 0 < R := one_pos.trans hR
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : S = 1 / R := by
      have : F * (R * S - 1) = 0 := by linear_combination -h2
      have := (mul_eq_zero.1 this).resolve_left h3
      field_simp; linarith
    refine ⟨h4, ?_⟩
    rw [h4] at h1
    field_simp at h1 ⊢
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨by field_simp; ring, by field_simp, ?_⟩
    have : 0 < (R - 1) / T := div_pos (by linarith) hT
    exact this.ne'

theorem oneEquilibrium : OneEquilibrium := by
  intro k hk r hr lam hl hR S₁ F₁
  obtain ⟨C, L⟩ := gamma_law hk hr
  have hR0 : 0 < R0 lam := one_pos.trans hR
  have hT : 0 < k / r := by positivity
  have hS : 0 < S₁ := by positivity
  have hF : 0 < F₁ := div_pos (by linarith) hT
  obtain ⟨h1, h2, -⟩ := (constant_state (S := S₁) (F := F₁) hT hR).2 ⟨rfl, rfl⟩
  exact ⟨hS, hF, fun S F => constant_state hT hR, constant_isPast L (by positivity) (by linarith),
    constant_infected L hl hR0 (by positivity), constant_course L hl h1 h2⟩

theorem meanAndVariation : MeanAndVariation := by
  intro k hk r hr
  have hμ := isProbabilityMeasure_gammaMeasure hk hr
  obtain ⟨C, L⟩ := gamma_law hk hr
  have hm := gamma_mean hk hr
  have hT : 0 < k / r := by positivity
  have i1 : Integrable (fun x : ℝ => x) (gammaMeasure k r) := Integrable.of_integral_ne_zero (by rw [hm]; positivity)
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gammaMeasure k r) :=
    Integrable.of_integral_ne_zero (by rw [gamma_second hk hr]; positivity)
  have hv : ∫ x, (x - k / r) ^ 2 ∂(gammaMeasure k r) = k / r ^ 2 := by
    have e : ∀ x : ℝ, (x - k / r) ^ 2 = x ^ 2 - 2 * (k / r) * x + (k / r) ^ 2 := fun x => by ring
    have h1 := integral_add (i2.sub (i1.const_mul (2 * (k / r)))) (integrable_const ((k / r) ^ 2))
    have h2 := integral_sub i2 (i1.const_mul (2 * (k / r)))
    simp only [Pi.sub_apply] at h1 h2
    simp only [e]
    rw [h1, h2, integral_const_mul, hm, gamma_second hk hr, integral_const]
    simp
    field_simp
    ring
  have hvar : variation (gammaMeasure k r) = 1 / √k := by
    have hs : √k * √k = k := Real.mul_self_sqrt hk.le
    have hs0 : 0 < √k := Real.sqrt_pos.2 hk
    rw [variation, mean, hm, hv, Real.sqrt_div hk.le, Real.sqrt_sq hr.le]
    field_simp
    linarith
  refine ⟨⟨hμ, gamma_nonneg k r, i1, by rw [hm]; exact hT⟩, hm, ?_, hvar, ?_⟩
  · rw [← L.P_integral, ← L.decays.integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => (still_of_nonneg (le_of_lt hu)).symm
  · rw [hvar, one_div_le_one_div (Real.sqrt_pos.2 two_pos) (Real.sqrt_pos.2 hk), Real.sqrt_le_sqrt_iff two_pos.le]

theorem specialShapes : SpecialShapes := by
  intro r hr a ha
  refine ⟨by rw [still_one hr ha, neg_mul], fun m lam => by rw [still_two hr ha, stages]⟩

theorem exampleTheorem : ExampleTheorem := by
  intro k hk r hr R hR τ hτ
  obtain ⟨C, L⟩ := gamma_law hk hr
  have hT : 0 < k / r := by positivity
  set I := ∫ v in Ioi τ, still k r v with hI
  have hI0 : 0 < I := by
    have h1 : 0 < ∫ v in τ..τ + 1, still k r v := intervalIntegral.intervalIntegral_pos_of_pos_on
      L.P_int.intervalIntegrable (fun v hv => L.P_pos (hτ.trans hv.1.le)) (by linarith)
    rw [intervalIntegral.integral_of_le (by linarith)] at h1
    exact h1.trans_le (setIntegral_mono_set L.P_int.integrableOn (ae_of_all _ L.P_nonneg) (ae_of_all _ Ioc_subset_Ioi_self))
  set lam : ℝ → ℝ := fun a => R / I * (Ici τ).indicator (still k r) a with hlam
  have h0 : ∀ a, 0 ≤ (Ici τ).indicator (still k r) a := indicator_nonneg fun a _ => L.P_nonneg a
  have hl : IsInfectivity (stillProtected (gammaMeasure k r)) lam :=
    ⟨(L.decays.meas.indicator measurableSet_Ici).const_mul _, fun a _ => mul_nonneg (by positivity) (h0 a), R / I, fun a ha => by
      rw [← still_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun a _ => L.P_nonneg a) a) (by positivity)⟩
  have hlR : R0 lam = R := by
    rw [R0, hlam, integral_const_mul, ← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ici,
      Ici_inter_Ici, sup_eq_right.2 hτ, integral_Ici_eq_integral_Ioi, ← hI]
    field_simp
  refine ⟨lam, hl, hlR, fun a ha => ?_, fun _ => 1 / (2 * (k / r)), ?_, ?_, ?_⟩
  · rw [hlam]
    simp only [indicator_of_notMem (show a ∉ Ici τ from not_le.2 ha.2), mul_zero]
  · refine constant_isPast L (by positivity) ?_
    field_simp
    norm_num
  · exact constant_infected L hl (by rw [hlR]; exact hR) (by positivity)
  · rw [constant_past L]
    field_simp
    norm_num

end SIRS.GammaProtection
