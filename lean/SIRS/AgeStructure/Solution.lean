module

public import SIRS.AgeStructure.ConvergenceStatement
public import SIRS.AgeStructure.Equilibrium
public import SIRS.AgeStructure.Flow

@[expose] public section

/-!
# From solutions to the flow of the pressure

A solution of the model, divided by the population, has the properties collected in `Flow`
(`Mix.flow`). The only point that needs an argument is that the pressure is uniformly continuous in time:
people who grow older by `ε` change their shares by at most a constant times `ε`, and translating the
integrable weight `h * pop` by `ε` changes it little in the mean (`exists_translate`).
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- Translations are continuous in the mean. -/
theorem exists_translate {F : ℝ → ℝ} (hF : Integrable F) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε, |ε| < δ → ∫ a, |F (a + ε) - F a| ≤ η := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  set f : Lp ℝ 1 (volume : Measure ℝ) := hF.toL1 F with hf
  have hc : Continuous fun ε : ℝ => DomAddAct.mk ε +ᵥ f :=
    (DomAddAct.continuous_mk.vadd continuous_const)
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hc 0 η hη
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  have h1 := (h ε (by simpa using hε)).le
  rw [L1.dist_eq_integral_dist] at h1
  refine le_of_eq_of_le (integral_congr_ae ?_) h1
  have e0 : ⇑f =ᵐ[volume] F := hF.coeFn_toL1
  have e2 : (DomAddAct.mk (0 : ℝ) +ᵥ f) = f := by simp
  filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk ε) f, e0,
    (measurePreserving_add_left volume ε).quasiMeasurePreserving.ae_eq_comp e0] with a h2 h3 h4
  simp only [Function.comp_apply] at h4
  rw [e2, h2, Real.dist_eq, h3]
  simp only [Equiv.symm_apply_apply, vadd_eq_add]
  rw [h4, add_comm]

theorem pop_le {P : Params} (hV : P.Valid) {a : ℝ} (ha : a ∈ Icc 0 P.ω) : P.pop a ≤ P.B := by
  rcases ha.2.lt_or_eq with h | h
  · rw [Params.pop, Params.survival, ite_eq_left h]
    refine mul_le_of_le_one_right hV.B_pos.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    rw [intervalIntegral.integral_of_le ha.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx => hV.μ_nonneg x ⟨hx.1, hx.2.trans h⟩
  · rw [h, pop_end]; exact hV.B_pos.le

/-- The share of `f` in the population. -/
noncomputable def share (P : Params) (f : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ := f t a * (P.pop a)⁻¹

namespace Mix

variable {P : Params} {C ℓ : ℝ} {b h : ℝ → ℝ} {S I R : ℝ → ℝ → ℝ}

theorem pop_share (M : Mix P C ℓ b h) (f : ℝ → ℝ → ℝ) (t : ℝ) {a : ℝ} (ha : a < P.ω) :
    P.pop a * share P f t a = f t a := by
  have := (pop_pos M.valid ha).ne'
  rw [share]; field_simp

/-- The equations for the shares of the people born at time `c`. -/
theorem share_deriv (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {c a d : ℝ} (ha : 0 ≤ a) (had : a ≤ d)
    (hd : d < P.ω) (hc : 0 < c + a) :
    AEDeriv (fun x => share P I (c + x) x)
      (fun x => (∫ σ in 0..P.ω, h σ * I (c + x) σ) * b x
        - (∫ σ in 0..P.ω, h σ * I (c + x) σ) * b x * (share P I (c + x) x + share P R (c + x) x)
        - cut P P.γ x * share P I (c + x) x) a d ∧
    AEDeriv (fun x => share P R (c + x) x)
      (fun x => cut P P.γ x * share P I (c + x) x - cut P P.δ x * share P R (c + x) x) a d := by
  have hV := M.valid
  obtain ⟨e, hde, he⟩ := exists_between hd
  have he' : e ∈ Ioo 0 P.ω := ⟨(ha.trans had).trans_lt hde, he⟩
  have hpp : MapsTo P.pop (Icc 0 e) (Ioi 0) := fun x hx => pop_pos hV (hx.2.trans_lt he)
  have dinv := ((pop_deriv hV he').comp he'.1.le isOpen_Ioi (F := fun x => x⁻¹)
    (F' := fun x => -(x ^ 2)⁻¹) (fun x hx => hasDerivAt_inv (ne_of_gt hx))
    ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (ne_of_gt hx)).neg hpp).mono ha had hde.le
  have heq := (ae_restrict_iff' measurableSet_Ioo).1 (E.equations c)
  have hsub : ∀ {t}, t ∈ Ioo a d → t ∈ Ioo 0 P.ω := fun ht => ⟨ha.trans_lt ht.1, ht.2.trans hd⟩
  have hac := E.absolutelyContinuous c a d ha had hd hc
  have dI : AEDeriv (fun x => I (c + x) x) _ a d := ⟨hac.2.1,
    heq.mono fun t h1 ht => (h1 (hsub ht) (by linarith [ht.1])).2.1⟩
  have dR : AEDeriv (fun x => R (c + x) x) _ a d := ⟨hac.2.2,
    heq.mono fun t h1 ht => (h1 (hsub ht) (by linarith [ht.1])).2.2⟩
  refine ⟨(dI.mul dinv).congr' (ae_of_all _ fun t ht => ?_),
    (dR.mul dinv).congr' (ae_of_all _ fun t ht => ?_)⟩
  · have ht' := hsub ht
    have hp := (pop_pos hV ht'.2).ne'
    have htot := E.total (c + t) (by linarith [ht.1]) t (Ioo_subset_Icc_self ht')
    have hS : S (c + t) t = P.pop t - I (c + t) t - R (c + t) t := by linarith
    simp only [share]
    rw [M.force_eq _ ht', cut_eq _ ht', hS]
    field_simp
    ring
  · have ht' := hsub ht
    have hp := (pop_pos hV ht'.2).ne'
    simp only [share]
    rw [cut_eq _ ht', cut_eq _ ht']
    field_simp
    ring

theorem share_mem (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {t : ℝ} (ht : 0 < t) {a : ℝ}
    (ha : a ∈ Icc 0 P.ω) :
    0 ≤ share P I t a ∧ 0 ≤ share P R t a ∧ share P I t a + share P R t a ≤ 1 := by
  obtain ⟨n1, n2, n3⟩ := E.nonneg t ht a ha
  have hp := pop_nonneg M.valid a
  refine ⟨mul_nonneg n2 (inv_nonneg.2 hp), mul_nonneg n3 (inv_nonneg.2 hp), ?_⟩
  rw [share, share, ← add_mul, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (by linarith [E.total t ht a ha]) hp

theorem integrable_I (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun σ => h σ * I t σ) volume 0 P.ω := by
  have hω := M.valid.ω_pos.le
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hω).2 ?_
  refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioo_of_le hω).1 M.setting.H_int)
    (M.hh.measurable.aemeasurable.mul (E.measurable t ht).2.1).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
  have hσ' := Ioo_subset_Icc_self hσ
  obtain ⟨n1, n2, n3⟩ := E.nonneg t ht σ hσ'
  rw [Real.norm_of_nonneg (mul_nonneg (M.hh.nonneg σ) n2)]
  exact mul_le_mul_of_nonneg_left (by linarith [E.total t ht σ hσ']) (M.hh.nonneg σ)

theorem integrable_share (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun σ => h σ * P.pop σ * share P I t σ) volume 0 P.ω := by
  have hω := M.valid.ω_pos.le
  have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hω).1 (M.integrable_I E ht)
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hω).2
    (h1.congr_fun (fun σ hσ => ?_) measurableSet_Ioo)
  simp only [mul_assoc, M.pop_share I t hσ.2]

theorem pressure_share (M : Mix P C ℓ b h) (I : ℝ → ℝ → ℝ) (t : ℝ) :
    ∫ σ in 0..P.ω, h σ * P.pop σ * share P I t σ = ∫ σ in 0..P.ω, h σ * I t σ :=
  M.integral_congr fun σ hσ => by rw [mul_assoc, M.pop_share I t hσ.2]

theorem pressure_mem (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∫ σ in 0..P.ω, h σ * I t σ ∧
      ∫ σ in 0..P.ω, h σ * I t σ ≤ ∫ σ in 0..P.ω, h σ * P.pop σ := by
  have hω := M.valid.ω_pos.le
  refine ⟨intervalIntegral.integral_nonneg hω fun σ hσ =>
    mul_nonneg (M.hh.nonneg σ) (E.nonneg t ht σ hσ).2.1,
    intervalIntegral.integral_mono_on hω (M.integrable_I E ht) M.setting.H_int fun σ hσ =>
      mul_le_mul_of_nonneg_left ?_ (M.hh.nonneg σ)⟩
  obtain ⟨n1, n2, n3⟩ := E.nonneg t ht σ hσ
  linarith [E.total t ht σ hσ]

/-- People who grow older by `ε` change their share by at most a constant times `ε`. -/
theorem share_lip (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {t a ε : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hd : a + ε < P.ω) :
    |share P I (t + ε) (a + ε) - share P I t a|
      ≤ ((∫ σ in 0..P.ω, h σ * P.pop σ) * C + C) * ε := by
  set N := ∫ σ in 0..P.ω, h σ * P.pop σ with hN
  have D := (M.share_deriv E (c := t - a) ha (by linarith : a ≤ a + ε) hd (by linarith)).1
  have hb : ∀ x ∈ Ioo a (a + ε), |(∫ σ in 0..P.ω, h σ * I (t - a + x) σ) * b x
        - (∫ σ in 0..P.ω, h σ * I (t - a + x) σ) * b x
          * (share P I (t - a + x) x + share P R (t - a + x) x)
        - cut P P.γ x * share P I (t - a + x) x| ≤ N * C + C := fun x hx => by
    have hx0 : 0 < t - a + x := by linarith [hx.1]
    obtain ⟨p1, p2⟩ := M.pressure_mem E hx0
    obtain ⟨n1, n2, n3⟩ := M.share_mem E hx0 (a := x) ⟨ha.trans hx.1.le, (hx.2.trans hd).le⟩
    set j := ∫ σ in 0..P.ω, h σ * I (t - a + x) σ
    set X := share P I (t - a + x) x
    set Y := share P R (t - a + x) x
    have q1 := mul_nonneg p1 (M.setting.hb.nonneg x)
    have q2 : j * b x ≤ N * C := mul_le_mul p2 (M.setting.hb.le x) (M.setting.hb.nonneg x) (p1.trans p2)
    have q3 : cut P P.γ x * X ≤ C * 1 :=
      mul_le_mul (M.setting.hg.le x) (by linarith) n1 M.setting.C_nonneg
    have q4 := mul_nonneg (M.setting.hg.nonneg x) n1
    have q5 := mul_nonneg q1 (by linarith : 0 ≤ 1 - (X + Y))
    have q6 := mul_nonneg q1 (add_nonneg n1 n2)
    have q7 := M.setting.C_nonneg
    rw [abs_le]
    constructor <;> nlinarith
  have hab : a ≤ a + ε := by linarith
  have u1 := ((AEDeriv.id_mul (N * C + C) a (a + ε)).sub D).le_of_nonneg hab
    (ae_of_all _ fun x hx => sub_nonneg.2 (abs_le.1 (hb x hx)).2)
  have u2 := ((AEDeriv.id_mul (N * C + C) a (a + ε)).add D).le_of_nonneg hab
    (ae_of_all _ fun x hx => by linarith [(abs_le.1 (hb x hx)).1])
  simp only [sub_add_cancel, show t - a + (a + ε) = t + ε by ring] at u1 u2
  rw [abs_le]
  constructor <;> linarith

/-- The pressure is uniformly continuous in time. -/
theorem pressure_uniform (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t > 0, ∀ ε ∈ Ico 0 δ,
      |(∫ σ in 0..P.ω, h σ * I (t + ε) σ) - ∫ σ in 0..P.ω, h σ * I t σ| ≤ η := by
  have hω := M.valid.ω_pos.le
  set N := ∫ σ in 0..P.ω, h σ * P.pop σ with hN
  have hN0 : 0 ≤ N := (M.pressure_mem E one_pos).1.trans (M.pressure_mem E one_pos).2
  set F : ℝ → ℝ := (Ioo 0 P.ω).indicator fun σ => h σ * P.pop σ with hF
  have hFi : Integrable F := (integrable_indicator_iff measurableSet_Ioo).2
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hω).1 M.setting.H_int)
  have hF0 : ∀ a, 0 ≤ F a := fun a => indicator_nonneg (fun x hx => M.setting.H_nonneg x hx) a
  have hFin : ∀ {a}, a ∉ Ioo 0 P.ω → F a = 0 := fun ha => indicator_of_notMem ha _
  have toF : ∀ f : ℝ → ℝ, ∫ σ in 0..P.ω, h σ * P.pop σ * f σ = ∫ a, F a * f a := fun f => by
    rw [intervalIntegral.integral_of_le hω, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [hF, indicator]; split_ifs <;> simp
  have hNF : ∫ a, F a = N := by
    have := toF fun _ => 1
    simp only [mul_one] at this; exact this.symm
  have hGi : ∀ t > 0, Integrable fun a => F a * share P I t a := fun t ht => by
    have := (integrable_indicator_iff measurableSet_Ioo).2
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hω).1 (M.integrable_share E ht))
    refine this.congr (ae_of_all _ fun a => ?_)
    simp only [hF, indicator]; split_ifs <;> simp
  set L := N * C + C with hL
  have hL0 : 0 ≤ L := add_nonneg (mul_nonneg hN0 M.setting.C_nonneg) M.setting.C_nonneg
  obtain ⟨δ, hδ, hT⟩ := exists_translate hFi (half_pos hη)
  refine ⟨min δ (η / 2 / (N * L + 1)), lt_min hδ (by positivity), fun t ht ε hε => ?_⟩
  have hε1 : |ε| < δ := by rw [abs_of_nonneg hε.1]; exact hε.2.trans_le (min_le_left _ _)
  have hε2 : N * L * ε ≤ η / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < N * L + 1)).1 (hε.2.le.trans (min_le_right _ _))
    nlinarith [hε.1]
  have hte : 0 < t + ε := by linarith [hε.1]
  have i1 := (hGi _ hte).comp_add_right ε
  have i2 := hGi t ht
  have i3 := hFi.comp_add_right ε
  have i4 : Integrable fun a => |F (a + ε) - F a| := (i3.sub hFi).abs
  rw [← M.pressure_share I (t + ε), ← M.pressure_share I t, toF, toF,
    ← integral_add_right_eq_self (fun a => F a * share P I (t + ε) a) ε, ← integral_sub i1 i2]
  have hpt : ∀ a, |F (a + ε) * share P I (t + ε) (a + ε) - F a * share P I t a|
      ≤ F (a + ε) * (L * ε) + |F (a + ε) - F a| := by
    intro a
    have hLe : 0 ≤ F (a + ε) * (L * ε) := mul_nonneg (hF0 _) (mul_nonneg hL0 hε.1)
    by_cases h1 : a ∈ Ioo 0 P.ω
    · obtain ⟨n1, n2, n3⟩ := M.share_mem E ht (Ioo_subset_Icc_self h1)
      have hx1 : share P I t a ≤ 1 := by linarith
      by_cases h2 : a + ε < P.ω
      · have k1 := M.share_lip E ht h1.1.le hε.1 h2
        rw [show F (a + ε) * share P I (t + ε) (a + ε) - F a * share P I t a
          = F (a + ε) * (share P I (t + ε) (a + ε) - share P I t a)
            + (F (a + ε) - F a) * share P I t a by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (hF0 _)]; exact mul_le_mul_of_nonneg_left k1 (hF0 _)
        · rw [abs_mul, abs_of_nonneg n1]; exact mul_le_of_le_one_right (abs_nonneg _) hx1
      · rw [hFin fun h => h2 h.2]
        simp only [zero_mul, zero_sub, abs_neg, zero_add]
        rw [abs_mul, abs_of_nonneg n1]; exact mul_le_of_le_one_right (abs_nonneg _) hx1
    · rw [hFin h1, zero_mul, sub_zero, sub_zero]
      by_cases h2 : a + ε ∈ Ioo 0 P.ω
      · obtain ⟨n1, n2, n3⟩ := M.share_mem E hte (Ioo_subset_Icc_self h2)
        rw [abs_mul, abs_of_nonneg n1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (by linarith)
      · rw [hFin h2]; simp
  calc |∫ a, (F (a + ε) * share P I (t + ε) (a + ε) - F a * share P I t a)|
      ≤ ∫ a, |F (a + ε) * share P I (t + ε) (a + ε) - F a * share P I t a| := abs_integral_le_integral_abs
    _ ≤ ∫ a, (F (a + ε) * (L * ε) + |F (a + ε) - F a|) :=
        integral_mono (i1.sub i2).abs ((i3.mul_const _).add i4) hpt
    _ = N * (L * ε) + ∫ a, |F (a + ε) - F a| := by
        rw [integral_add (i3.mul_const _) i4, integral_mul_const,
          integral_add_right_eq_self F ε, hNF]
    _ ≤ η := by linarith [hT ε hε1]

/-- A solution of the model gives a `Flow`. -/
theorem flow (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) :
    Flow P.ω (∫ σ in 0..P.ω, h σ * P.pop σ) (cut P P.γ) (cut P P.δ) b (fun σ => h σ * P.pop σ)
      (fun t => ∫ σ in 0..P.ω, h σ * I t σ) (share P I) (share P R) where
  J_nonneg _ ht := (M.pressure_mem E ht).1
  J_le _ ht := (M.pressure_mem E ht).2
  uniform _ hη := M.pressure_uniform E hη
  cohort a ha t ht := by
    have h0 : 0 < t - a + 0 := by linarith
    obtain ⟨n1, n2⟩ := E.newborn _ h0
    obtain ⟨d1, d2⟩ := M.share_deriv E (c := t - a) le_rfl ha.1.le ha.2 h0
    exact ⟨by simp only [share, n1, zero_mul], by simp only [share, n2, zero_mul], d1, d2⟩
  integrable _ ht := M.integrable_share E ht
  pressure t _ := M.pressure_share I t

/-- Somebody who is infected at time `t` is still partly infected at any later age below `ω`. -/
theorem share_pos (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {t a s : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hd : a + s < P.ω) (hI : 0 < share P I t a) : 0 < share P I (t + s) (a + s) := by
  have D := (M.share_deriv E (c := t - a) ha (by linarith : a ≤ a + s) hd (by linarith)).1
  have := D.pos_of_pos (by linarith) (K := C) (ae_of_all _ fun x hx => by
    have hx0 : 0 < t - a + x := by linarith [hx.1]
    obtain ⟨n1, n2, n3⟩ := M.share_mem E hx0 (a := x) ⟨ha.trans hx.1.le, (hx.2.trans hd).le⟩
    have q1 := mul_nonneg (mul_nonneg (M.pressure_mem E hx0).1 (M.setting.hb.nonneg x)) (sub_nonneg.2 n3)
    have q2 := mul_le_mul_of_nonneg_right (M.setting.hg.le x) n1
    linarith) (by simpa only [sub_add_cancel] using hI)
  rwa [show t - a + (a + s) = t + s by ring] at this

/-- If somebody is infected at some time, there is pressure at some time: the infected reach the ages at which
they infect others. -/
theorem exists_pressure (M : Mix P C ℓ b h) (E : P.IsSolutionAE S I R) {t : ℝ} (ht : 0 < t)
    (hI : 0 < ∫ a in 0..P.ω, I t a) : ∃ t₀ > 0, 0 < ∫ σ in 0..P.ω, h σ * I t₀ σ := by
  have hω := M.valid.ω_pos
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, hH⟩ := M.setting.H_pos
  -- otherwise at each time almost nobody is infected at the ages above `c`
  have h1 : ∀ t' > 0, ∀ᵐ a, a ∈ Ioo c P.ω → share P I t' a = 0 := by
    intro t' ht'
    have h2 : ∫ σ in Ioo 0 P.ω, h σ * I t' σ = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hω.le]
      exact le_antisymm (hcon t' ht') (M.pressure_mem E ht').1
    rw [integral_eq_zero_iff_of_nonneg_ae] at h2
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h2] with a h3 ha
      have ha' : a ∈ Ioo 0 P.ω := ⟨hc.1.trans_lt ha.1, ha.2⟩
      have h4 : h a * P.pop a * share P I t' a = 0 := by
        rw [mul_assoc, M.pop_share I t' ha.2]; exact h3 ha'
      exact (mul_eq_zero.1 h4).resolve_left (hH a ha).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ using
        mul_nonneg (M.hh.nonneg σ) (E.nonneg t' ht' σ (Ioo_subset_Icc_self hσ)).2.1
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hω.le).1 (M.integrable_I E ht')
  have h2 : ∀ᵐ a : ℝ, ∀ q : ℚ, 0 ≤ (q : ℝ) → a + q ∈ Ioo c P.ω → share P I (t + q) (a + q) = 0 := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 ≤ (q : ℝ)
    · filter_upwards [(measurePreserving_add_right volume (q : ℝ)).quasiMeasurePreserving.ae
        (h1 (t + q) (by linarith))] with a h3 _ using h3
    · exact ae_of_all _ fun a h3 => absurd h3 hq
  -- so almost nobody is infected at time `t`
  have h3 : ∫ a in 0..P.ω, I t a = 0 := by
    rw [intervalIntegral.integral_of_le hω.le, integral_Ioc_eq_integral_Ioo]
    refine integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
    filter_upwards [h2] with a h3 ha
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (sub_lt_sub_right hc.2 a) (sub_pos.2 ha.2))
    have q1 := (le_max_left _ _).trans_lt hq1
    have q2 := (le_max_right _ _).trans_lt hq1
    have h4 := h3 q q2.le ⟨by linarith, by linarith⟩
    have h5 : share P I t a = 0 := by
      by_contra hne
      have := M.share_pos E ht ha.1.le q2.le (by linarith)
        (lt_of_le_of_ne (M.share_mem E ht (Ioo_subset_Icc_self ha)).1 (Ne.symm hne))
      exact this.ne' h4
    rw [← M.pop_share I t ha.2, h5, mul_zero]; rfl
  exact hI.ne' h3

end Mix

end SIRS.AgeStructure
