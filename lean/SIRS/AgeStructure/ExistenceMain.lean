module

public import SIRS.AgeStructure.ConvergenceMain
public import SIRS.AgeStructure.ModelMild

@[expose] public section

/-!
# SIRS with age structure: every start has exactly one solution

`existence`, `start`, `almostEqual` and `settling` prove the statements of `ExistenceStatement`.
`isStart_const` is an example of an admissible state: the same share is infected at every age.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

variable {P : Params}

theorem shares_ext_of_mul {c : ℝ} (hc : c ≠ 0) {q q' : Shares} (h1 : c * q.1 = c * q'.1)
    (h2 : c * q.2.1 = c * q'.2.1) (h3 : c * q.2.2 = c * q'.2.2) : q = q' :=
  Prod.ext (mul_left_cancel₀ hc h1) (Prod.ext (mul_left_cancel₀ hc h2) (mul_left_cancel₀ hc h3))

/-- A solution of the model, its shares and their start. -/
theorem exists_mild_startsAt (hV : P.Valid) {C : ℝ} (hS : Rates P.ω C (cut P P.γ) (cut P P.δ) (kernel P))
    {S I R : ℝ → ℝ → ℝ} (E : P.IsSolutionAE S I R) :
    ∃ q u, Mild P.ω (cut P P.γ) (cut P P.δ) (kernel P) q u ∧ (∀ x, IsShares (q x)) ∧
      (∀ x, x ∉ Ico 0 P.ω → q x = allSus) ∧
      (∀ t > 0, ∀ a ∈ Icc 0 P.ω, S t a = P.pop a * (u t a).1 ∧ I t a = P.pop a * (u t a).2.1 ∧
        R t a = P.pop a * (u t a).2.2) ∧
      P.StartsAt S I R (fun a => P.pop a * (q a).1) (fun a => P.pop a * (q a).2.1)
        (fun a => P.pop a * (q a).2.2) := by
  obtain ⟨q, u, H, hq, hq0, hu⟩ := exists_mild_of_solution hV hS E
  refine ⟨q, u, H, hq, hq0, hu, fun a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H.startsAt hV hS a ha
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ a + t ∈ Icc 0 P.ω := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 ha.2))] with t h4 h5
    have h4 : 0 < t := h4
    have h5 : t < P.ω - a := h5
    exact ⟨h4, by linarith [ha.1], by linarith⟩
  exact ⟨h1.congr' (hev.mono fun t h => (hu t h.1 _ h.2).1.symm),
    h2.congr' (hev.mono fun t h => (hu t h.1 _ h.2).2.1.symm),
    h3.congr' (hev.mono fun t h => (hu t h.1 _ h.2).2.2.symm)⟩

/-- A solution starts in one state only. -/
theorem startsAt_unique {S I R : ℝ → ℝ → ℝ} {S₀ I₀ R₀ S₀' I₀' R₀' : ℝ → ℝ} (h : P.StartsAt S I R S₀ I₀ R₀)
    (h' : P.StartsAt S I R S₀' I₀' R₀') {a : ℝ} (ha : a ∈ Ico 0 P.ω) :
    S₀ a = S₀' a ∧ I₀ a = I₀' a ∧ R₀ a = R₀' a :=
  ⟨tendsto_nhds_unique (h a ha).1 (h' a ha).1, tendsto_nhds_unique (h a ha).2.1 (h' a ha).2.1,
    tendsto_nhds_unique (h a ha).2.2 (h' a ha).2.2⟩

/-- Two solutions whose starts agree at almost every age agree for all who are born after time `0` and for all
whose shares agree at time `0`. -/
theorem agree (hV : P.Valid) {S I R S' I' R' : ℝ → ℝ → ℝ} {S₀ I₀ R₀ S₀' I₀' R₀' : ℝ → ℝ}
    (E : P.IsSolutionAE S I R) (h : P.StartsAt S I R S₀ I₀ R₀)
    (E' : P.IsSolutionAE S' I' R') (h' : P.StartsAt S' I' R' S₀' I₀' R₀')
    (hae : ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), S₀ a = S₀' a ∧ I₀ a = I₀' a ∧ R₀ a = R₀' a)
    {t a : ℝ} (ht : 0 < t) (ha : a ∈ Icc 0 P.ω)
    (hx : a - t ∈ Ico 0 P.ω → S₀ (a - t) = S₀' (a - t) ∧ I₀ (a - t) = I₀' (a - t) ∧ R₀ (a - t) = R₀' (a - t)) :
    S t a = S' t a ∧ I t a = I' t a ∧ R t a = R' t a := by
  obtain ⟨C, hS⟩ := exists_rates hV
  obtain ⟨q, u, H, -, hq0, hu, hs⟩ := exists_mild_startsAt hV hS E
  obtain ⟨q', u', H', -, hq0', hu', hs'⟩ := exists_mild_startsAt hV hS E'
  have hqq : ∀ x, (x ∈ Ico 0 P.ω → S₀ x = S₀' x ∧ I₀ x = I₀' x ∧ R₀ x = R₀' x) → q x = q' x := by
    intro x hx
    by_cases h1 : x ∈ Ico 0 P.ω
    · obtain ⟨a1, a2, a3⟩ := hx h1
      obtain ⟨b1, b2, b3⟩ := startsAt_unique h hs h1
      obtain ⟨c1, c2, c3⟩ := startsAt_unique h' hs' h1
      exact shares_ext_of_mul (pop_pos hV h1.2).ne' (by rw [← b1, ← c1, a1]) (by rw [← b2, ← c2, a2])
        (by rw [← b3, ← c3, a3])
    · rw [hq0 x h1, hq0' x h1]
  have hqa : ∀ᵐ x, q x = q' x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae, Measure.ae_ne volume (0 : ℝ)] with x h1 h2
    exact hqq x fun h3 => h1 ⟨lt_of_le_of_ne h3.1 h2.symm, h3.2⟩
  have h1 := H.unique hS H' hqa (hqq _ hx) ht.le
  rw [sub_add_cancel] at h1
  obtain ⟨a1, a2, a3⟩ := hu t ht a ha
  obtain ⟨b1, b2, b3⟩ := hu' t ht a ha
  rw [a1, a2, a3, b1, b2, b3, h1]
  exact ⟨rfl, rfl, rfl⟩

theorem exists_solution (hV : P.Valid) {S₀ I₀ R₀ : ℝ → ℝ} (h : P.IsStart S₀ I₀ R₀) :
    ∃ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R ∧ P.StartsAt S I R S₀ I₀ R₀ := by
  classical
  obtain ⟨C, hS⟩ := exists_rates hV
  let f : ℝ → Shares := fun a => (S₀ a * (P.pop a)⁻¹, I₀ a * (P.pop a)⁻¹, R₀ a * (P.pop a)⁻¹)
  let q : ℝ → Shares := (Ico 0 P.ω).piecewise f fun _ => allSus
  have hqf : ∀ x ∈ Ico 0 P.ω, q x = f x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hq0 : ∀ x, x ∉ Ico 0 P.ω → q x = allSus := fun x hx => piecewise_eq_of_notMem _ _ _ hx
  have hq : ∀ x, IsShares (q x) := fun x => by
    by_cases hx : x ∈ Ico 0 P.ω
    · have hp := pop_pos hV hx.2
      have hi := inv_nonneg.2 hp.le
      obtain ⟨h1, h2, h3⟩ := h.nonneg x hx
      rw [hqf x hx]
      refine ⟨mul_nonneg h1 hi, mul_nonneg h2 hi, mul_nonneg h3 hi, ?_⟩
      simp only [f]
      rw [← add_mul, ← add_mul, h.total x hx, mul_inv_cancel₀ hp.ne']
    · rw [hq0 x hx]; exact allSus_isShares
  have hqm : AEMeasurable q := by
    have hpm : AEMeasurable (fun a => (P.pop a)⁻¹) (volume.restrict (Ioo 0 P.ω)) :=
      (((pop_continuousOn hV).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).inv
    refine (AEStronglyMeasurable.piecewise measurableSet_Ico.nullMeasurableSet ?_
      aestronglyMeasurable_const).aemeasurable
    rw [← restrict_Ioo_eq_restrict_Ico]
    exact ((h.measurable.1.mul hpm).prodMk
      ((h.measurable.2.1.mul hpm).prodMk (h.measurable.2.2.mul hpm))).aestronglyMeasurable
  obtain ⟨u, p, H, hpm, hp⟩ := hS.exists_mild' hqm fun x => (hq x).norm_le
  refine ⟨_, _, _, H.isSolution hV hS hq (fun x hx => hq0 x fun h => absurd h.1 (not_le.2 hx)) hpm hp,
    fun a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H.startsAt hV hS a ha
  have hne := (pop_pos hV ha.2).ne'
  have e : ∀ x : ℝ, P.pop a * (x * (P.pop a)⁻¹) = x := fun x => by field_simp
  simp only [hqf a ha, f, e] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Existence and uniqueness**, Proposition 2.2 of the paper. -/
theorem existence : ExistenceTheorem := by
  intro P hV S₀ I₀ R₀ h
  obtain ⟨S, I, R, E, hs⟩ := exists_solution hV h
  refine ⟨S, I, R, E, hs, fun S' I' R' E' hs' t ht => ?_⟩
  have key : ∀ a ∈ Icc 0 P.ω, S' t a = S t a ∧ I' t a = I t a ∧ R' t a = R t a := fun a ha =>
    agree hV E' hs' E hs (ae_of_all _ fun _ => ⟨rfl, rfl, rfl⟩) ht ha fun _ => ⟨rfl, rfl, rfl⟩
  exact ⟨fun a ha => (key a ha).1, fun a ha => (key a ha).2.1, fun a ha => (key a ha).2.2⟩

/-- **Every solution has a start.** -/
theorem start : StartTheorem := by
  intro P hV S I R E
  obtain ⟨C, hS⟩ := exists_rates hV
  obtain ⟨q, u, H, hq, -, -, hs⟩ := exists_mild_startsAt hV hS E
  have hpm : AEMeasurable P.pop (volume.restrict (Ioo 0 P.ω)) :=
    ((pop_continuousOn hV).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hqm := H.start_measurable hS
  refine ⟨_, _, _, ⟨⟨hpm.mul hqm.fst, hpm.mul hqm.snd.fst, hpm.mul hqm.snd.snd⟩, fun a _ => ?_, fun a _ => ?_⟩,
    hs, fun S₀' I₀' R₀' hs' => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hq a
    have h0 := pop_nonneg hV a
    exact ⟨mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3⟩
  · simp only [Pi.mul_apply]
    rw [← mul_add, ← mul_add, (hq a).2.2.2, mul_one]
  · exact ⟨fun a ha => (startsAt_unique hs' hs ha).1, fun a ha => (startsAt_unique hs' hs ha).2.1,
      fun a ha => (startsAt_unique hs' hs ha).2.2⟩

/-- **Null sets do not matter.** -/
theorem almostEqual : AlmostEqualTheorem := by
  intro P hV S I R S' I' R' S₀ I₀ R₀ S₀' I₀' R₀' E h E' h' hae t ht
  refine ⟨?_, fun a ha hat => agree hV E h E' h' hae ht ha fun h1 => absurd h1.1 (by linarith)⟩
  have h1 := (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).1 hae)
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae (Measure.ae_ne volume t),
    ae_restrict_mem measurableSet_Ioo] with a h2 h3 ha
  exact agree hV E h E' h' hae ht (Ioo_subset_Icc_self ha) fun h4 =>
    h2 ⟨lt_of_le_of_ne h4.1 (sub_ne_zero.2 h3).symm, h4.2⟩

/-- If somebody is infected at time `0`, somebody is infected at some later time: otherwise the limit for
`t → 0` would vanish at almost every age. -/
theorem infected_of_start (hV : P.Valid) {S I R : ℝ → ℝ → ℝ} {S₀ I₀ R₀ : ℝ → ℝ} (E : P.IsSolutionAE S I R)
    (h : P.StartsAt S I R S₀ I₀ R₀) (hI : 0 < ∫ a in 0..P.ω, I₀ a) : ∃ t > 0, 0 < ∫ a in 0..P.ω, I t a := by
  have hω := hV.ω_pos
  by_contra hcon
  push Not at hcon
  have hzero : ∀ t > 0, ∀ᵐ a, a ∈ Ioo 0 P.ω → I t a = 0 := by
    intro t ht
    have h0 : ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), 0 ≤ I t a := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
        using (E.nonneg t ht a (Ioo_subset_Icc_self ha)).2.1
    have h1 : IntegrableOn (I t) (Ioo 0 P.ω) := by
      refine Integrable.of_bound (C := P.B) (E.measurable t ht).2.1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
      have ha' := Ioo_subset_Icc_self ha
      obtain ⟨n1, n2, n3⟩ := E.nonneg t ht a ha'
      rw [Real.norm_of_nonneg n2]
      linarith [E.total t ht a ha', pop_le hV ha']
    have h2 := hcon t ht
    rw [intervalIntegral.integral_of_le hω.le, integral_Ioc_eq_integral_Ioo] at h2
    exact (ae_restrict_iff' measurableSet_Ioo).1
      ((integral_eq_zero_iff_of_nonneg_ae h0 h1).1 (le_antisymm h2 (integral_nonneg_of_ae h0)))
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  have h1 : ∀ᵐ a, ∀ n, a + ε n ∈ Ioo 0 P.ω → I (ε n) (a + ε n) = 0 := ae_all_iff.2 fun n =>
    (measurePreserving_add_right volume (ε n)).quasiMeasurePreserving.ae (hzero _ (hε n))
  have h2 : ∫ a in 0..P.ω, I₀ a = 0 := by
    rw [intervalIntegral.integral_of_le hω.le, integral_Ioc_eq_integral_Ioo]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioo] with a h3 ha
    refine tendsto_nhds_unique ((h a ⟨ha.1.le, ha.2⟩).2.1.comp hε0) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hε0.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 ha.2)))] with n hn
    have hn : ε n < P.ω - a := hn
    exact (h3 n ⟨by linarith [ha.1, hε n], by linarith⟩).symm
  exact hI.ne' h2

/-- **From every start with infection to the equilibrium.** -/
theorem settling : SettlingTheorem := by
  intro P hV hsep hslow hR
  obtain ⟨S', I', R', E', hconv⟩ := convergence P hV hsep hslow hR
  refine ⟨S', I', R', E', fun S₀ I₀ R₀ h hI => ?_⟩
  obtain ⟨S, I, R, E, hs, huniq⟩ := existence P hV S₀ I₀ R₀ h
  exact ⟨S, I, R, E, hs, huniq, hconv S I R E (infected_of_start hV E hs hI)⟩

/-- Example of an admissible state: at every age the share `θ` is infected and the rest is susceptible. -/
theorem isStart_const (hV : P.Valid) {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) :
    P.IsStart (fun a => (1 - θ) * P.pop a) (fun a => θ * P.pop a) fun _ => 0 := by
  have hm : AEMeasurable P.pop (volume.restrict (Ioo 0 P.ω)) :=
    ((pop_continuousOn hV).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  exact ⟨⟨hm.const_mul _, hm.const_mul _, aemeasurable_const⟩, fun a _ =>
    ⟨mul_nonneg (by linarith [h.2]) (pop_nonneg hV a), mul_nonneg h.1 (pop_nonneg hV a), le_rfl⟩,
    fun a _ => by ring⟩

end SIRS.AgeStructure
