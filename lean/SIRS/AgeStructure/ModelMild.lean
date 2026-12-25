module

public import SIRS.AgeStructure.ExistenceStatement
public import SIRS.AgeStructure.MildProperties

@[expose] public section

/-!
# The model and the integral equation

For parameters that satisfy the assumptions of the paper, `S = pop * s`, `I = pop * i`, `R = pop * r` turns the
solutions `(s, i, r)` of the integral equation into solutions of the model (`Mild.isSolution`,
`Mild.startsAt`), and every solution of the model arises in this way (`exists_mild_of_solution`). Mixing need
not be separable.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- The weight of infected people of age `σ` in the force of infection on people of age `a`. -/
noncomputable def kernel (P : Params) (a σ : ℝ) : ℝ := P.βext a σ * cut P P.pop σ

/-- All are susceptible. -/
def allSus : Shares := (1, 0, 0)

theorem allSus_isShares : IsShares allSus := by simp [IsShares, allSus]

variable {P : Params}

theorem exists_rates (hV : P.Valid) : ∃ C, Rates P.ω C (cut P P.γ) (cut P P.δ) (kernel P) := by
  obtain ⟨C, hC⟩ := hV.bounded
  have hω := hV.ω_pos
  have hB := hV.B_pos
  have hmid : P.ω / 2 ∈ Ioo 0 P.ω := ⟨by linarith, by linarith⟩
  have hC0 : 0 ≤ C := (hC _ hmid).1.1.trans (hC _ hmid).1.2
  have h1 : C ≤ C * (1 + P.B) := le_mul_of_one_le_right hC0 (by linarith)
  have h2 : C * P.B ≤ C * (1 + P.B) := mul_le_mul_of_nonneg_left (by linarith) hC0
  have hC1 : 0 ≤ C * (1 + P.B) := hC0.trans h1
  have hpop : Measurable (cut P P.pop) := by
    classical
    have := ((pop_continuousOn hV).mono Ioo_subset_Icc_self).measurable_piecewise (g := fun _ => 0)
      continuousOn_const measurableSet_Ioo
    rwa [show (Ioo 0 P.ω).piecewise P.pop (fun _ => 0) = cut P P.pop from piecewise_eq_indicator] at this
  have hβ : Measurable (Function.uncurry P.βext) :=
    Measurable.ite ((measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd))
      hV.β_measurable measurable_const
  refine ⟨C * (1 + P.B), hω, cut_rate hV.γ_measurable hC1 fun a ha => ?_,
    cut_rate hV.δ_measurable hC1 fun a ha => ?_, hβ.mul (hpop.comp measurable_snd), fun a σ => ?_,
    fun a ha => ⟨indicator_of_notMem ha _, indicator_of_notMem ha _, fun σ => ?_⟩⟩
  · exact ⟨(hC a ha).2.1.1, (hC a ha).2.1.2.trans h1⟩
  · exact ⟨(hC a ha).2.2.1.1, (hC a ha).2.2.1.2.trans h1⟩
  · by_cases h : a ∈ Ioo 0 P.ω ∧ σ ∈ Ioo 0 P.ω
    · obtain ⟨b1, b2⟩ := (hC a h.1).2.2.2 σ h.2
      have p1 := pop_nonneg hV σ
      rw [kernel, Params.βext, ite_eq_left h, cut_eq _ h.2]
      exact ⟨mul_nonneg b1 p1, (mul_le_mul b2 (pop_le hV (Ioo_subset_Icc_self h.2)) p1 hC0).trans h2⟩
    · rw [kernel, Params.βext, ite_eq_right h, zero_mul]; exact ⟨le_rfl, hC1⟩
  · rw [kernel, Params.βext, ite_eq_right fun h => ha h.1, zero_mul]

/-- The force of infection in terms of the shares. -/
theorem force_eq_press (hV : P.Valid) {I : ℝ → ℝ} {u : ℝ → ℝ → Shares} {t : ℝ}
    (hI : ∀ σ ∈ Ioo 0 P.ω, I σ = P.pop σ * (u t σ).2.1 ∧ IsShares (u t σ)) {a : ℝ} (ha : a ∈ Ioo 0 P.ω) :
    P.force I a = press P.ω (kernel P) u t a := by
  rw [Params.force, press, intervalIntegral.integral_of_le hV.ω_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI σ hσ
  simp only [kernel, Params.βext]
  rw [ite_eq_left ⟨ha, hσ⟩, cut_eq _ hσ, cl_eq ⟨h3, by linarith⟩, h1, mul_assoc]

/-- The right-hand side for shares. -/
theorem rhs_eq (hV : P.Valid) {I : ℝ → ℝ} {u : ℝ → ℝ → Shares} {t : ℝ}
    (hI : ∀ σ ∈ Ioo 0 P.ω, I σ = P.pop σ * (u t σ).2.1 ∧ IsShares (u t σ)) {a : ℝ} (ha : a ∈ Ioo 0 P.ω) :
    rhs P.ω (cut P P.γ) (cut P P.δ) (kernel P) u t a
      = (-(P.force I a * (u t a).1) + P.δ a * (u t a).2.2, P.force I a * (u t a).1 - P.γ a * (u t a).2.1,
        P.γ a * (u t a).2.1 - P.δ a * (u t a).2.2) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := hI a ha
  rw [rhs, field, ← force_eq_press hV hI ha, cut_eq _ ha, cut_eq _ ha, cl_eq ⟨h2, by linarith⟩,
    cl_eq ⟨h3, by linarith⟩, cl_eq ⟨h4, by linarith⟩]

theorem pop_deriv' (hV : P.Valid) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < P.ω) :
    AEDeriv P.pop (fun t => -P.μ t * P.pop t) a b := by
  obtain ⟨e, hbe, he⟩ := exists_between hb
  exact (pop_deriv hV ⟨(ha.trans hab).trans_lt hbe, he⟩).mono ha hab hbe.le

section forward

variable {C : ℝ} {q : ℝ → Shares} {u : ℝ → ℝ → Shares}

/-- The equations of the model along the people born at time `c`. -/
theorem Mild.model_deriv (hV : P.Valid) (S : Rates P.ω C (cut P P.γ) (cut P P.δ) (kernel P))
    (H : Mild P.ω (cut P P.γ) (cut P P.δ) (kernel P) q u) (hq : ∀ x, IsShares (q x)) {c a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < P.ω) (hc : 0 ≤ c + a) :
    AEDeriv (fun z => P.pop z * (u (c + z) z).1)
      (fun z => -(P.μ z + P.force (fun σ => P.pop σ * (u (c + z) σ).2.1) z) * (P.pop z * (u (c + z) z).1)
        + P.δ z * (P.pop z * (u (c + z) z).2.2)) a b ∧
    AEDeriv (fun z => P.pop z * (u (c + z) z).2.1)
      (fun z => P.force (fun σ => P.pop σ * (u (c + z) σ).2.1) z * (P.pop z * (u (c + z) z).1)
        - (P.μ z + P.γ z) * (P.pop z * (u (c + z) z).2.1)) a b ∧
    AEDeriv (fun z => P.pop z * (u (c + z) z).2.2)
      (fun z => P.γ z * (P.pop z * (u (c + z) z).2.1)
        - (P.μ z + P.δ z) * (P.pop z * (u (c + z) z).2.2)) a b := by
  have hp := pop_deriv' hV ha hab hb
  have hr : ∀ z ∈ Ioo a b, _ := fun z hz => rhs_eq hV (u := u) (t := c + z)
    (I := fun σ => P.pop σ * (u (c + z) σ).2.1)
    (fun σ _ => ⟨rfl, H.mem S hq (by linarith [hz.1]) σ⟩) (a := z) ⟨ha.trans_lt hz.1, hz.2.trans hb⟩
  refine ⟨(hp.mul (H.deriv_fst hc hab)).congr' (ae_of_all _ fun z hz => ?_),
    (hp.mul (H.deriv_snd hc hab)).congr' (ae_of_all _ fun z hz => ?_),
    (hp.mul (H.deriv_trd hc hab)).congr' (ae_of_all _ fun z hz => ?_)⟩ <;> rw [hr z hz] <;> ring

theorem Mild.isSolution (hV : P.Valid) (S : Rates P.ω C (cut P P.γ) (cut P P.δ) (kernel P))
    (H : Mild P.ω (cut P P.γ) (cut P P.δ) (kernel P) q u) (hq : ∀ x, IsShares (q x))
    (hq0 : ∀ x < 0, q x = allSus) {p : ℝ → ℝ → ℝ} (hpm : Measurable (Function.uncurry p))
    (hp : ∀ t ≥ 0, ∀ a, press P.ω (kernel P) u t a = p t a) :
    P.IsSolutionAE (fun t a => P.pop a * (u t a).1) (fun t a => P.pop a * (u t a).2.1)
      (fun t a => P.pop a * (u t a).2.2) := by
  have hω := hV.ω_pos
  have hpc := pop_continuousOn hV
  have hpm' : AEMeasurable P.pop (volume.restrict (Ioo 0 P.ω)) :=
    (hpc.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hsum : ∀ t > 0, ∀ a, P.pop a * (u t a).1 + P.pop a * (u t a).2.1 + P.pop a * (u t a).2.2 = P.pop a :=
    fun t ht a => by rw [← mul_add, ← mul_add, (H.mem S hq ht.le a).2.2.2, mul_one]
  -- continuity in age for `t ≥ ω`
  have hcont : ∀ π : Shares →L[ℝ] ℝ, (∀ s, IsShares s → 0 ≤ π s ∧ π s ≤ 1) → ∀ t ≥ P.ω,
      ContinuousOn (fun a => P.pop a * π (u t a)) (Icc 0 P.ω) := by
    intro π hπ t ht a ha
    have ht0 : 0 ≤ t := hω.le.trans ht
    rcases ha.2.lt_or_eq with h | h
    · have h1 := (H.continuousWithinAt S hq0 hpm hp ht ⟨ha.1, h⟩)
      have h2 : ContinuousWithinAt (fun a => P.pop a * π (u t a)) (Ico 0 P.ω) a :=
        ((hpc a ha).mono Ico_subset_Icc_self).mul (π.continuous.continuousAt.comp_continuousWithinAt h1)
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x h3 h4
        using ⟨h3.1, h4⟩
    · subst h
      have h1 : Tendsto P.pop (𝓝[Icc 0 P.ω] P.ω) (𝓝 0) := by
        have := hpc P.ω ha
        rwa [ContinuousWithinAt, pop_end] at this
      rw [ContinuousWithinAt, pop_end, zero_mul]
      refine squeeze_zero (fun x => ?_) (fun x => ?_) h1
      · exact mul_nonneg (pop_nonneg hV x) (hπ _ (H.mem S hq ht0 x)).1
      · exact mul_le_of_le_one_right (pop_nonneg hV x) (hπ _ (H.mem S hq ht0 x)).2
  refine ⟨fun t ht => ⟨hpm'.mul (H.measurable t ht).fst, hpm'.mul (H.measurable t ht).snd.fst,
      hpm'.mul (H.measurable t ht).snd.snd⟩,
    fun t _ ht => ⟨hcont fstL (fun s h => ⟨h.1, ?_⟩) t ht, hcont sndL (fun s h => ⟨h.2.1, ?_⟩) t ht,
      hcont trdL (fun s h => ⟨h.2.2.1, ?_⟩) t ht⟩,
    fun c a b ha hab hb hc => ?_, fun t ht a _ => ?_, fun t ht a _ => hsum t ht a, fun t ht => ?_,
    fun t ht => ?_, fun c => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    change s.1 ≤ 1; linarith
  · obtain ⟨h1, h2, h3, h4⟩ := h
    change s.2.1 ≤ 1; linarith
  · obtain ⟨h1, h2, h3, h4⟩ := h
    change s.2.2 ≤ 1; linarith
  · obtain ⟨d1, d2, d3⟩ := H.model_deriv hV S hq ha hab hb hc.le
    exact ⟨d1.1, d2.1, d3.1⟩
  · obtain ⟨h1, h2, h3, -⟩ := H.mem S hq ht.le a
    have h0 := pop_nonneg hV a
    exact ⟨mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3⟩
  · simp only [hsum t ht]
    rw [H.newborn S hq0 ht, pop_zero hV]
    have : ∫ a in 0..P.ω, P.m a * P.pop a = P.B * ∫ a in 0..P.ω, P.m a * P.survival a := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext a; rw [Params.pop]; ring
    rw [this, hV.net_reproduction]; rfl
  · simp [H.newborn S hq0 ht, allSus]
  · -- cover the ages by intervals with rational ends
    have h1 : ∀ᵐ z, ∀ r s : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) ≤ s → (s : ℝ) < P.ω → 0 ≤ c + r → z ∈ Ioo (r : ℝ) s → _ :=
      ae_all_iff.2 fun r => ae_all_iff.2 fun s => by
        by_cases h : 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ s ∧ (s : ℝ) < P.ω ∧ 0 ≤ c + r
        · obtain ⟨d1, d2, d3⟩ := H.model_deriv hV S hq h.1 h.2.1 h.2.2.1 h.2.2.2
          filter_upwards [d1.2, d2.2, d3.2] with z e1 e2 e3 _ _ _ _ hz using And.intro (e1 hz) (And.intro (e2 hz) (e3 hz))
        · exact ae_of_all _ fun z h1 h2 h3 h4 _ => absurd ⟨h1, h2, h3, h4⟩ h
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioo] with z hz hz' hc
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hz'.1 (by linarith : -c < z))
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hz'.2
    exact hz r s ((le_max_left _ _).trans hr1.le) (hr2.trans hs1).le hs2
      (by linarith [(le_max_right 0 (-c)).trans hr1.le]) ⟨hr2, hs1⟩

theorem Mild.tendsto_start (S : Rates P.ω C (cut P P.γ) (cut P P.δ) (kernel P))
    (H : Mild P.ω (cut P P.γ) (cut P P.δ) (kernel P) q u) (x : ℝ) :
    Tendsto (fun t => u t (x + t)) (𝓝[>] 0) (𝓝 (q x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun t : ℝ => (C * P.ω + C) * |t|) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (C * P.ω + C) * |t|) (𝓝 0) (𝓝 ((C * P.ω + C) * |0|)) :=
      (by fun_prop : Continuous fun t : ℝ => (C * P.ω + C) * |t|).tendsto 0
    rw [abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := H.lip_abs S le_rfl (le_of_lt ht) x
  rwa [sub_zero, H.start] at this

theorem Mild.startsAt (hV : P.Valid) (S : Rates P.ω C (cut P P.γ) (cut P P.δ) (kernel P))
    (H : Mild P.ω (cut P P.γ) (cut P P.δ) (kernel P) q u) :
    P.StartsAt (fun t a => P.pop a * (u t a).1) (fun t a => P.pop a * (u t a).2.1)
      (fun t a => P.pop a * (u t a).2.2) (fun a => P.pop a * (q a).1) (fun a => P.pop a * (q a).2.1)
      (fun a => P.pop a * (q a).2.2) := by
  intro a ha
  have h1 : Tendsto (fun t => P.pop (a + t)) (𝓝[>] 0) (𝓝 (P.pop a)) := by
    refine (pop_continuousOn hV a ⟨ha.1, ha.2.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => a + t) (𝓝 0) (𝓝 (a + 0)) := (continuous_const_add a).tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 ha.2))]
        with t h2 h3
      have h2 : 0 < t := h2
      have h3 : t < P.ω - a := h3
      exact ⟨by linarith [ha.1], by linarith⟩
  have h2 := H.tendsto_start S a
  exact ⟨h1.mul ((fstL.continuous.tendsto _).comp h2), h1.mul ((sndL.continuous.tendsto _).comp h2),
    h1.mul ((trdL.continuous.tendsto _).comp h2)⟩

/-- The start of a solution is measurable. -/
theorem Mild.start_measurable (S : Rates P.ω C (cut P P.γ) (cut P P.δ) (kernel P))
    (H : Mild P.ω (cut P P.γ) (cut P P.δ) (kernel P) q u) :
    AEMeasurable q (volume.restrict (Ioo 0 P.ω)) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  have hm : ∀ n, AEMeasurable (fun a => (Ioo 0 P.ω).indicator (u (ε n)) (a + ε n))
      (volume.restrict (Ioo 0 P.ω)) := fun n =>
    ((aemeasurable_indicator_iff measurableSet_Ioo).2 (H.measurable _ (hε n))).comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (ε n)).quasiMeasurePreserving |>.restrict
  refine aemeasurable_of_tendsto_metrizable_ae atTop hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  refine ((H.tendsto_start S a).comp hε0).congr' ?_
  filter_upwards [hε0.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 ha.2)))] with n hn
  have hn : ε n < P.ω - a := hn
  exact (indicator_of_mem (show a + ε n ∈ Ioo 0 P.ω from ⟨by linarith [ha.1, hε n], by linarith⟩) _).symm

end forward

/-! ### Every solution of the model solves the integral equation -/

section backward

variable {C : ℝ} {S I R : ℝ → ℝ → ℝ}

/-- The shares of a solution. All are susceptible before birth. -/
noncomputable def raw (P : Params) (S I R : ℝ → ℝ → ℝ) (t a : ℝ) : Shares :=
  if a ≤ 0 then allSus else (S t a * (P.pop a)⁻¹, I t a * (P.pop a)⁻¹, R t a * (P.pop a)⁻¹)

theorem raw_eq (hV : P.Valid) (E : P.IsSolutionAE S I R) {t a : ℝ} (ht : 0 < t) (ha : a ∈ Ico 0 P.ω) :
    raw P S I R t a = (S t a * (P.pop a)⁻¹, I t a * (P.pop a)⁻¹, R t a * (P.pop a)⁻¹) := by
  rcases ha.1.eq_or_lt with h | h
  · obtain ⟨h1, h2⟩ := E.newborn t ht
    have h3 := E.total t ht 0 ⟨le_rfl, hV.ω_pos.le⟩
    have h4 := (pop_pos hV hV.ω_pos).ne'
    rw [← h, raw, ite_eq_left le_rfl, h1, h2, show S t 0 = P.pop 0 by linarith, mul_inv_cancel₀ h4, zero_mul]
    rfl
  · rw [raw, ite_eq_right (not_le.2 h)]

theorem raw_mem (hV : P.Valid) (E : P.IsSolutionAE S I R) {t a : ℝ} (ht : 0 < t) (ha : a < P.ω) :
    IsShares (raw P S I R t a) := by
  rcases le_or_gt a 0 with h | h
  · rw [raw, ite_eq_left h]; exact allSus_isShares
  · have hp := pop_pos hV ha
    obtain ⟨h1, h2, h3⟩ := E.nonneg t ht a ⟨h.le, ha.le⟩
    have hi := inv_nonneg.2 hp.le
    rw [raw_eq hV E ht ⟨h.le, ha⟩]
    refine ⟨mul_nonneg h1 hi, mul_nonneg h2 hi, mul_nonneg h3 hi, ?_⟩
    simp only
    rw [← add_mul, ← add_mul, E.total t ht a ⟨h.le, ha.le⟩, mul_inv_cancel₀ hp.ne']

/-- The equation for the shares of the people of age `x` at time `0`, between two times `t₁ ≤ t₂`. -/
theorem raw_along (hV : P.Valid) (E : P.IsSolutionAE S I R) {x t₁ t₂ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂)
    (hx : 0 ≤ x + t₁) (hx' : x + t₂ < P.ω) :
    IntervalIntegrable (fun τ => rhs P.ω (cut P P.γ) (cut P P.δ) (kernel P) (raw P S I R) τ (x + τ))
      volume t₁ t₂ ∧
    raw P S I R t₂ (x + t₂) = raw P S I R t₁ (x + t₁)
      + ∫ τ in t₁..t₂, rhs P.ω (cut P P.γ) (cut P P.δ) (kernel P) (raw P S I R) τ (x + τ) := by
  set F : ℝ → Shares := fun z =>
    rhs P.ω (cut P P.γ) (cut P P.δ) (kernel P) (raw P S I R) (-x + z) z with hF
  set a := x + t₁ with ha
  set b := x + t₂ with hb
  have hab : a ≤ b := by linarith
  have hc : 0 < -x + a := by linarith
  -- the derivatives
  have hp : MapsTo P.pop (Icc a b) (Ioi 0) := fun z hz => pop_pos hV (hz.2.trans_lt hx')
  have dinv := (pop_deriv' hV hx hab hx').comp hab isOpen_Ioi (F := fun x => x⁻¹)
    (F' := fun x => -(x ^ 2)⁻¹) (fun x hx => hasDerivAt_inv (ne_of_gt hx))
    ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (ne_of_gt hx)).neg hp
  have heq := (ae_restrict_iff' measurableSet_Ioo).1 (E.equations (-x))
  have hsub : ∀ {z}, z ∈ Ioo a b → z ∈ Ioo 0 P.ω := fun hz => ⟨hx.trans_lt hz.1, hz.2.trans hx'⟩
  have hac := E.absolutelyContinuous (-x) a b hx hab hx' hc
  have hr : ∀ z ∈ Ioo a b, _ := fun z hz => rhs_eq hV (u := raw P S I R) (t := -x + z) (I := I (-x + z))
    (fun σ hσ => ⟨by
      rw [raw_eq hV E (by linarith [hz.1]) ⟨hσ.1.le, hσ.2⟩]
      have := (pop_pos hV hσ.2).ne'
      simp only; field_simp, raw_mem hV E (by linarith [hz.1]) hσ.2⟩) (a := z) (hsub hz)
  have hz0 : ∀ z ∈ Icc a b, raw P S I R (-x + z) z = _ := fun z hz =>
    raw_eq hV E (by linarith [hz.1]) ⟨hx.trans hz.1, hz.2.trans_lt hx'⟩
  have d1 : AEDeriv (fun z => (raw P S I R (-x + z) z).1) (fun z => (F z).1) a b := by
    refine AEDeriv.congr' (((AEDeriv.mul ⟨hac.1, heq.mono fun t h1 ht =>
      (h1 (hsub ht) (by linarith [ht.1])).1⟩ dinv)).congr_fun hab fun z hz => by rw [hz0 z hz])
      (ae_of_all _ fun z hz => ?_)
    have h3 := (hp (Ioo_subset_Icc_self hz)).ne'
    simp only [hF]; rw [hr z hz, hz0 z (Ioo_subset_Icc_self hz)]
    simp only; field_simp; ring
  have d2 : AEDeriv (fun z => (raw P S I R (-x + z) z).2.1) (fun z => (F z).2.1) a b := by
    refine AEDeriv.congr' (((AEDeriv.mul ⟨hac.2.1, heq.mono fun t h1 ht =>
      (h1 (hsub ht) (by linarith [ht.1])).2.1⟩ dinv)).congr_fun hab fun z hz => by rw [hz0 z hz])
      (ae_of_all _ fun z hz => ?_)
    have h3 := (hp (Ioo_subset_Icc_self hz)).ne'
    simp only [hF]; rw [hr z hz, hz0 z (Ioo_subset_Icc_self hz)]
    simp only; field_simp; ring
  have d3 : AEDeriv (fun z => (raw P S I R (-x + z) z).2.2) (fun z => (F z).2.2) a b := by
    refine AEDeriv.congr' (((AEDeriv.mul ⟨hac.2.2, heq.mono fun t h1 ht =>
      (h1 (hsub ht) (by linarith [ht.1])).2.2⟩ dinv)).congr_fun hab fun z hz => by rw [hz0 z hz])
      (ae_of_all _ fun z hz => ?_)
    have h3 := (hp (Ioo_subset_Icc_self hz)).ne'
    simp only [hF]; rw [hr z hz, hz0 z (Ioo_subset_Icc_self hz)]
    simp only; field_simp; ring
  -- put the components together
  have i1 := d1.intervalIntegrable hab
  have i2 := d2.intervalIntegrable hab
  have i3 := d3.intervalIntegrable hab
  have hi : IntervalIntegrable F volume a b :=
    ⟨i1.1.prodMk (i2.1.prodMk i3.1), i1.2.prodMk (i2.2.prodMk i3.2)⟩
  have e0 : ∫ z in a..b, F z = raw P S I R t₂ b - raw P S I R t₁ a := by
    have e1 := (Mild.fstL.intervalIntegral_comp_comm hi).symm.trans (d1.integral_eq hab)
    have e2 := (Mild.sndL.intervalIntegral_comp_comm hi).symm.trans (d2.integral_eq hab)
    have e3 := (Mild.trdL.intervalIntegral_comp_comm hi).symm.trans (d3.integral_eq hab)
    rw [show -x + b = t₂ by rw [hb]; ring, show -x + a = t₁ by rw [ha]; ring] at e1 e2 e3
    exact Prod.ext e1 (Prod.ext e2 e3)
  constructor
  · have := hi.comp_add_left x
    simpa only [hF, neg_add_cancel_left, ha, hb, add_sub_cancel_left] using this
  · have := intervalIntegral.integral_comp_add_left (a := t₁) (b := t₂) F x
    rw [e0] at this
    simp only [hF, neg_add_cancel_left] at this
    rw [this, add_sub_cancel]

/-- **Every solution solves the integral equation**, after division by the population. -/
theorem exists_mild_of_solution (hV : P.Valid) (hS : Rates P.ω C (cut P P.γ) (cut P P.δ) (kernel P))
    (E : P.IsSolutionAE S I R) :
    ∃ q u, Mild P.ω (cut P P.γ) (cut P P.δ) (kernel P) q u ∧ (∀ x, IsShares (q x)) ∧
      (∀ x, x ∉ Ico 0 P.ω → q x = allSus) ∧
      ∀ t > 0, ∀ a ∈ Icc 0 P.ω, S t a = P.pop a * (u t a).1 ∧ I t a = P.pop a * (u t a).2.1 ∧
        R t a = P.pop a * (u t a).2.2 := by
  have hω := hV.ω_pos
  have hB := hS.bound_nonneg
  set W := raw P S I R with hW
  let h : ℝ → ℝ → Shares := fun x τ => rhs P.ω (cut P P.γ) (cut P P.δ) (kernel P) W τ (x + τ)
  have hbd : ∀ x τ, ‖h x τ‖ ≤ C * P.ω + C := fun x τ => hS.rhs_norm W τ _
  have hout : ∀ x τ, x + τ ∉ Ioo 0 P.ω → h x τ = 0 := fun x τ hx => hS.rhs_out W τ hx
  -- the right-hand side is integrable along each cohort
  have hint : ∀ x, ∀ t ≥ 0, IntervalIntegrable (h x) volume 0 t := by
    intro x t ht
    set m := max 0 (-x) with hm
    set M := P.ω - x with hM
    have hn : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : AECover (volume.restrict (Ioo m M)) atTop
        fun n : ℕ => Icc (m + 1 / ((n : ℝ) + 1)) (M - 1 / ((n : ℝ) + 1)) :=
      aecover_Ioo_of_Icc (by simpa using hn.const_add m) (by simpa using hn.const_sub M)
    have h2 : AEStronglyMeasurable (h x) (volume.restrict (Ioo m M)) := by
      refine h1.aestronglyMeasurable fun n => ?_
      have hn0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      refine AEStronglyMeasurable.mono_measure ?_ (Measure.restrict_mono_measure Measure.restrict_le_self _)
      rcases lt_or_ge (M - 1 / ((n : ℝ) + 1)) (m + 1 / ((n : ℝ) + 1)) with h3 | h3
      · rw [Icc_eq_empty (not_le.2 h3)]; simp
      · have h4 := (raw_along hV E (x := x) (by linarith [le_max_left 0 (-x)]) h3
          (by linarith [le_max_right 0 (-x)]) (by linarith)).1
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le h3] at h4
        exact h4.aestronglyMeasurable
    have h3 : AEStronglyMeasurable ((Ioo m M).indicator (h x)) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 h2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine Integrable.of_bound (C := C * P.ω + C) (h3.restrict.congr ?_) (ae_of_all _ (hbd x))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    by_cases h4 : τ ∈ Ioo m M
    · exact indicator_of_mem h4 _
    · rw [indicator_of_notMem h4, hout]
      exact fun h5 => h4 ⟨max_lt hτ.1 (by linarith [h5.1]), by linarith [h5.2]⟩
  -- the start
  let q : ℝ → Shares := fun x => if x ∈ Ico 0 P.ω then
    W ((P.ω - x) / 2) (x + (P.ω - x) / 2) - ∫ τ in 0..(P.ω - x) / 2, h x τ else allSus
  have hqout : ∀ x, x ∉ Ico 0 P.ω → q x = allSus := fun x hx => ite_eq_right hx
  have hsub : ∀ x, ∀ t₁ ≥ 0, ∀ t₂ ≥ t₁, IntervalIntegrable (h x) volume t₁ t₂ := fun x t₁ h1 t₂ h2 =>
    (hint x t₂ (h1.trans h2)).mono_set (by
      rw [uIcc_of_le h2, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc_left h1)
  have key : ∀ x, ∀ t > 0, x + t < P.ω → W t (x + t) = q x + ∫ τ in 0..t, h x τ := by
    intro x t ht hxt
    by_cases hx : x ∈ Ico 0 P.ω
    · have hT : 0 < (P.ω - x) / 2 := by linarith [hx.2]
      simp only [q, ite_eq_left hx]
      set T := (P.ω - x) / 2 with hTd
      rcases le_total t T with h1 | h1
      · have h2 := (raw_along hV E (x := x) ht h1 (by linarith [hx.1]) (by linarith)).2
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint x t ht.le) (hsub x t ht.le T h1), hW, h2]
        simp only [h, hW]; abel
      · have h2 := (raw_along hV E (x := x) hT h1 (by linarith [hx.1]) hxt).2
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint x T hT.le) (hsub x T hT.le t h1), hW, h2]
        simp only [h, hW]; abel
    · have hx0 : x < 0 := by
        by_contra h1
        exact hx ⟨not_lt.1 h1, by linarith⟩
      have hzero : ∀ s ≥ 0, s ≤ -x → ∫ τ in 0..s, h x τ = 0 := fun s h1 h2 => by
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun τ hτ => ?_, intervalIntegral.integral_zero]
        rw [uIcc_of_le h1] at hτ
        exact hout x τ fun h3 => by linarith [h3.1, hτ.2]
      rw [hqout x hx]
      rcases le_total (x + t) 0 with h1 | h1
      · rw [hzero t ht.le (by linarith), add_zero, hW, raw, ite_eq_left h1]
      · have h2 := (raw_along hV E (x := x) (t₁ := -x) (t₂ := t) (by linarith) (by linarith) (by linarith)
          hxt).2
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint x (-x) (by linarith))
          (hsub x (-x) (by linarith) t (by linarith)), hzero (-x) (by linarith) le_rfl, zero_add, hW, h2,
          add_neg_cancel, raw, ite_eq_left le_rfl]
  have hq : ∀ x, IsShares (q x) := by
    intro x
    by_cases hx : x ∈ Ico 0 P.ω
    · have hclosed : IsClosed {s : Shares | IsShares s} := by
        refine (isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const continuous_snd.fst).inter
            ((isClosed_le continuous_const continuous_snd.snd).inter
              (isClosed_eq (by fun_prop) continuous_const)))
      have h1 : Tendsto (fun t => W t (x + t)) (𝓝[>] 0) (𝓝 (q x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h2 : Tendsto (fun t : ℝ => (C * P.ω + C) * |t|) (𝓝[>] 0) (𝓝 0) := by
          have : Tendsto (fun t : ℝ => (C * P.ω + C) * |t|) (𝓝 0) (𝓝 ((C * P.ω + C) * |0|)) :=
            (by fun_prop : Continuous fun t : ℝ => (C * P.ω + C) * |t|).tendsto 0
          rw [abs_zero, mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hx.2))]
          with t h3 h4
        have h4 : t < P.ω - x := h4
        rw [key x t h3 (by linarith), add_sub_cancel_left]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := h x)
          (C := C * P.ω + C) fun τ _ => hbd x τ
        rwa [sub_zero] at this
      refine hclosed.mem_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hx.2))]
        with t h3 h4
      have h4 : t < P.ω - x := h4
      exact raw_mem hV E h3 (by linarith)
    · rw [hqout x hx]; exact allSus_isShares
  -- the solution, extended to all ages
  let u : ℝ → ℝ → Shares := fun t a => q (a - t) + ∫ τ in 0..t, h (a - t) τ
  have huW : ∀ t > 0, ∀ a < P.ω, u t a = W t a := fun t ht a ha => by
    have := key (a - t) t ht (by linarith)
    rw [sub_add_cancel] at this
    exact this.symm
  have hrhs : ∀ τ > 0, ∀ a, rhs P.ω (cut P P.γ) (cut P P.δ) (kernel P) u τ a
      = rhs P.ω (cut P P.γ) (cut P P.δ) (kernel P) W τ a := fun τ hτ a => by
    by_cases ha : a ∈ Ioo 0 P.ω
    · refine Rates.rhs_congr ?_ (huW τ hτ a ha.2)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ using huW τ hτ σ hσ.2
    · rw [hS.rhs_out u τ ha, hS.rhs_out W τ ha]
  refine ⟨q, u, ⟨fun t ht => ?_, fun x t ht => ?_, fun x t ht => ?_⟩, hq, hqout, fun t ht a ha => ?_⟩
  · have hpm : AEMeasurable (fun a => (P.pop a)⁻¹) (volume.restrict (Ioo 0 P.ω)) :=
      (((pop_continuousOn hV).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).inv
    obtain ⟨m1, m2, m3⟩ := E.measurable t ht
    refine ((m1.mul hpm).prodMk ((m2.mul hpm).prodMk (m3.mul hpm))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    rw [huW t ht a ha.2, hW, raw_eq hV E ht ⟨ha.1.le, ha.2⟩]; rfl
  · refine (hint x t ht).congr fun τ hτ => ?_
    rw [uIoc_of_le ht] at hτ
    exact (hrhs τ hτ.1 (x + τ)).symm
  · simp only [u, add_sub_cancel_right]
    congr 1
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ => (hrhs τ hτ.1 (x + τ)).symm
  · rcases ha.2.lt_or_eq with h1 | h1
    · have hp := (pop_pos hV h1).ne'
      rw [huW t ht a h1, hW, raw_eq hV E ht ⟨ha.1, h1⟩]
      refine ⟨?_, ?_, ?_⟩ <;> simp only <;> field_simp
    · obtain ⟨n1, n2, n3⟩ := E.nonneg t ht a ha
      have n4 := E.total t ht a ha
      rw [h1, pop_end] at n4 ⊢
      rw [h1] at n1 n2 n3
      refine ⟨?_, ?_, ?_⟩ <;> linarith

end backward

end SIRS.AgeStructure
