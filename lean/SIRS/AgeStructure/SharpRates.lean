module

public import SIRS.AgeStructure.SharpBalance
public import SIRS.AgeStructure.SharpCohort

@[expose] public section

/-!
# Rates for the pressure with three steps

`stepRates` are parameters with constant recovery `g` and constant loss of immunity `w`, the susceptibility
`steps a₁ a₂ L ε` of `SharpCohort`, and infectivity `q / B` from the age `T` on. Nobody dies before the age `T`,
and from then on the population decreases linearly to `0` at the age `ω`. `StepAges.valid`: they satisfy the
assumptions of the paper. `StepAges.mix`: they form a `Mix`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- The infectivity. -/
noncomputable def oldInfect (T B q σ : ℝ) : ℝ := if T ≤ σ then q / B else 0

/-- The parameters. -/
noncomputable def stepRates (a₁ a₂ T ω L ε g w B q : ℝ) : Params where
  ω := ω
  B := B
  m _ := 2 / (T + ω)
  μ a := if a < T then 0 else 1 / (ω - a)
  γ _ := g
  δ _ := w
  β a σ := steps a₁ a₂ L ε a * oldInfect T B q σ

/-- The share of people who reach age `a`. -/
noncomputable def reach (T ω a : ℝ) : ℝ := min 1 ((ω - a) / (ω - T))

/-- The order of the ages, and the signs of the rates. -/
structure StepAges (a₁ a₂ T ω L ε g w B q : ℝ) : Prop where
  h1 : 0 < a₁
  h2 : a₁ < a₂
  h3 : a₂ < T
  h4 : T < ω
  hL : 1 ≤ L
  hε : 0 < ε
  hε1 : ε ≤ 1
  hg : 0 < g
  hw : 0 < w
  hB : 0 < B
  hq : 0 < q

namespace StepAges

variable {a₁ a₂ T ω L ε g w B q : ℝ}

section
variable (h : StepAges a₁ a₂ T ω L ε g w B q)
include h

theorem T_pos : 0 < T := (h.h1.trans h.h2).trans h.h3

theorem ω_pos : 0 < ω := h.T_pos.trans h.h4

theorem sub_pos' : 0 < ω - T := sub_pos.2 h.h4

/-! ### The population -/

omit h in
theorem reach_continuous : Continuous (reach T ω) := by unfold reach; fun_prop

theorem reach_young {a : ℝ} (ha : a ≤ T) : reach T ω a = 1 :=
  min_eq_left ((one_le_div h.sub_pos').2 (by linarith))

theorem reach_old {a : ℝ} (ha : T ≤ a) : reach T ω a = (ω - a) / (ω - T) :=
  min_eq_right ((div_le_one h.sub_pos').2 (by linarith))

theorem reach_pos {a : ℝ} (ha : a < ω) : 0 < reach T ω a :=
  lt_min one_pos (div_pos (by linarith) h.sub_pos')

omit h in
theorem μ_integrable {a : ℝ} (h0 : 0 ≤ a) (ha : a < ω) :
    IntervalIntegrable (stepRates a₁ a₂ T ω L ε g w B q).μ volume 0 a := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le h0]
  intro x hx y hy hxy
  have hy' : y < ω := lt_of_le_of_lt hy.2 ha
  simp only [stepRates]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact one_div_nonneg.2 (by linarith)
  · linarith
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem reach_deriv {a : ℝ} (ha : a < ω) (hT : a ≠ T) :
    HasDerivAt (reach T ω) (-(stepRates a₁ a₂ T ω L ε g w B q).μ a * reach T ω a) a := by
  simp only [stepRates]
  rcases hT.lt_or_gt with h' | h'
  · refine ((hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq
      (mem_of_superset (Iio_mem_nhds h') fun x hx => h.reach_young (le_of_lt hx))).congr_deriv ?_
    simp [h']
  · have h1 : HasDerivAt (fun a : ℝ => (ω - a) / (ω - T)) (-1 / (ω - T)) a :=
      ((hasDerivAt_id a).const_sub ω).div_const (ω - T)
    refine (h1.congr_of_eventuallyEq
      (mem_of_superset (Ioi_mem_nhds h') fun x hx => h.reach_old (le_of_lt hx))).congr_deriv ?_
    have : ω - a ≠ 0 := by linarith
    have := h.sub_pos'.ne'
    rw [ite_eq_right h'.not_gt, h.reach_old h'.le]; field_simp

theorem integral_μ {a : ℝ} (h0 : 0 ≤ a) (ha : a < ω) :
    ∫ σ in 0..a, (stepRates a₁ a₂ T ω L ε g w B q).μ σ = -Real.log (reach T ω a) := by
  have h1 := integral_eq_of_hasDerivAt_off_countable_of_le (fun a => -Real.log (reach T ω a))
    (stepRates a₁ a₂ T ω L ε g w B q).μ h0 (countable_singleton T)
    (ContinuousOn.neg (reach_continuous.continuousOn.log fun x hx =>
      (h.reach_pos (lt_of_le_of_lt hx.2 ha)).ne'))
    (fun x hx => by
      have hx' : x < ω := hx.1.2.trans ha
      refine ((h.reach_deriv hx' hx.2).log (h.reach_pos hx').ne').neg.congr_deriv ?_
      have := (h.reach_pos hx').ne'
      field_simp)
    (μ_integrable h0 ha)
  rw [h1, h.reach_young (a := 0) h.T_pos.le]; simp

theorem reach_end : reach T ω ω = 0 := by rw [h.reach_old h.h4.le, sub_self, zero_div]

theorem survival {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ ω) :
    (stepRates a₁ a₂ T ω L ε g w B q).survival a = reach T ω a := by
  rw [Params.survival]
  rcases ha.lt_or_eq with h' | rfl
  · rw [ite_eq_left (show a < (stepRates a₁ a₂ T ω L ε g w B q).ω from h'), h.integral_μ h0 h', neg_neg,
      Real.exp_log (h.reach_pos h')]
  · rw [ite_eq_right (show ¬ a < (stepRates a₁ a₂ T a L ε g w B q).ω from lt_irrefl _), h.reach_end]

theorem pop {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ ω) :
    (stepRates a₁ a₂ T ω L ε g w B q).pop a = B * reach T ω a := by
  rw [Params.pop, h.survival h0 ha]; rfl

theorem integral_reach : ∫ a in (0 : ℝ)..ω, reach T ω a = (T + ω) / 2 := by
  have hne := h.sub_pos'.ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := T)
    (reach_continuous.intervalIntegrable _ _) (reach_continuous.intervalIntegrable _ _)]
  have h1 : ∫ a in (0 : ℝ)..T, reach T ω a = ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le h.T_pos.le] at hx; exact h.reach_young hx.2
  have h2 : ∫ a in T..ω, reach T ω a = ∫ a in T..ω, (ω - a) / (ω - T) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le h.h4.le] at hx; exact h.reach_old hx.1
  rw [h1, h2, intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  field_simp
  ring

/-! ### The assumptions of the paper -/

omit h in
theorem infect_measurable : Measurable (oldInfect T B q) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem infect_mem (σ : ℝ) : oldInfect T B q σ ∈ Icc 0 (q / B) := by
  have : 0 < q / B := div_pos h.hq h.hB
  unfold oldInfect; split_ifs <;> constructor <;> linarith

theorem steps_nonneg (a : ℝ) : steps a₁ a₂ L ε a ∈ Icc 0 L :=
  ⟨h.hε.le.trans (steps_mem h.hL h.hε1 a).1, (steps_mem h.hL h.hε1 a).2⟩

theorem separable : (stepRates a₁ a₂ T ω L ε g w B q).Separable :=
  ⟨steps a₁ a₂ L ε, oldInfect T B q, steps_measurable _ _ _ _, infect_measurable, ⟨max L (q / B), fun a _ =>
    ⟨⟨(h.steps_nonneg a).1, (h.steps_nonneg a).2.trans (le_max_left _ _)⟩,
      ⟨(h.infect_mem a).1, (h.infect_mem a).2.trans (le_max_right _ _)⟩⟩⟩, fun _ _ _ _ => rfl⟩

omit h in
theorem integral_near (c x : ℝ) (hω : 0 ≤ ω) :
    IntervalIntegrable (near c x) volume 0 ω ∧ ∫ a in (0 : ℝ)..ω, near c x a ≤ 2 * |x| := by
  constructor
  · rw [intervalIntegrable_iff, uIoc_of_le hω]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  · rw [intervalIntegral.integral_of_le hω]
    unfold near
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]
    calc (volume.restrict (Ioc (0 : ℝ) ω)).real (Icc (c - |x|) (c + |x|))
        ≤ volume.real (Icc (c - |x|) (c + |x|)) :=
          ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
      _ = 2 * |x| := by
          rw [Real.volume_real_Icc_of_le (by linarith [abs_nonneg x])]; ring

/-- The susceptibility, set to `0` outside the ages between `0` and `ω`, only changes near its jumps. -/
theorem steps_shift (a x : ℝ) :
    |(if a + x ∈ Ioo 0 ω then steps a₁ a₂ L ε (a + x) else 0) - (if a ∈ Ioo 0 ω then steps a₁ a₂ L ε a else 0)|
      ≤ L * (near 0 x a + near a₁ x a + near a₂ x a + near ω x a) := by
  have n0 := near_nonneg 0 x a
  have n1 := near_nonneg a₁ x a
  have n2 := near_nonneg a₂ x a
  have n3 := near_nonneg ω x a
  have hL0 : 0 < L := by linarith [h.hL]
  have hm : ∀ y, (if y ∈ Ioo 0 ω then steps a₁ a₂ L ε y else 0) ∈ Icc 0 L := fun y => by
    split_ifs
    · exact h.steps_nonneg y
    · exact ⟨le_rfl, hL0.le⟩
  have hle : |(if a + x ∈ Ioo 0 ω then steps a₁ a₂ L ε (a + x) else 0)
      - (if a ∈ Ioo 0 ω then steps a₁ a₂ L ε a else 0)| ≤ L := by
    rw [abs_le]; constructor <;> linarith [(hm (a + x)).1, (hm (a + x)).2, (hm a).1, (hm a).2]
  have one : ∀ c, a ∈ Icc (c - |x|) (c + |x|) → near c x a = 1 := fun c hc => by
    rw [near, indicator_of_mem hc]
  by_cases h0 : a ∈ Icc (0 - |x|) (0 + |x|)
  · nlinarith [one _ h0]
  by_cases h1 : a ∈ Icc (a₁ - |x|) (a₁ + |x|)
  · nlinarith [one _ h1]
  by_cases h2 : a ∈ Icc (a₂ - |x|) (a₂ + |x|)
  · nlinarith [one _ h2]
  by_cases h3 : a ∈ Icc (ω - |x|) (ω + |x|)
  · nlinarith [one _ h3]
  have same : ∀ c, a ∉ Icc (c - |x|) (c + |x|) → (a + x < c ∧ a < c) ∨ (c < a + x ∧ c < a) := by
    intro c hc
    have h1 := neg_abs_le x
    have h2 := le_abs_self x
    rcases lt_or_ge a (c - |x|) with h3 | h3
    · exact Or.inl ⟨by linarith, by linarith [abs_nonneg x]⟩
    · have h4 : c + |x| < a := not_le.1 fun h5 => hc ⟨h3, h5⟩
      exact Or.inr ⟨by linarith, by linarith [abs_nonneg x]⟩
  have lt : ∀ c, a ∉ Icc (c - |x|) (c + |x|) → (a + x < c ↔ a < c) := fun c hc => by
    rcases same c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1 h2
    · exact iff_of_false h1.not_gt h2.not_gt
  have gt : (0 < a + x ↔ 0 < a) := by
    rcases same 0 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_false h1.not_gt h2.not_gt
    · exact iff_of_true h1 h2
  simp only [steps, mem_Ioo, gt, lt _ h1, lt _ h2, lt _ h3, sub_self, abs_zero]
  positivity

theorem continuous_in_mean : ∀ η > 0, ∃ h₀ > 0, ∀ x, |x| < h₀ → ∀ σ,
    ∫ a in 0..(stepRates a₁ a₂ T ω L ε g w B q).ω, |(stepRates a₁ a₂ T ω L ε g w B q).βext (a + x) σ
      - (stepRates a₁ a₂ T ω L ε g w B q).βext a σ| ≤ η := by
  intro η hη
  have hW : 0 < q / B := div_pos h.hq h.hB
  have hL0 : 0 < L := by linarith [h.hL]
  have hω := h.ω_pos.le
  set W := q / B
  refine ⟨η / (W * L * 8), by positivity, fun x hx σ => ?_⟩
  set v := if σ ∈ Ioo 0 ω then oldInfect T B q σ else 0 with hv
  have hv0 : 0 ≤ v ∧ v ≤ W := by
    rw [hv]; split_ifs
    · exact h.infect_mem σ
    · exact ⟨le_rfl, hW.le⟩
  have e : ∀ a, (stepRates a₁ a₂ T ω L ε g w B q).βext a σ
      = (if a ∈ Ioo 0 ω then steps a₁ a₂ L ε a else 0) * v := fun a => by
    have hβ : (stepRates a₁ a₂ T ω L ε g w B q).β a σ = steps a₁ a₂ L ε a * oldInfect T B q σ := rfl
    have hω : (stepRates a₁ a₂ T ω L ε g w B q).ω = ω := rfl
    rw [Params.βext, hβ, hω, hv]
    by_cases h1 : a ∈ Ioo 0 ω <;> by_cases h2 : σ ∈ Ioo 0 ω <;> simp [h1, h2]
  have hint : ∀ c, IntervalIntegrable (near c x) volume 0 ω := fun c => (integral_near c x hω).1
  have hb : ‖∫ a in (0 : ℝ)..ω, |(stepRates a₁ a₂ T ω L ε g w B q).βext (a + x) σ
      - (stepRates a₁ a₂ T ω L ε g w B q).βext a σ|‖
      ≤ ∫ a in (0 : ℝ)..ω, W * L * (near 0 x a + near a₁ x a + near a₂ x a + near ω x a) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hω (ae_of_all _ fun a _ => ?_)
      ((((hint 0).add (hint a₁)).add (hint a₂)).add (hint ω) |>.const_mul _)
    rw [e, e, ← sub_mul, Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hv0.1, mul_comm, mul_assoc]
    exact mul_le_mul hv0.2 (h.steps_shift a x) (abs_nonneg _) hW.le
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hint 0).add (hint a₁)).add (hint a₂)) (hint ω),
    intervalIntegral.integral_add ((hint 0).add (hint a₁)) (hint a₂),
    intervalIntegral.integral_add (hint 0) (hint a₁)] at hb
  have h5 : |x| * (W * L * 8) < η := (lt_div_iff₀ (by positivity)).1 hx
  have h6 := fun c => (integral_near (ω := ω) c x hω).2
  calc _ ≤ _ := (le_abs_self _).trans hb
    _ ≤ W * L * (8 * |x|) := mul_le_mul_of_nonneg_left
        (by linarith [h6 0, h6 a₁, h6 a₂, h6 ω]) (by positivity)
    _ ≤ η := by linarith

theorem valid : (stepRates a₁ a₂ T ω L ε g w B q).Valid where
  ω_pos := h.ω_pos
  B_pos := h.hB
  m_measurable := measurable_const
  μ_measurable := Measurable.ite measurableSet_Iio measurable_const
    (measurable_const.div (measurable_const.sub measurable_id))
  γ_measurable := measurable_const
  δ_measurable := measurable_const
  β_measurable := ((steps_measurable _ _ _ _).comp measurable_fst).mul (infect_measurable.comp measurable_snd)
  bounded := by
    have hW : 0 < q / B := div_pos h.hq h.hB
    have hL0 : 0 < L := by linarith [h.hL]
    have hm : 0 < 2 / (T + ω) := div_pos two_pos (add_pos h.T_pos h.ω_pos)
    have hg := h.hg
    have hw := h.hw
    have hLW : 0 < L * (q / B) := mul_pos hL0 hW
    refine ⟨2 / (T + ω) + g + w + L * (q / B), fun a _ =>
      ⟨⟨hm.le, ?_⟩, ⟨hg.le, ?_⟩, ⟨hw.le, ?_⟩, fun σ _ =>
        ⟨mul_nonneg (h.steps_nonneg a).1 (h.infect_mem σ).1, ?_⟩⟩⟩
    · simp only [stepRates]; linarith
    · simp only [stepRates]; linarith
    · simp only [stepRates]; linarith
    · have := mul_le_mul (h.steps_nonneg a).2 (h.infect_mem σ).2 (h.infect_mem σ).1 hL0.le
      simp only [stepRates]; linarith
  μ_nonneg := fun a ha => by
    have : a < ω := ha.2
    simp only [stepRates]; split_ifs
    · exact le_rfl
    · exact one_div_nonneg.2 (by linarith)
  μ_integrable := fun a ha => μ_integrable ha.1.le ha.2
  μ_infinite := by
    have h1 : Tendsto (reach T ω) (𝓝[<] ω) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (reach_continuous (T := T) (ω := ω)).tendsto ω |>.mono_left (nhdsWithin_le_nhds (s := Iio ω))
        rwa [h.reach_end] at this
      · filter_upwards [self_mem_nhdsWithin] with a ha using h.reach_pos ha
    have h2 : Tendsto (fun a => -Real.log (reach T ω a)) (𝓝[<] ω) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    refine Tendsto.congr' ?_ h2
    filter_upwards [Ioo_mem_nhdsLT h.ω_pos] with a ha
    exact (h.integral_μ ha.1.le ha.2).symm
  net_reproduction := by
    have e : ∫ a in (0 : ℝ)..ω, (stepRates a₁ a₂ T ω L ε g w B q).m a
        * (stepRates a₁ a₂ T ω L ε g w B q).survival a = ∫ a in (0 : ℝ)..ω, 2 / (T + ω) * reach T ω a :=
      intervalIntegral.integral_congr fun a ha => by
        rw [uIcc_of_le h.ω_pos.le] at ha
        simp only [h.survival ha.1 ha.2]; rfl
    refine e.trans ?_
    have := (add_pos h.T_pos h.ω_pos).ne'
    rw [intervalIntegral.integral_const_mul, h.integral_reach]; field_simp
  oldest_infect := by
    refine ⟨ω - T, ⟨h.sub_pos', by have := h.T_pos; simp only [stepRates]; linarith⟩, ε * (q / B),
      mul_pos h.hε (div_pos h.hq h.hB), fun a _ σ hσ => ?_⟩
    have h1 : T ≤ σ := by have := hσ.1; simp only [stepRates] at this; linarith
    have h2 : oldInfect T B q σ = q / B := ite_eq_left h1
    change _ ≤ steps a₁ a₂ L ε a * oldInfect T B q σ
    rw [h2]
    exact mul_le_mul_of_nonneg_right (steps_mem h.hL h.hε1 a).1 (div_pos h.hq h.hB).le
  continuous_in_mean := h.continuous_in_mean

/-! ### The setting -/

theorem mix : Mix (stepRates a₁ a₂ T ω L ε g w B q) (g + w + 2 * L + q / B) ε (steps a₁ a₂ L ε)
    (oldInfect T B q) := by
  have hV := h.valid
  have hW : 0 < q / B := div_pos h.hq h.hB
  have hL := h.hL
  have hg := h.hg
  have hw := h.hw
  have rh : Rate (g + w + 2 * L + q / B) (oldInfect T B q) :=
    ⟨infect_measurable, fun t => (h.infect_mem t).1, fun t => by linarith [(h.infect_mem t).2]⟩
  refine ⟨hV, fun _ _ _ _ => rfl, rh, ?_⟩
  exact
    { T_pos := hV.ω_pos
      ℓ_pos := h.hε
      hg := cut_rate measurable_const (by linarith) fun _ _ => ⟨hg.le, by simp only [stepRates]; linarith⟩
      hw := cut_rate measurable_const (by linarith) fun _ _ => ⟨hw.le, by simp only [stepRates]; linarith⟩
      hb := ⟨steps_measurable _ _ _ _, fun t => (h.steps_nonneg t).1,
        fun t => by linarith [(h.steps_nonneg t).2]⟩
      low := fun t _ => (steps_mem h.hL h.hε1 t).1
      H_int := (rh.intervalIntegrable 0 _).mul_continuousOn
        (by rw [uIcc_of_le hV.ω_pos.le]; exact pop_continuousOn hV)
      H_nonneg := fun t _ => mul_nonneg (rh.nonneg t) (pop_nonneg hV t)
      H_pos := ⟨T, ⟨h.T_pos.le, h.h4⟩, fun σ hσ => by
        refine mul_pos ?_ (pop_pos hV hσ.2)
        rw [oldInfect, ite_eq_left hσ.1.le]
        exact hW⟩ }

/-- Only the ages from `T` on count. -/
theorem integral_weight {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 ω)) :
    ∫ σ in 0..ω, oldInfect T B q σ * (stepRates a₁ a₂ T ω L ε g w B q).pop σ * f σ
      = q * ∫ σ in T..ω, reach T ω σ * f σ := by
  have hi : IntervalIntegrable (fun σ => oldInfect T B q σ * (stepRates a₁ a₂ T ω L ε g w B q).pop σ * f σ)
      volume 0 ω := h.mix.setting.int_mul hf
  have s1 : uIcc 0 T ⊆ uIcc 0 ω := by
    rw [uIcc_of_le h.T_pos.le, uIcc_of_le h.ω_pos.le]; exact Icc_subset_Icc_right h.h4.le
  have s2 : uIcc T ω ⊆ uIcc 0 ω := by
    rw [uIcc_of_le h.h4.le, uIcc_of_le h.ω_pos.le]; exact Icc_subset_Icc_left h.T_pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set s1) (hi.mono_set s2)]
  have e1 : ∫ σ in 0..T, oldInfect T B q σ * (stepRates a₁ a₂ T ω L ε g w B q).pop σ * f σ = 0 := by
    rw [intervalIntegral.integral_of_le h.T_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun σ hσ => ?_
    rw [oldInfect, ite_eq_right hσ.2.not_ge]; ring
  rw [e1, zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le h.h4.le] at hσ
  have := h.hB.ne'
  simp only [oldInfect, ite_eq_left hσ.1, h.pop (h.T_pos.le.trans hσ.1) hσ.2]
  field_simp

omit h in
/-- The force of infection. -/
theorem force (I : ℝ → ℝ) (a : ℝ) : (stepRates a₁ a₂ T ω L ε g w B q).force I a
    = (∫ σ in 0..ω, oldInfect T B q σ * I σ) * steps a₁ a₂ L ε a := by
  simp only [Params.force, stepRates, mul_assoc, intervalIntegral.integral_const_mul]
  ring

omit h in
/-- The equations hold at every age at which no rate jumps. -/
theorem pointwise {S I R : ℝ → ℝ} (E : (stepRates a₁ a₂ T ω L ε g w B q).IsEndemicAE S I R) :
    (stepRates a₁ a₂ T ω L ε g w B q).IsEndemic S I R := by
  refine E.pointwise (F := {a₁, a₂, T}) (by simp) fun a ha haF => ?_
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at haF
  obtain ⟨n1, n2, n3⟩ := haF
  have ha' : a < ω := ha.2
  refine ⟨?_, continuousAt_const, continuousAt_const, ?_⟩
  · rcases Ne.lt_or_gt n3 with h' | h'
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds h'] with x hx
      simp only [stepRates, ite_eq_left (show x < T from hx)]
    · have : ContinuousAt (fun x => 1 / (ω - x)) a :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 ha'.ne')
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds h'] with x hx
      simp only [stepRates, ite_eq_right (show ¬ x < T from not_lt.2 (le_of_lt hx))]
  · have hs : ContinuousAt (steps a₁ a₂ L ε) a := by
      rcases Ne.lt_or_gt n1 with h' | h'
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds h'] with x hx
        rw [steps, ite_eq_left (show x < a₁ from hx)]
      rcases Ne.lt_or_gt n2 with h'' | h''
      · refine (continuousAt_const (y := L)).congr ?_
        filter_upwards [Ioo_mem_nhds h' h''] with x hx
        rw [steps, ite_eq_right hx.1.le.not_gt, ite_eq_left hx.2]
      · refine (continuousAt_const (y := ε)).congr ?_
        filter_upwards [Ioi_mem_nhds h', Ioi_mem_nhds h''] with x hx hx'
        rw [steps, ite_eq_right (not_lt.2 (le_of_lt hx)), ite_eq_right (not_lt.2 (le_of_lt hx'))]
    have e : (stepRates a₁ a₂ T ω L ε g w B q).force I
        = fun a => (∫ σ in 0..ω, oldInfect T B q σ * I σ) * steps a₁ a₂ L ε a := funext (force I)
    rw [e]
    exact continuousAt_const.mul hs

end

end StepAges

end SIRS.AgeStructure
