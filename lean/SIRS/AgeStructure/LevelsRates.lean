module

public import SIRS.AgeStructure.LevelsCohort
public import SIRS.AgeStructure.Assumptions
public import SIRS.AgeStructure.Equilibrium

@[expose] public section

/-!
# The rates `levelRates`

They satisfy the assumptions of the paper (`levels_valid`, `levels_separable`), form a `Mix` (`levels_mix`),
and `R0` is between 14.5 and 14.6 (`levels_R0`). `weight_bounds` turns bounds for the infected in the two
stages in which people infect others into bounds for the level.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-! ### The population -/

/-- The share of people who reach age `a`. -/
noncomputable def alive (a : ℝ) : ℝ := min 1 ((70 - a) / 26)

theorem alive_continuous : Continuous alive := by unfold alive; fun_prop

theorem alive_young {a : ℝ} (h : a ≤ 44) : alive a = 1 := min_eq_left (by linarith)

theorem alive_old {a : ℝ} (h : 44 ≤ a) : alive a = (70 - a) / 26 := min_eq_right (by linarith)

theorem alive_pos {a : ℝ} (h : a < 70) : 0 < alive a := lt_min one_pos (by linarith)

theorem levels_μ_integrable (B : ℝ) {a : ℝ} (h0 : 0 ≤ a) (ha : a < 70) :
    IntervalIntegrable (levelRates B).μ volume 0 a := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le h0]
  intro x hx y hy hxy
  have hy' : y < 70 := lt_of_le_of_lt hy.2 ha
  simp only [levelRates]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact one_div_nonneg.2 (by linarith)
  · linarith
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem alive_deriv (B : ℝ) {a : ℝ} (ha : a < 70) (h44 : a ≠ 44) :
    HasDerivAt alive (-(levelRates B).μ a * alive a) a := by
  simp only [levelRates]
  rcases h44.lt_or_gt with h | h
  · refine ((hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq
      (mem_of_superset (Iio_mem_nhds h) fun x hx => alive_young (le_of_lt hx))).congr_deriv ?_
    simp [h]
  · have h1 : HasDerivAt (fun a : ℝ => (70 - a) / 26) (-1 / 26) a :=
      ((hasDerivAt_id a).const_sub 70).div_const 26
    refine (h1.congr_of_eventuallyEq
      (mem_of_superset (Ioi_mem_nhds h) fun x hx => alive_old (le_of_lt hx))).congr_deriv ?_
    have : 70 - a ≠ 0 := by linarith
    rw [ite_eq_right h.not_gt, alive_old h.le]; field_simp

theorem levels_integral_μ (B : ℝ) {a : ℝ} (h0 : 0 ≤ a) (ha : a < 70) :
    ∫ σ in 0..a, (levelRates B).μ σ = -Real.log (alive a) := by
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (fun a => -Real.log (alive a)) (levelRates B).μ h0
    (countable_singleton (44 : ℝ))
    (ContinuousOn.neg (alive_continuous.continuousOn.log fun x hx =>
      (alive_pos (lt_of_le_of_lt hx.2 ha)).ne'))
    (fun x hx => by
      have hx27 : x < 70 := hx.1.2.trans ha
      refine ((alive_deriv B hx27 hx.2).log (alive_pos hx27).ne').neg.congr_deriv ?_
      have := (alive_pos hx27).ne'
      field_simp)
    (levels_μ_integrable B h0 ha)
  rw [h, alive_young (a := 0) (by norm_num)]; simp

theorem levels_survival (B : ℝ) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 70) :
    (levelRates B).survival a = alive a := by
  rw [Params.survival]
  rcases ha.lt_or_eq with h | rfl
  · rw [ite_eq_left (show a < (levelRates B).ω from h), levels_integral_μ B h0 h, neg_neg,
      Real.exp_log (alive_pos h)]
  · rw [ite_eq_right (show ¬ (70 : ℝ) < (levelRates B).ω from lt_irrefl _), alive_old (by norm_num)]
    norm_num

theorem levels_pop (B : ℝ) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 70) : (levelRates B).pop a = B * alive a := by
  rw [Params.pop, levels_survival B h0 ha]; rfl

theorem integral_old : ∫ a in (44 : ℝ)..70, (70 - a) / 26 = 13 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp) (by simp)]
  norm_num

theorem integral_alive : ∫ a in (0 : ℝ)..70, alive a = 57 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 44)
    (alive_continuous.intervalIntegrable _ _) (alive_continuous.intervalIntegrable _ _)]
  have h1 : ∫ a in (0 : ℝ)..44, alive a = ∫ _ in (0 : ℝ)..44, (1 : ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; exact alive_young hx.2
  have h2 : ∫ a in (44 : ℝ)..70, alive a = ∫ a in (44 : ℝ)..70, (70 - a) / 26 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; exact alive_old hx.1
  rw [h1, h2, integral_old]
  norm_num

/-! ### The assumptions of the paper -/

variable {B : ℝ}

theorem levelSuscept_measurable : Measurable levelSuscept := by
  unfold levelSuscept
  refine Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))))

theorem levelInfect_measurable (B : ℝ) : Measurable (levelInfect B) :=
  Measurable.ite measurableSet_Ico measurable_const (Measurable.ite measurableSet_Ici measurable_const
    measurable_const)

theorem levelInfect_mem (hB : 0 < B) (σ : ℝ) : levelInfect B σ ∈ Icc 0 (1 / B) := by
  have h0 : 0 < 1 / B := by positivity
  have h1 : 1 / (40 * B) = 1 / 40 * (1 / B) := by field_simp
  have h2 : 4 / (13 * B) = 4 / 13 * (1 / B) := by field_simp
  unfold levelInfect
  rw [h1, h2]
  split_ifs <;> constructor <;> linarith

theorem levels_separable (hB : 0 < B) : (levelRates B).Separable :=
  ⟨levelSuscept, levelInfect B, levelSuscept_measurable, levelInfect_measurable B, ⟨400 + 1 / B, fun a _ => by
    have h0 : 0 < 1 / B := by positivity
    have h1 := levelSuscept_mem a
    have h2 := levelInfect_mem hB a
    exact ⟨⟨by linarith [h1.1, (by norm_num : (0 : ℝ) < 1 / 10 ^ 8)], by linarith [h1.2]⟩,
      ⟨h2.1, by linarith [h2.2]⟩⟩⟩, fun _ _ _ _ => rfl⟩

/-- The ages at which the susceptibility jumps, and the ends. -/
def jumps : Finset ℤ := {0, 20, 21, 22, 24, 44, 70}

/-- The susceptibility, set to `0` outside the ages between `0` and `70`. -/
noncomputable def levelSusceptExt (a : ℝ) : ℝ := if a ∈ Ioo (0 : ℝ) 70 then levelSuscept a else 0

theorem levelSusceptExt_shift (a h : ℝ) :
    |levelSusceptExt (a + h) - levelSusceptExt a| ≤ 400 * ∑ c ∈ jumps, near c h a := by
  have hn : ∀ c ∈ jumps, 0 ≤ near (c : ℝ) h a := fun c _ => near_nonneg c h a
  by_cases hc : ∃ c ∈ jumps, a ∈ Icc ((c : ℝ) - |h|) (c + |h|)
  · obtain ⟨c, hc, hac⟩ := hc
    have h1 : near (c : ℝ) h a = 1 := by rw [near, indicator_of_mem hac]
    have h2 := Finset.single_le_sum hn hc
    have hm : ∀ x, levelSusceptExt x ∈ Icc (0 : ℝ) 400 := fun x => by
      unfold levelSusceptExt; split_ifs
      · have := levelSuscept_mem x
        exact ⟨by linarith [this.1, (by norm_num : (0 : ℝ) < 1 / 10 ^ 8)], this.2⟩
      · constructor <;> norm_num
    have h3 : |levelSusceptExt (a + h) - levelSusceptExt a| ≤ 400 := by
      rw [abs_le]; constructor <;> linarith [(hm (a + h)).1, (hm (a + h)).2, (hm a).1, (hm a).2]
    rw [h1] at h2; linarith
  · push Not at hc
    have same : ∀ c ∈ jumps, (a + h < (c : ℝ) ∧ a < c) ∨ ((c : ℝ) < a + h ∧ (c : ℝ) < a) := by
      intro c hcj
      have hc := hc c hcj
      have h1 := neg_abs_le h
      have h2 := le_abs_self h
      rcases lt_or_ge a (c - |h|) with h3 | h3
      · exact Or.inl ⟨by linarith, by linarith [abs_nonneg h]⟩
      · have h4 : c + |h| < a := not_le.1 fun h5 => hc ⟨h3, h5⟩
        exact Or.inr ⟨by linarith, by linarith [abs_nonneg h]⟩
    have lt : ∀ c ∈ jumps, (a + h < (c : ℝ) ↔ a < c) := fun c hc => by
      rcases same c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_true h1 h2
      · exact iff_of_false h1.not_gt h2.not_gt
    have gt : (0 < a + h ↔ 0 < a) := by
      have := same 0 (by decide)
      push_cast at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_false h1.not_gt h2.not_gt
      · exact iff_of_true h1 h2
    have l1 := lt 20 (by decide)
    have l2 := lt 21 (by decide)
    have l3 := lt 22 (by decide)
    have l4 := lt 24 (by decide)
    have l5 := lt 44 (by decide)
    have l6 := lt 70 (by decide)
    push_cast at l1 l2 l3 l4 l5 l6
    have e : levelSusceptExt (a + h) = levelSusceptExt a := by
      simp only [levelSusceptExt, levelSuscept, mem_Ioo, gt, l1, l2, l3, l4, l5, l6]
    rw [e, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg hn)

theorem integral_near_seventy (c h : ℝ) :
    IntervalIntegrable (near c h) volume 0 70 ∧ ∫ a in (0 : ℝ)..70, near c h a ≤ 2 * |h| := by
  constructor
  · rw [intervalIntegrable_iff, uIoc_of_le (by norm_num)]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  · rw [intervalIntegral.integral_of_le (by norm_num)]
    unfold near
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]
    calc (volume.restrict (Ioc (0 : ℝ) 70)).real (Icc (c - |h|) (c + |h|))
        ≤ volume.real (Icc (c - |h|) (c + |h|)) :=
          ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
      _ = 2 * |h| := by
          rw [Real.volume_real_Icc_of_le (by linarith [abs_nonneg h])]; ring

theorem levels_continuous_in_mean (hB : 0 < B) : ∀ ε > 0, ∃ h₀ > 0, ∀ h, |h| < h₀ → ∀ σ,
    ∫ a in 0..(levelRates B).ω, |(levelRates B).βext (a + h) σ - (levelRates B).βext a σ| ≤ ε := by
  intro ε hε
  have hW : 0 < 1 / B := by positivity
  set W := 1 / B
  refine ⟨ε / (W * 5600), by positivity, fun h hh σ => ?_⟩
  set v := if σ ∈ Ioo (0 : ℝ) 70 then levelInfect B σ else 0 with hv
  have hv0 : 0 ≤ v ∧ v ≤ W := by
    rw [hv]; split_ifs
    · exact levelInfect_mem hB σ
    · exact ⟨le_rfl, hW.le⟩
  have e : ∀ a, (levelRates B).βext a σ = levelSusceptExt a * v := fun a => by
    have hω : (levelRates B).ω = 70 := rfl
    have hβ : (levelRates B).β a σ = levelSuscept a * levelInfect B σ := rfl
    rw [Params.βext, levelSusceptExt, hβ, hω, hv]
    by_cases h1 : a ∈ Ioo (0 : ℝ) 70 <;> by_cases h2 : σ ∈ Ioo (0 : ℝ) 70 <;> simp [h1, h2]
  have hnear : IntervalIntegrable (fun a => ∑ c ∈ jumps, near (c : ℝ) h a) volume 0 70 := by
    have := IntervalIntegrable.sum jumps (f := fun c : ℤ => near (c : ℝ) h)
      fun c _ => (integral_near_seventy c h).1
    exact this.congr fun a _ => Finset.sum_apply _ _ _
  have hb : ‖∫ a in (0 : ℝ)..70, |(levelRates B).βext (a + h) σ - (levelRates B).βext a σ|‖
      ≤ ∫ a in (0 : ℝ)..70, W * 400 * ∑ c ∈ jumps, near c h a := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun a _ => ?_)
      (hnear.const_mul _)
    rw [e, e, ← sub_mul, Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hv0.1, mul_comm, mul_assoc]
    exact mul_le_mul hv0.2 (levelSusceptExt_shift a h) (abs_nonneg _) hW.le
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun (c : ℤ) a => near (c : ℝ) h a)
      fun c _ => (integral_near_seventy c h).1] at hb
  have h1 : ∑ c ∈ jumps, ∫ a in (0 : ℝ)..70, near c h a ≤ 7 * (2 * |h|) := by
    have := Finset.sum_le_card_nsmul jumps (fun c : ℤ => ∫ a in (0 : ℝ)..70, near c h a) (2 * |h|)
      fun c _ => (integral_near_seventy c h).2
    simpa [jumps] using this
  have h5 : |h| * (W * 5600) < ε := (lt_div_iff₀ (by positivity)).1 hh
  calc _ ≤ _ := (le_abs_self _).trans hb
    _ ≤ W * 400 * (7 * (2 * |h|)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ε := by linarith

theorem levels_valid (hB : 0 < B) : (levelRates B).Valid where
  ω_pos := by simp only [levelRates]; norm_num
  B_pos := hB
  m_measurable := measurable_const
  μ_measurable := Measurable.ite measurableSet_Iio measurable_const
    (measurable_const.div (measurable_const.sub measurable_id))
  γ_measurable := Measurable.ite (measurableSet_Ico.union measurableSet_Ico) measurable_const
    measurable_const
  δ_measurable := Measurable.ite measurableSet_Ico measurable_const measurable_const
  β_measurable := (levelSuscept_measurable.comp measurable_fst).mul
    ((levelInfect_measurable B).comp measurable_snd)
  bounded := by
    have hW : 0 < 1 / B := by positivity
    refine ⟨8 + 400 * (1 / B), fun a _ => ⟨?_, ?_, ?_, fun σ _ => ?_⟩⟩
    · simp only [levelRates]; constructor <;> [norm_num; linarith]
    · simp only [levelRates]; split_ifs <;> constructor <;> linarith
    · simp only [levelRates]; split_ifs <;> constructor <;> linarith
    · have h1 := levelSuscept_mem a
      have h2 := levelInfect_mem hB σ
      have h3 : 0 ≤ levelSuscept a := (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8).trans h1.1
      refine ⟨mul_nonneg h3 h2.1, ?_⟩
      have := mul_le_mul h1.2 h2.2 h2.1 (by norm_num)
      simp only [levelRates]; linarith
  μ_nonneg := fun a ha => by
    have : a < 70 := ha.2
    simp only [levelRates]; split_ifs
    · exact le_rfl
    · exact one_div_nonneg.2 (by linarith)
  μ_integrable := fun a ha => levels_μ_integrable B ha.1.le ha.2
  μ_infinite := by
    have h70 : alive 70 = 0 := by rw [alive_old (by norm_num)]; norm_num
    have h1 : Tendsto alive (𝓝[<] 70) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (alive_continuous.tendsto 70).mono_left (nhdsWithin_le_nhds (s := Iio 70))
        rwa [h70] at this
      · filter_upwards [self_mem_nhdsWithin] with a ha using alive_pos ha
    have h2 : Tendsto (fun a => -Real.log (alive a)) (𝓝[<] 70) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    refine Tendsto.congr' ?_ h2
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 70 by norm_num)] with a ha
    exact (levels_integral_μ B ha.1.le ha.2).symm
  net_reproduction := by
    have e : ∫ a in (0 : ℝ)..70, (levelRates B).m a * (levelRates B).survival a
        = ∫ a in (0 : ℝ)..70, 1 / 57 * alive a :=
      intervalIntegral.integral_congr fun a ha => by
        rw [uIcc_of_le (by norm_num)] at ha
        rw [levels_survival B ha.1 ha.2]; rfl
    refine e.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_alive]; norm_num
  oldest_infect := by
    refine ⟨26, ⟨by norm_num, by simp only [levelRates]; norm_num⟩, 1 / 10 ^ 8 * (4 / (13 * B)), by positivity,
      fun a _ σ hσ => ?_⟩
    have h1 : (44 : ℝ) ≤ σ := by have := hσ.1; simp only [levelRates] at this; linarith
    have h2 : levelInfect B σ = 4 / (13 * B) := by
      rw [levelInfect, ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left h1]
    change _ ≤ levelSuscept a * levelInfect B σ
    rw [h2]
    exact mul_le_mul_of_nonneg_right (levelSuscept_mem a).1 (by positivity)
  continuous_in_mean := levels_continuous_in_mean hB

/-! ### The setting -/

theorem levels_stages (B : ℝ) :
    Stages (cut (levelRates B) (levelRates B).γ) (cut (levelRates B) (levelRates B).δ) := by
  have hω : (levelRates B).ω = 70 := rfl
  have G : ∀ t ∈ Ioo (0 : ℝ) 70, cut (levelRates B) (levelRates B).γ t
      = if (20 ≤ t ∧ t < 21) ∨ (23 ≤ t ∧ t < 24) then 8 else 0 := fun t ht => cut_eq _ ht
  have W : ∀ t ∈ Ioo (0 : ℝ) 70, cut (levelRates B) (levelRates B).δ t
      = if 22 ≤ t ∧ t < 23 then 8 else 0 := fun t ht => cut_eq _ ht
  constructor
  · exact cut_rate (Measurable.ite (measurableSet_Ico.union measurableSet_Ico) measurable_const
      measurable_const) (by norm_num) fun a _ => by
        simp only [levelRates]; split_ifs <;> constructor <;> norm_num
  · exact cut_rate (Measurable.ite measurableSet_Ico measurable_const measurable_const) (by norm_num)
      fun a _ => by simp only [levelRates]; split_ifs <;> constructor <;> norm_num
  · intro t ht
    rw [G t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_right]
    rintro (h | h) <;> linarith [h.1, h.2, ht.1, ht.2]
  · intro t ht
    rw [G t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_left (Or.inl ⟨ht.1.le, ht.2⟩)]
  · intro t ht
    rw [G t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_right]
    rintro (h | h) <;> linarith [h.1, h.2, ht.1, ht.2]
  · intro t ht
    rw [G t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_left (Or.inr ⟨ht.1.le, ht.2⟩)]
  · intro t ht
    rw [G t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_right]
    rintro (h | h) <;> linarith [h.1, h.2, ht.1, ht.2]
  · intro t ht
    rw [W t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_right]
    rintro h; linarith [h.1, h.2, ht.1, ht.2]
  · intro t ht
    rw [W t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_left ⟨ht.1.le, ht.2⟩]
  · intro t ht
    rw [W t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ite_eq_right]
    rintro h; linarith [h.1, h.2, ht.1, ht.2]

/-- The rates form a `Mix`. -/
theorem levels_mix (hB : 0 < B) :
    Mix (levelRates B) (400 + 1 / B) (1 / 10 ^ 8) levelSuscept (levelInfect B) := by
  have hW : 0 < 1 / B := by positivity
  have hV := levels_valid hB
  have S := levels_stages B
  have rh : Rate (400 + 1 / B) (levelInfect B) := ⟨levelInfect_measurable B, fun t => (levelInfect_mem hB t).1,
    fun t => by linarith [(levelInfect_mem hB t).2]⟩
  refine ⟨hV, fun _ _ _ _ => rfl, rh, ?_⟩
  exact
    { T_pos := hV.ω_pos
      ℓ_pos := by norm_num
      hg := ⟨S.hg.measurable, S.hg.nonneg, fun t => by linarith [S.hg.le t]⟩
      hw := ⟨S.hw.measurable, S.hw.nonneg, fun t => by linarith [S.hw.le t]⟩
      hb := ⟨levelSuscept_measurable, fun t => (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8).trans (levelSuscept_mem t).1,
        fun t => by linarith [(levelSuscept_mem t).2]⟩
      low := fun t _ => (levelSuscept_mem t).1
      H_int := (rh.intervalIntegrable 0 _).mul_continuousOn
        (by rw [uIcc_of_le hV.ω_pos.le]; exact pop_continuousOn hV)
      H_nonneg := fun t _ => mul_nonneg (rh.nonneg t) (pop_nonneg hV t)
      H_pos := ⟨44, ⟨by norm_num, by simp only [levelRates]; norm_num⟩, fun σ hσ => by
        refine mul_pos ?_ (pop_pos hV hσ.2)
        rw [levelInfect, ite_eq_right (by rintro ⟨-, h⟩; linarith [hσ.1]), ite_eq_left hσ.1.le]
        positivity⟩ }

/-! ### The weight -/

/-- The infectivity times the population. -/
noncomputable def levelWeight (B σ : ℝ) : ℝ := levelInfect B σ * (levelRates B).pop σ

theorem weight_zero (h1 : σ < 22 ∨ 23 ≤ σ) (h2 : σ < 44) : levelWeight B σ = 0 := by
  rw [levelWeight, levelInfect, ite_eq_right (by rintro ⟨h3, h4⟩; rcases h1 with h | h <;> linarith),
    ite_eq_right h2.not_ge, zero_mul]

theorem weight_four (hB : 0 < B) (h1 : 22 ≤ σ) (h2 : σ < 23) : levelWeight B σ = 1 / 40 := by
  rw [levelWeight, levelInfect, ite_eq_left ⟨h1, h2⟩, levels_pop B (by linarith) (by linarith),
    alive_young (by linarith)]
  field_simp

theorem weight_seven (hB : 0 < B) (h1 : 44 ≤ σ) (h2 : σ ≤ 70) :
    levelWeight B σ = 4 / 13 * ((70 - σ) / 26) := by
  rw [levelWeight, levelInfect, ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left h1,
    levels_pop B (by linarith) h2, alive_old h1]
  field_simp

theorem weight_nonneg' (hB : 0 < B) (σ : ℝ) : 0 ≤ levelWeight B σ :=
  mul_nonneg (levelInfect_mem hB σ).1 (pop_nonneg (levels_valid hB) σ)

theorem weight_int (hB : 0 < B) : IntervalIntegrable (levelWeight B) volume 0 70 :=
  (levels_mix hB).setting.H_int

theorem integral_congr_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (e : ∀ t ∈ Ioo a b, f t = f' t) :
    ∫ t in a..b, f t = ∫ t in a..b, f' t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo e

/-- The weight of a function that is `u` before age 44 and `v` afterwards. -/
theorem weight_step (hB : 0 < B) (u v : ℝ) :
    IntervalIntegrable (fun σ => levelWeight B σ * if σ < 44 then u else v) volume 0 70 ∧
      ∫ σ in (0 : ℝ)..70, levelWeight B σ * (if σ < 44 then u else v) = u / 40 + 4 * v := by
  have hi : IntervalIntegrable (fun σ => levelWeight B σ * if σ < 44 then u else v) volume 0 70 := by
    refine ((weight_int hB).mul_const (max |u| |v|)).mono_fun
      ((weight_int hB).aestronglyMeasurable_restrict_uIoc.mul
        (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun σ => ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((?_ : _ ≤ max |u| |v|).trans (le_abs_self _)) (abs_nonneg _)
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨hi, ?_⟩
  have sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 70 →
      IntervalIntegrable (fun σ => levelWeight B σ * if σ < 44 then u else v) volume a b := fun h1 h2 h3 =>
    hi.mono_set (by
      rw [uIcc_of_le h2, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc h1 h3)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 22) (sub (by norm_num) (by norm_num) (by norm_num))
      (sub (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 22) (b := 23)
      (sub (by norm_num) (by norm_num) (by norm_num)) (sub (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 23) (b := 44)
      (sub (by norm_num) (by norm_num) (by norm_num)) (sub (by norm_num) (by norm_num) (by norm_num)),
    integral_congr_Ioo (f' := fun _ => 0) (by norm_num) fun t ht => by
      rw [weight_zero (Or.inl ht.2) (by linarith [ht.2]), zero_mul],
    integral_congr_Ioo (a := 22) (f' := fun _ => u / 40) (by norm_num) fun t ht => by
      rw [weight_four hB ht.1.le ht.2, ite_eq_left (by linarith [ht.2])]; ring,
    integral_congr_Ioo (a := 23) (f' := fun _ => 0) (by norm_num) fun t ht => by
      rw [weight_zero (Or.inr ht.1.le) ht.2, zero_mul],
    integral_congr_Ioo (a := 44) (f' := fun t => 4 / 13 * v * ((70 - t) / 26)) (by norm_num) fun t ht => by
      rw [weight_seven hB ht.1.le ht.2.le, ite_eq_right ht.1.not_gt]; ring,
    intervalIntegral.integral_const_mul, integral_old]
  norm_num; ring

/-- Bounds in the two stages in which people infect others give bounds for the level. -/
theorem weight_bounds (hB : 0 < B) {f : ℝ → ℝ} {u v u' v' : ℝ}
    (hf : IntervalIntegrable (fun σ => levelWeight B σ * f σ) volume 0 70)
    (h4 : ∀ t ∈ Ioo (22 : ℝ) 23, f t ∈ Icc u u') (h7 : ∀ t ∈ Ioo (44 : ℝ) 70, f t ∈ Icc v v') :
    ∫ σ in (0 : ℝ)..70, levelWeight B σ * f σ ∈ Icc (u / 40 + 4 * v) (u' / 40 + 4 * v') := by
  have cases : ∀ t ∈ Ioo (0 : ℝ) 70, levelWeight B t = 0 ∨ t = 22 ∨ t = 44 ∨ t ∈ Ioo (22 : ℝ) 23 ∨
      t ∈ Ioo (44 : ℝ) 70 := fun t ht => by
    rcases lt_trichotomy t 22 with h | h | h
    · exact Or.inl (weight_zero (Or.inl h) (by linarith))
    · exact Or.inr (Or.inl h)
    rcases lt_or_ge t 23 with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))
    rcases lt_trichotomy t 44 with h'' | h'' | h''
    · exact Or.inl (weight_zero (Or.inr h') h'')
    · exact Or.inr (Or.inr (Or.inl h''))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h'', ht.2⟩)))
  have hne : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 70), t ∈ Ioo (0 : ℝ) 70 ∧ t ≠ 22 ∧ t ≠ 44 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := volume) (22 : ℝ))),
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := volume) (44 : ℝ)))] with t h1 h2 h3
      using ⟨h1, h2, h3⟩
  obtain ⟨i1, e1⟩ := weight_step hB u v
  obtain ⟨i2, e2⟩ := weight_step hB u' v'
  rw [← e1, ← e2]
  have key : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 70),
      levelWeight B t * (if t < 44 then u else v) ≤ levelWeight B t * f t ∧
        levelWeight B t * f t ≤ levelWeight B t * (if t < 44 then u' else v') := by
    filter_upwards [hne] with t ht
    have hw := weight_nonneg' hB t
    rcases cases t ht.1 with h | h | h | h | h
    · simp [h]
    · exact absurd h ht.2.1
    · exact absurd h ht.2.2
    · have h44 : t < 44 := by linarith [h.2]
      rw [ite_eq_left h44, ite_eq_left h44]
      exact ⟨mul_le_mul_of_nonneg_left (h4 t h).1 hw, mul_le_mul_of_nonneg_left (h4 t h).2 hw⟩
    · rw [ite_eq_right h.1.not_gt, ite_eq_right h.1.not_gt]
      exact ⟨mul_le_mul_of_nonneg_left (h7 t h).1 hw, mul_le_mul_of_nonneg_left (h7 t h).2 hw⟩
  exact ⟨intervalIntegral.integral_mono_ae_restrict (by norm_num) i1 hf (key.mono fun t h => h.1),
    intervalIntegral.integral_mono_ae_restrict (by norm_num) hf i2 (key.mono fun t h => h.2)⟩

/-! ### `R0` -/

theorem exp_neg_eight_ge : 0.000334 ≤ Real.exp (-8) := by
  have h2 : 0.3678 ≤ Real.exp (-1) := by have := Real.exp_neg_one_gt_d9; norm_num at this ⊢; linarith
  calc (0.000334 : ℝ) ≤ 0.3678 ^ 8 := by norm_num
    _ ≤ Real.exp (-1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
    _ = Real.exp ((8 : ℕ) * (-1)) := (Real.exp_natCast_mul _ _).symm
    _ = _ := by norm_num

theorem levels_R0 (hB : 0 < B) : ∃ r, (levelRates B).HasR0 r ∧ 14.5 < r ∧ r < 14.6 := by
  have M := levels_mix hB
  have S := levels_stages B
  have hC := M.setting.C_nonneg
  obtain ⟨A, y, hA⟩ : ∃ A y, Setting.First (cut (levelRates B) (levelRates B).γ)
      (cut (levelRates B) (levelRates B).δ) levelSuscept (levelRates B).ω A y :=
    exists_sys M.setting.T_pos.le hC M.setting.hg M.setting.hw ⟨measurable_const, fun _ => le_rfl, fun _ => hC⟩
      M.setting.hb.measurable (D := 400 + 1 / B) fun t => by
        rw [abs_of_nonneg (M.setting.hb.nonneg t)]; exact M.setting.hb.le t
  refine ⟨_, M.hasR0 hA, ?_⟩
  set g := cut (levelRates B) (levelRates B).γ
  have dA : AEDeriv A (fun t => levelSuscept t - g t * A t) 0 70 := hA.dx.congr_deriv fun t => by ring
  -- without recovery `A` grows at the rate of the susceptibility
  have grow : ∀ {a b k : ℝ}, 0 ≤ a → a ≤ b → b ≤ 70 → (∀ t ∈ Ioo a b, g t = 0) →
      (∀ t ∈ Ioo a b, levelSuscept t = k) → A b = A a + k * (b - a) := fun {a b k} h1 h2 h3 h4 h5 => by
    have := ((dA.mono h1 h2 h3).sub (AEDeriv.id_mul k a b)).eq_of_zero h2
      (ae_of_all _ fun t ht => by rw [h4 t ht, h5 t ht]; ring)
    linarith
  -- in a stage with recovery it decays
  have fall : ∀ {a : ℝ}, 0 ≤ a → a + 1 ≤ 70 → (∀ t ∈ Ioo a (a + 1), g t = 8) →
      (∀ t ∈ Ioo a (a + 1), levelSuscept t = 1 / 10 ^ 8) → 0 ≤ A a →
      Real.exp (-8) * A a ≤ A (a + 1) ∧ A (a + 1) ≤ Real.exp (-8) * A a + 1 / 10 ^ 8 :=
    fun {a} h1 h3 h4 h5 h6 => by
      have d := dA.mono h1 (by linarith : a ≤ a + 1) h3
      have u1 := d.exp_le (by linarith) (K := 8) (ae_of_all _ fun t ht => by
        rw [h4 t ht, h5 t ht]; linarith [(by norm_num : (0 : ℝ) < 1 / 10 ^ 8)])
      have u2 := d.decay (p := fun _ => 8) (m := 8) (c := 1 / 10 ^ 8) (by linarith) intervalIntegrable_const
        (fun _ _ => by norm_num) (by simp) (ae_of_all _ fun t ht => by
          rw [h4 t ht, h5 t ht, sub_add_cancel, abs_of_nonneg (by norm_num)]) (by norm_num)
      rw [abs_of_nonneg h6, add_sub_cancel_left, mul_one] at u2
      refine ⟨?_, (le_abs_self _).trans u2⟩
      have e1 : Real.exp (8 * (a + 1)) = Real.exp (8 * a) * Real.exp 8 := by rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (-8) * Real.exp 8 = 1 := by rw [← Real.exp_add]; simp
      rw [e1] at u1
      have u3 : A a ≤ A (a + 1) * Real.exp 8 :=
        le_of_mul_le_mul_right (by linarith : A a * Real.exp (8 * a) ≤ A (a + 1) * Real.exp 8 * Real.exp (8 * a))
          (Real.exp_pos _)
      have u4 := mul_le_mul_of_nonneg_left u3 (Real.exp_pos (-8)).le
      linear_combination u4 + A (a + 1) * e2
  have he := exp_neg_eight
  have he' := exp_neg_eight_ge
  have A0 : A 0 = 0 := hA.x_zero
  have A20 := grow (k := 1 / 20) le_rfl (by norm_num : (0 : ℝ) ≤ 20) (by norm_num) S.g1
    fun t ht => suscept_one ht.2
  have A21 := fall (a := 20) (by norm_num) (by norm_num) (by norm_num; exact fun t h1 h2 => S.g2 t ⟨h1, h2⟩)
    (fun t ht => suscept_two ht.1.le (by linarith [ht.2])) (by rw [A20, A0]; norm_num)
  have A22 := grow (k := 400) (by norm_num) (by norm_num : (21 : ℝ) ≤ 22) (by norm_num)
    (fun t ht => S.g3 t ⟨ht.1, by linarith [ht.2]⟩) fun t ht => suscept_three ht.1.le ht.2
  have A4 : ∀ a ∈ Icc (22 : ℝ) 23, A a = A 22 + 1 / 10 ^ 8 * (a - 22) := fun a ha =>
    grow (by norm_num) ha.1 (by linarith [ha.2]) (fun t ht => S.g3 t ⟨by linarith [ht.1], by linarith [ht.2, ha.2]⟩)
      fun t ht => suscept_four ht.1.le (by linarith [ht.2, ha.2])
  have A23 := A4 23 ⟨by norm_num, le_rfl⟩
  rw [A20, A0] at A21
  norm_num at A21 A22 A23
  have A24 := fall (a := 23) (by norm_num) (by norm_num) (by norm_num; exact fun t h1 h2 => S.g5 t ⟨h1, h2⟩)
    (fun t ht => suscept_four (by linarith [ht.1]) (by linarith [ht.2])) (by linarith [Real.exp_pos (-8)])
  norm_num at A24
  have A44 := grow (k := 1 / 20) (by norm_num) (by norm_num : (24 : ℝ) ≤ 44) (by norm_num)
    (fun t ht => S.g6 t ⟨ht.1, by linarith [ht.2]⟩) fun t ht => suscept_six ht.1.le ht.2
  have A7 : ∀ a ∈ Icc (44 : ℝ) 70, A a = A 44 + 1 / 10 ^ 8 * (a - 44) := fun a ha =>
    grow (by norm_num) ha.1 ha.2 (fun t ht => S.g6 t ⟨by linarith [ht.1], by linarith [ht.2, ha.2]⟩)
      fun t ht => suscept_seven ht.1.le
  norm_num at A44
  have l23 : 400 ≤ A 23 := by linarith [Real.exp_pos (-8)]
  have u23 : A 23 ≤ 400.001 := by norm_num at he ⊢; linarith
  have l24 : 0.1336 ≤ A 24 := by
    have := mul_le_mul he' l23 (by norm_num) (Real.exp_pos (-8)).le
    norm_num at this ⊢; linarith
  have u24 : A 24 ≤ 0.1361 := by
    have := mul_le_mul he u23 (by linarith) (by norm_num)
    norm_num at this ⊢; linarith
  have := weight_bounds hB (f := A) (u := 400) (u' := 400.001) (v := 1.1336) (v' := 1.1362)
    (M.setting.int_mul (hA.dx.continuousOn M.setting.T_pos.le))
    (fun t ht => by
      have := A4 t (Ioo_subset_Icc_self ht)
      have h1 := ht.1
      have h2 := ht.2
      norm_num at u23 this ⊢
      constructor <;> linarith [Real.exp_pos (-8)])
    (fun t ht => by
      have := A7 t (Ioo_subset_Icc_self ht)
      have h1 := ht.1
      have h2 := ht.2
      norm_num at l24 u24 this ⊢
      constructor <;> linarith)
  have h1 := this.1
  have h2 := this.2
  constructor
  · refine lt_of_lt_of_le (by norm_num) h1
  · refine lt_of_le_of_lt h2 (by norm_num)

end SIRS.AgeStructure
