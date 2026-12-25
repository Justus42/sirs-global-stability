module

public import SIRS.AgeStructure.Pressure

@[expose] public section

/-!
# The example satisfies the assumptions of the paper

`valid` and `separable` for `rates B`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- The infectivity at each age. -/
noncomputable def infect (B σ : ℝ) : ℝ := if 24 ≤ σ then 200 / (3 * B) else 0

variable {B : ℝ}

theorem β_eq (B a σ : ℝ) : (rates B).β a σ = suscept a * infect B σ := rfl

theorem suscept_measurable : Measurable suscept :=
  Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem infect_measurable (B : ℝ) : Measurable (infect B) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem suscept_mem (a : ℝ) : suscept a ∈ Icc (0 : ℝ) 2000 := by
  unfold suscept; split_ifs <;> constructor <;> norm_num

theorem infect_mem (hB : 0 < B) (σ : ℝ) : infect B σ ∈ Icc 0 (200 / (3 * B)) := by
  have : 0 < 200 / (3 * B) := by positivity
  unfold infect; split_ifs
  · exact ⟨this.le, le_rfl⟩
  · exact ⟨le_rfl, this.le⟩

/-- `1` near the age `c`, and `0` elsewhere. -/
noncomputable def near (c h : ℝ) : ℝ → ℝ := (Icc (c - |h|) (c + |h|)).indicator fun _ => 1

theorem near_nonneg (c h a : ℝ) : 0 ≤ near c h a := indicator_nonneg (fun _ _ => zero_le_one) a

theorem near_integrable (c h : ℝ) : IntervalIntegrable (near c h) volume 0 27 := by
  rw [intervalIntegrable_iff, uIoc_of_le (by norm_num)]
  exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc

theorem integral_near_le (c h : ℝ) : ∫ a in (0 : ℝ)..27, near c h a ≤ 2 * |h| := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  unfold near
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]
  calc (volume.restrict (Ioc (0 : ℝ) 27)).real (Icc (c - |h|) (c + |h|))
      ≤ volume.real (Icc (c - |h|) (c + |h|)) :=
        ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
    _ = 2 * |h| := by
        rw [Real.volume_real_Icc_of_le (by linarith [abs_nonneg h])]; ring

/-- The susceptibility, set to `0` outside the ages between `0` and `27`. -/
noncomputable def susceptExt (a : ℝ) : ℝ := if a ∈ Ioo (0 : ℝ) 27 then suscept a else 0

theorem susceptExt_shift (a h : ℝ) :
    |susceptExt (a + h) - susceptExt a|
      ≤ 2000 * (near 0 h a + near 20 h a + near 21 h a + near 27 h a) := by
  have n0 := near_nonneg 0 h a
  have n20 := near_nonneg 20 h a
  have n21 := near_nonneg 21 h a
  have n27 := near_nonneg 27 h a
  have hm : ∀ x, susceptExt x ∈ Icc (0 : ℝ) 2000 := fun x => by
    unfold susceptExt; split_ifs
    · exact suscept_mem x
    · constructor <;> norm_num
  have hle : |susceptExt (a + h) - susceptExt a| ≤ 2000 := by
    rw [abs_le]; constructor <;> linarith [(hm (a + h)).1, (hm (a + h)).2, (hm a).1, (hm a).2]
  have one : ∀ c, a ∈ Icc (c - |h|) (c + |h|) → near c h a = 1 := fun c hc => by
    rw [near, indicator_of_mem hc]
  by_cases h0 : a ∈ Icc (0 - |h|) (0 + |h|)
  · linarith [one _ h0]
  by_cases h20 : a ∈ Icc (20 - |h|) (20 + |h|)
  · linarith [one _ h20]
  by_cases h21 : a ∈ Icc (21 - |h|) (21 + |h|)
  · linarith [one _ h21]
  by_cases h27 : a ∈ Icc (27 - |h|) (27 + |h|)
  · linarith [one _ h27]
  have same : ∀ c, a ∉ Icc (c - |h|) (c + |h|) → (a + h < c ∧ a < c) ∨ (c < a + h ∧ c < a) := by
    intro c hc
    have h1 := neg_abs_le h
    have h2 := le_abs_self h
    rcases lt_or_ge a (c - |h|) with h3 | h3
    · exact Or.inl ⟨by linarith, by linarith [abs_nonneg h]⟩
    · have h4 : c + |h| < a := not_le.1 fun h5 => hc ⟨h3, h5⟩
      exact Or.inr ⟨by linarith, by linarith [abs_nonneg h]⟩
  have e : susceptExt (a + h) = susceptExt a := by
    have lt : ∀ c, a ∉ Icc (c - |h|) (c + |h|) → (a + h < c ↔ a < c) := fun c hc => by
      rcases same c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_true h1 h2
      · exact iff_of_false h1.not_gt h2.not_gt
    have gt : (0 < a + h ↔ 0 < a) := by
      rcases same 0 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_false h1.not_gt h2.not_gt
      · exact iff_of_true h1 h2
    simp only [susceptExt, suscept, mem_Ioo, gt, lt 27 h27, lt 21 h21, ← not_lt (b := (20 : ℝ)),
      lt 20 h20]
  rw [e, sub_self, abs_zero]
  positivity

theorem βext_eq (B a σ : ℝ) :
    (rates B).βext a σ = susceptExt a * (if σ ∈ Ioo (0 : ℝ) 27 then infect B σ else 0) := by
  have hω : (rates B).ω = 27 := rfl
  rw [Params.βext, susceptExt, β_eq, hω]
  by_cases h1 : a ∈ Ioo (0 : ℝ) 27 <;> by_cases h2 : σ ∈ Ioo (0 : ℝ) 27 <;> simp [h1, h2]

theorem continuous_in_mean (hB : 0 < B) : ∀ ε > 0, ∃ h₀ > 0, ∀ h, |h| < h₀ → ∀ σ,
    ∫ a in 0..(rates B).ω, |(rates B).βext (a + h) σ - (rates B).βext a σ| ≤ ε := by
  intro ε hε
  have hW : 0 < 200 / (3 * B) := by positivity
  set W := 200 / (3 * B)
  refine ⟨ε / (W * 16000), by positivity, fun h hh σ => ?_⟩
  set w := if σ ∈ Ioo (0 : ℝ) 27 then infect B σ else 0 with hw
  have hw0 : 0 ≤ w ∧ w ≤ W := by
    rw [hw]; split_ifs
    · exact infect_mem hB σ
    · exact ⟨le_rfl, hW.le⟩
  have hint : ∀ c, IntervalIntegrable (near c h) volume 0 27 := fun c => near_integrable c h
  have hb : ‖∫ a in (0 : ℝ)..27, |(rates B).βext (a + h) σ - (rates B).βext a σ|‖
      ≤ ∫ a in (0 : ℝ)..27, W * 2000 * (near 0 h a + near 20 h a + near 21 h a + near 27 h a) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun a _ => ?_)
      ((((hint 0).add (hint 20)).add (hint 21)).add (hint 27) |>.const_mul _)
    rw [βext_eq, βext_eq, ← sub_mul, Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hw0.1, mul_comm]
    calc w * |susceptExt (a + h) - susceptExt a|
        ≤ W * (2000 * (near 0 h a + near 20 h a + near 21 h a + near 27 h a)) :=
          mul_le_mul hw0.2 (susceptExt_shift a h) (abs_nonneg _) hW.le
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hint 0).add (hint 20)).add (hint 21)) (hint 27),
    intervalIntegral.integral_add ((hint 0).add (hint 20)) (hint 21),
    intervalIntegral.integral_add (hint 0) (hint 20)] at hb
  have h1 := integral_near_le 0 h
  have h2 := integral_near_le 20 h
  have h3 := integral_near_le 21 h
  have h4 := integral_near_le 27 h
  have h5 : |h| * (W * 16000) < ε := (lt_div_iff₀ (by positivity)).1 hh
  calc _ ≤ _ := (le_abs_self _).trans hb
    _ ≤ W * 2000 * (8 * |h|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ ε := by linarith

theorem separable (hB : 0 < B) : (rates B).Separable :=
  ⟨suscept, infect B, suscept_measurable, infect_measurable B, ⟨max 2000 (200 / (3 * B)), fun a _ =>
    ⟨⟨(suscept_mem a).1, (suscept_mem a).2.trans (le_max_left _ _)⟩,
      ⟨(infect_mem hB a).1, (infect_mem hB a).2.trans (le_max_right _ _)⟩⟩⟩, fun _ _ _ _ => rfl⟩

theorem μ_infinite (B : ℝ) :
    Tendsto (fun a => ∫ σ in 0..a, (rates B).μ σ) (𝓝[<] (rates B).ω) atTop := by
  have h27 : dens 27 = 0 := by rw [dens_old (by norm_num)]; norm_num
  have h1 : Tendsto dens (𝓝[<] 27) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (dens_continuous.tendsto 27).mono_left (nhdsWithin_le_nhds (s := Iio 27))
      rwa [h27] at this
    · filter_upwards [self_mem_nhdsWithin] with a ha using dens_pos ha
  have h2 : Tendsto (fun a => -Real.log (dens a)) (𝓝[<] 27) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine Tendsto.congr' ?_ h2
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 27 by norm_num)] with a ha
  exact (integral_μ B ha.1.le ha.2).symm

theorem valid (hB : 0 < B) : (rates B).Valid where
  ω_pos := by simp only [rates]; norm_num
  B_pos := hB
  m_measurable := measurable_const
  μ_measurable := Measurable.ite measurableSet_Iio measurable_const (by fun_prop)
  γ_measurable := Measurable.ite (measurableSet_Iio.union measurableSet_Ici) measurable_const
    measurable_const
  δ_measurable := Measurable.ite measurableSet_Ico measurable_const measurable_const
  β_measurable := (suscept_measurable.comp measurable_fst).mul
    ((infect_measurable B).comp measurable_snd)
  bounded := by
    have hW : 0 < 200 / (3 * B) := by positivity
    refine ⟨10 + 2000 * (200 / (3 * B)), fun a _ => ⟨?_, ?_, ?_, fun σ _ => ?_⟩⟩
    · simp only [rates]; constructor <;> [norm_num; linarith]
    · simp only [rates]; split_ifs <;> constructor <;> linarith
    · simp only [rates]; split_ifs <;> constructor <;> linarith
    · rw [β_eq]
      have h1 := suscept_mem a
      have h2 := infect_mem hB σ
      refine ⟨mul_nonneg h1.1 h2.1, ?_⟩
      have := mul_le_mul h1.2 h2.2 h2.1 (by norm_num)
      linarith
  μ_nonneg := fun a ha => by
    have : a < 27 := ha.2
    simp only [rates]; split_ifs
    · exact le_rfl
    · exact one_div_nonneg.2 (by linarith)
  μ_integrable := fun a ha => μ_integrable B ha.1.le ha.2
  μ_infinite := μ_infinite B
  net_reproduction := by
    have e : ∫ a in (0 : ℝ)..27, (rates B).m a * (rates B).survival a
        = ∫ a in (0 : ℝ)..27, 2 / 51 * dens a :=
      intervalIntegral.integral_congr fun a ha => by
        rw [uIcc_of_le (by norm_num)] at ha
        rw [survival_eq B ha.1 ha.2]; rfl
    refine e.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_dens]; norm_num
  oldest_infect := by
    refine ⟨3, ⟨by norm_num, by simp only [rates]; norm_num⟩, 200 / (3 * B), by positivity,
      fun a _ σ hσ => ?_⟩
    have h1 : (24 : ℝ) ≤ σ := by have := hσ.1; simp only [rates] at this; linarith
    have h2 : 1 ≤ suscept a := by unfold suscept; split_ifs <;> norm_num
    rw [β_eq, infect, ite_eq_left h1]
    exact le_mul_of_one_le_left (by positivity) h2
  continuous_in_mean := continuous_in_mean hB

end SIRS.AgeStructure
