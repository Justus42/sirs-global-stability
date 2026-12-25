module

public import SIRS.AgeStructure.Cohort

@[expose] public section

/-!
# The infection pressure

A pressure `J` between `0` and `10` belongs to an equilibrium if and only if it reproduces itself. Here we
need one direction: `pressure J = J` gives an equilibrium (`isEndemic_of_pressure`). Comparing `pressure J`
with `J` at `1/10000`, `1/400`, `1/5` and `8` gives three such `J`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-! ### The population -/

/-- The share of people who reach age `a`. -/
noncomputable def dens (a : ℝ) : ℝ := min 1 ((27 - a) / 3)

theorem dens_continuous : Continuous dens := by unfold dens; fun_prop

theorem dens_young {a : ℝ} (h : a ≤ 24) : dens a = 1 := min_eq_left (by linarith)

theorem dens_old {a : ℝ} (h : 24 ≤ a) : dens a = (27 - a) / 3 := min_eq_right (by linarith)

theorem dens_pos {a : ℝ} (h : a < 27) : 0 < dens a := lt_min one_pos (by linarith)

theorem dens_nonneg {a : ℝ} (h : a ≤ 27) : 0 ≤ dens a := le_min zero_le_one (by linarith)

theorem μ_monotone (B : ℝ) {a : ℝ} (ha : a < 27) : MonotoneOn (rates B).μ (Iic a) := by
  intro x hx y hy hxy
  have hy' : y < 27 := lt_of_le_of_lt hy ha
  simp only [rates]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact one_div_nonneg.2 (by linarith)
  · linarith
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem μ_integrable (B : ℝ) {a : ℝ} (h0 : 0 ≤ a) (ha : a < 27) :
    IntervalIntegrable (rates B).μ volume 0 a := by
  apply MonotoneOn.intervalIntegrable
  refine (μ_monotone B ha).mono ?_
  rw [uIcc_of_le h0]; exact Icc_subset_Iic_self

theorem dens_deriv (B : ℝ) {a : ℝ} (ha : a < 27) (h24 : a ≠ 24) :
    HasDerivAt dens (-(rates B).μ a * dens a) a := by
  simp only [rates]
  rcases h24.lt_or_gt with h | h
  · refine ((hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq
      (mem_of_superset (Iio_mem_nhds h) fun x hx => dens_young (le_of_lt hx))).congr_deriv ?_
    simp [h]
  · have h1 : HasDerivAt (fun a : ℝ => (27 - a) / 3) (-1 / 3) a :=
      ((hasDerivAt_id a).const_sub 27).div_const 3
    refine (h1.congr_of_eventuallyEq
      (mem_of_superset (Ioi_mem_nhds h) fun x hx => dens_old (le_of_lt hx))).congr_deriv ?_
    have : 27 - a ≠ 0 := by linarith
    rw [ite_eq_right h.not_gt, dens_old h.le]; field_simp

theorem integral_μ (B : ℝ) {a : ℝ} (h0 : 0 ≤ a) (ha : a < 27) :
    ∫ σ in 0..a, (rates B).μ σ = -Real.log (dens a) := by
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (fun a => -Real.log (dens a)) (rates B).μ h0
    (countable_singleton (24 : ℝ))
    (ContinuousOn.neg (dens_continuous.continuousOn.log fun x hx =>
      (dens_pos (lt_of_le_of_lt hx.2 ha)).ne'))
    (fun x hx => by
      have hx27 : x < 27 := hx.1.2.trans ha
      refine ((dens_deriv B hx27 hx.2).log (dens_pos hx27).ne').neg.congr_deriv ?_
      have := (dens_pos hx27).ne'
      field_simp)
    (μ_integrable B h0 ha)
  rw [h, dens_young (a := 0) (by norm_num)]; simp

theorem survival_eq (B : ℝ) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 27) : (rates B).survival a = dens a := by
  rw [Params.survival]
  rcases ha.lt_or_eq with h | rfl
  · rw [ite_eq_left (show a < (rates B).ω from h), integral_μ B h0 h, neg_neg, Real.exp_log (dens_pos h)]
  · rw [ite_eq_right (show ¬ (27 : ℝ) < (rates B).ω from lt_irrefl _), dens_old (by norm_num)]; norm_num

theorem pop_eq (B : ℝ) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 27) : (rates B).pop a = B * dens a := by
  rw [Params.pop, survival_eq B h0 ha]; rfl

theorem integral_dens : ∫ a in (0 : ℝ)..27, dens a = 51 / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 24)
    (dens_continuous.intervalIntegrable _ _) (dens_continuous.intervalIntegrable _ _)]
  have h1 : ∫ a in (0 : ℝ)..24, dens a = ∫ _ in (0 : ℝ)..24, (1 : ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; exact dens_young hx.2
  have h2 : ∫ a in (24 : ℝ)..27, dens a = ∫ a in (24 : ℝ)..27, (27 - a) / 3 :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; exact dens_old hx.1
  rw [h1, h2, intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp) (by simp)]
  norm_num

/-! ### The pressure -/

/-- Only the ages from 24 on infect others. -/
theorem integral_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ σ in (0 : ℝ)..27, (if 24 ≤ σ then f σ else 0) = ∫ σ in (24 : ℝ)..27, f σ := by
  have h : (fun σ : ℝ => if 24 ≤ σ then f σ else 0) = (Ici (24 : ℝ)).indicator f := by
    ext σ; simp [indicator]
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num), h,
    setIntegral_indicator measurableSet_Ici, ← integral_Icc_eq_integral_Ioc]
  congr 2
  ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩

/-- Infectivity times population at the ages from 24 to 27. The number of births drops out. -/
noncomputable def weight (σ : ℝ) : ℝ := 200 / 9 * (27 - σ)

theorem weight_continuous : Continuous weight := by unfold weight; fun_prop

theorem weight_nonneg {σ : ℝ} (h : σ ≤ 27) : 0 ≤ weight σ := mul_nonneg (by norm_num) (by linarith)

theorem integral_weight : ∫ σ in (24 : ℝ)..27, weight σ = 100 := by
  simp only [weight]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
  norm_num

/-- The pressure that the infected of the cohort under the pressure `J` exert. -/
noncomputable def pressure (J : ℝ) : ℝ := ∫ σ in (24 : ℝ)..27, weight σ * inf4 J σ

theorem inf4_continuous (J : ℝ) : Continuous (inf4 J) := by
  have k := kern_continuous J 22
  unfold inf4; fun_prop

theorem force_eq {B : ℝ} (hB : 0 < B) (J a : ℝ) :
    (rates B).force (fun σ => (rates B).pop σ * inf J σ) a = suscept a * pressure J := by
  have h : EqOn (fun σ => (rates B).β a σ * ((rates B).pop σ * inf J σ))
      (fun σ => suscept a * (if 24 ≤ σ then weight σ * inf4 J σ else 0)) (uIcc 0 27) := by
    intro σ hσ
    rw [uIcc_of_le (by norm_num)] at hσ
    simp only [pop_eq B hσ.1 hσ.2]
    by_cases h : 24 ≤ σ
    · simp only [rates, suscept, h, ite_true]
      rw [dens_old h, inf_eq_inf4 (by linarith), weight]
      field_simp; ring
    · simp [rates, h]
  have h' := intervalIntegral.integral_congr (μ := volume) h
  rw [intervalIntegral.integral_const_mul, integral_cut] at h'
  exact h'

theorem suscept_pos (a : ℝ) : 0 < suscept a := by unfold suscept; split_ifs <;> norm_num

theorem isEndemic_of_pressure {B J : ℝ} (hB : 0 < B) (h0 : 0 < J) (hJ : J < 10) (h : pressure J = J) :
    (rates B).IsEndemic (fun a => (rates B).pop a * sus J a) (fun a => (rates B).pop a * inf J a)
      (fun a => (rates B).pop a * imm J a) := by
  have hω : (rates B).ω = 27 := rfl
  have hpc : ContinuousOn (rates B).pop (Icc 0 27) :=
    (continuous_const.mul dens_continuous).continuousOn.congr fun a ha => pop_eq B ha.1 ha.2
  have hp0 : ∀ a ∈ Icc (0 : ℝ) 27, 0 ≤ (rates B).pop a := fun a ha => by
    rw [pop_eq B ha.1 ha.2]; exact mul_nonneg hB.le (dens_nonneg ha.2)
  have hf : ∀ a, (rates B).force (fun σ => (rates B).pop σ * inf J σ) a = suscept a * J := fun a => by
    rw [force_eq hB, h]
  have hsum : ∀ a, (rates B).pop a * sus J a + (rates B).pop a * inf J a + (rates B).pop a * imm J a
      = (rates B).pop a := fun a => by rw [inf]; ring
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, fun a _ => hsum a, ?_, ?_, {20, 21, 22, 24}, by simp, ?_⟩, ?_⟩
  · exact hpc.mul (sus_continuous J).continuousOn
  · exact hpc.mul (inf_continuous J).continuousOn
  · exact hpc.mul (imm_continuous J).continuousOn
  · intro a ha
    exact ⟨mul_nonneg (hp0 a ha) (sus_nonneg h0.le hJ a),
      mul_nonneg (hp0 a ha) (inf_nonneg h0.le hJ ha.1), mul_nonneg (hp0 a ha) (imm_nonneg h0.le hJ a)⟩
  · simp only [hsum, sus_zero, hω]
    have e : ∫ a in (0 : ℝ)..27, (rates B).m a * (rates B).pop a
        = ∫ a in (0 : ℝ)..27, 2 / 51 * B * dens a :=
      intervalIntegral.integral_congr fun a ha => by
        rw [uIcc_of_le (by norm_num)] at ha
        rw [pop_eq B ha.1 ha.2]; simp only [rates]; ring
    rw [e, intervalIntegral.integral_const_mul, integral_dens, pop_eq B le_rfl (by norm_num),
      dens_young (by norm_num)]
    ring
  · simp [inf, sus_zero, imm_zero]
  · intro a ha haF
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at haF
    obtain ⟨h20, h21, h22, h24⟩ := haF
    have hpd : HasDerivAt (rates B).pop (-(rates B).μ a * (rates B).pop a) a := by
      refine (((dens_deriv B ha.2 h24).const_mul B).congr_of_eventuallyEq
        (mem_of_superset (Ioo_mem_nhds ha.1 ha.2) fun x hx => pop_eq B hx.1.le hx.2.le)).congr_deriv ?_
      rw [pop_eq B ha.1.le ha.2.le]; ring
    have hs := sus_deriv hJ B h20 h21 h22
    have hr := imm_deriv hJ B h20 h21 h22
    have hi : HasDerivAt (inf J) _ a := ((hasDerivAt_const a (1 : ℝ)).sub hs).sub hr
    rw [hf]
    refine ⟨(hpd.mul hs).congr_deriv ?_, (hpd.mul hi).congr_deriv ?_, (hpd.mul hr).congr_deriv ?_⟩ <;> ring
  · refine ⟨25, ⟨by norm_num, by simp only [hω]; norm_num⟩, mul_pos ?_ ?_⟩
    · rw [pop_eq B (by norm_num) (by norm_num)]; exact mul_pos hB (dens_pos (by norm_num))
    · rw [inf_eq_inf4 (by norm_num)]
      have hk : 0 < kern J (25 - 22) :=
        div_pos (sub_pos.2 (Real.exp_lt_exp.2 (by linarith))) (by linarith)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (i22_nonneg h0.le hJ) (Real.exp_pos _).le)
        (mul_pos (mul_pos (s22_pos h0.le hJ) h0) hk)

/-! ### The pressure is continuous -/

theorem pressure_continuousOn : ContinuousOn pressure (Iio 10) := by
  have hE : Continuous fun J : ℝ => ∫ σ in (24 : ℝ)..27, weight σ * Real.exp (-(J * (σ - 22))) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have := weight_continuous
    fun_prop
  have hk : ∀ x, ContinuousOn (fun J => kern J x) (Iio 10) := fun x => by
    unfold kern
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun J hJ => ?_
    have : J < 10 := hJ
    linarith
  have h20 : ContinuousOn s20 (Iio 10) := by unfold s20; fun_prop
  have hr20 : ContinuousOn r20 (Iio 10) := by
    unfold r20; exact (continuousOn_const.sub h20).sub (continuousOn_id.mul (hk 20))
  have h21 : ContinuousOn s21 (Iio 10) := by unfold s21; exact h20.mul (by fun_prop)
  have h22 : ContinuousOn s22 (Iio 10) := by
    unfold s22; exact (h21.mul (by fun_prop)).add ((continuousOn_const.mul hr20).mul (hk 1))
  have hi22 : ContinuousOn i22 (Iio 10) := by
    unfold i22 r22; exact (continuousOn_const.sub h22).sub (hr20.mul continuousOn_const)
  have key : ∀ J, pressure J = i22 J * (∫ σ in (24 : ℝ)..27, weight σ * Real.exp (-(10 * (σ - 22))))
      + s22 J * J * (((∫ σ in (24 : ℝ)..27, weight σ * Real.exp (-(J * (σ - 22))))
        - ∫ σ in (24 : ℝ)..27, weight σ * Real.exp (-(10 * (σ - 22)))) / (10 - J)) := by
    intro J
    have hw := weight_continuous
    have hi : ∀ c, IntervalIntegrable (fun σ => weight σ * Real.exp (-(c * (σ - 22)))) volume 24 27 :=
      fun c => (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hi J) (hi 10), ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi 10).const_mul _)
        ((((hi J).sub (hi 10)).div_const _).const_mul _)]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    simp only [inf4, kern]; ring
  refine ContinuousOn.congr ?_ fun J _ => key J
  refine (hi22.mul continuousOn_const).add ((h22.mul continuousOn_id).mul
    ((hE.continuousOn.sub continuousOn_const).div (by fun_prop) fun J hJ => ?_))
  have : J < 10 := hJ
  linarith

/-! ### Four comparisons -/

theorem lt_pressure {J c : ℝ} (hc : J < 100 * c) (h : ∀ σ ∈ Icc (24 : ℝ) 27, c ≤ inf4 J σ) :
    J < pressure J := by
  refine hc.trans_le ?_
  rw [← integral_weight, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((weight_continuous.mul continuous_const).intervalIntegrable _ _)
    ((weight_continuous.mul (inf4_continuous J)).intervalIntegrable _ _) fun σ hσ =>
      mul_le_mul_of_nonneg_left (h σ hσ) (weight_nonneg hσ.2)

theorem pressure_lt {J c : ℝ} (hc : 100 * c < J) (h : ∀ σ ∈ Icc (24 : ℝ) 27, inf4 J σ ≤ c) :
    pressure J < J := by
  refine lt_of_le_of_lt ?_ hc
  rw [← integral_weight, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((weight_continuous.mul (inf4_continuous J)).intervalIntegrable _ _)
    ((weight_continuous.mul continuous_const).intervalIntegrable _ _) fun σ hσ =>
      mul_le_mul_of_nonneg_left (h σ hσ) (weight_nonneg hσ.2)

theorem exp_neg_le_half_pow (n : ℕ) {x : ℝ} (h : n ≤ x) : Real.exp (-x) ≤ (1 / 2) ^ n := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by have := Real.exp_neg_one_lt_d9; linarith
  calc Real.exp (-x) ≤ Real.exp (n * (-1)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-1) ^ n := Real.exp_natCast_mul _ _
    _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

theorem one_sub_le_exp (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have := Real.add_one_le_exp (-x); linarith

variable {J : ℝ}

theorem i22_le_one (h0 : 0 ≤ J) (hJ : J < 10) : i22 J ≤ 1 := by
  have := s22_pos h0 hJ
  have := r22_nonneg h0 hJ
  rw [i22]; linarith

theorem inf4_ge (h0 : 0 ≤ J) (hJ : J < 10) {k a : ℝ} (hk : k ≤ kern J (a - 22)) :
    s22 J * J * k ≤ inf4 J a := by
  have h1 := mul_nonneg (i22_nonneg h0 hJ) (Real.exp_pos (-(10 * (a - 22)))).le
  have h2 := mul_le_mul_of_nonneg_left hk (mul_nonneg (s22_pos h0 hJ).le h0)
  rw [inf4]; linarith

theorem kern_ge {a : ℝ} (h0 : 0 ≤ J) (hJ : J < 10) (ha : a ∈ Icc (24 : ℝ) 27) {e : ℝ}
    (he : e ≤ Real.exp (-(5 * J))) : (e - (1 / 2) ^ 20) / (10 - J) ≤ kern J (a - 22) := by
  have h1 : Real.exp (-(5 * J)) ≤ Real.exp (-(J * (a - 22))) :=
    Real.exp_le_exp.2 (by nlinarith [ha.2])
  have h2 := exp_neg_le_half_pow 20 (x := 10 * (a - 22)) (by push_cast; linarith [ha.1])
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem inf4_le (h0 : 0 ≤ J) (hJ : J < 10) {s e : ℝ} {a : ℝ} (ha : 24 ≤ a) (hs : s22 J ≤ s)
    (he : Real.exp (-(J * (a - 22))) ≤ e) :
    inf4 J a ≤ (1 / 2) ^ 20 + s * J * (e / (10 - J)) := by
  have h2 := exp_neg_le_half_pow 20 (x := 10 * (a - 22)) (by push_cast; linarith)
  have h3 : i22 J * Real.exp (-(10 * (a - 22))) ≤ (1 / 2) ^ 20 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le (i22_le_one h0 hJ)).trans h2
  have h4 : kern J (a - 22) ≤ e / (10 - J) :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(10 * (a - 22)))]) (by linarith)
  have h5 : s22 J * J * kern J (a - 22) ≤ s * J * (e / (10 - J)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hs h0) h4 (kern_nonneg hJ (by linarith))
      (mul_nonneg ((s22_pos h0 hJ).le.trans hs) h0)
  rw [inf4]; linarith

theorem lt_pressure_one : (1 / 10000 : ℝ) < pressure (1 / 10000) := by
  refine lt_pressure (c := 0.79 * (1 / 10000) * 0.09) (by norm_num) fun a ha => ?_
  have hs : (0.79 : ℝ) ≤ s22 (1 / 10000) := by
    have h1 : s21 (1 / 10000) * Real.exp (-(1 / 10000)) = Real.exp (-(2021 / 10000)) := by
      rw [s21, s20, ← Real.exp_add, ← Real.exp_add]; norm_num
    have h2 := one_sub_le_exp (2021 / 10000)
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10)
      (r20_nonneg (J := 1 / 10000) (by norm_num) (by norm_num)))
      (kern_nonneg (J := 1 / 10000) (by norm_num) zero_le_one)
    rw [s22, h1]; linarith
  have hk := kern_ge (J := 1 / 10000) (by norm_num) (by norm_num) ha (one_sub_le_exp _)
  refine le_trans ?_ (inf4_ge (J := 1 / 10000) (k := 0.09) (by norm_num) (by norm_num)
    (le_trans (by norm_num) hk))
  linarith

theorem pressure_two_lt : pressure (1 / 400) < (1 / 400 : ℝ) := by
  have hs : s22 (1 / 400) ≤ 0.0813 := by
    have h1 := s22_add_r22 (J := 1 / 400) (by norm_num) (by norm_num)
    have h2 := r22_nonneg (J := 1 / 400) (by norm_num) (by norm_num)
    have h3 := s20_add_r20 (J := 1 / 400) (by norm_num) (by norm_num)
    have h4 : 1 - 20 / 400 ≤ s20 (1 / 400) := by
      have := one_sub_le_exp (1 / 400 * 20); rw [s20]; linarith
    have h5 : s21 (1 / 400) ≤ (1 / 2) ^ 5 := by
      rw [s21, s20, ← Real.exp_add]
      have := exp_neg_le_half_pow 5 (x := 1 / 400 * 20 + 2000 * (1 / 400)) (by norm_num)
      convert this using 2; ring
    norm_num at h4 h5 ⊢
    linarith
  refine pressure_lt (c := (1 / 2) ^ 20 + 0.0813 * (1 / 400) * (1 / (10 - 1 / 400))) (by norm_num)
    fun a ha => ?_
  exact inf4_le (by norm_num) (by norm_num) ha.1 hs (Real.exp_le_one_iff.2 (by linarith [ha.1]))

theorem lt_pressure_three : (1 / 5 : ℝ) < pressure (1 / 5) := by
  refine lt_pressure (c := 0.74 * (1 / 5) * 0.036) (by norm_num) fun a ha => ?_
  have hr : (0.93 : ℝ) ≤ r20 (1 / 5) := by
    have h1 := exp_neg_le_half_pow 4 (x := 1 / 5 * 20) (by norm_num)
    have h2 := Real.exp_pos (-(10 * 20))
    have h3 : kern (1 / 5) 20 ≤ (1 / 2) ^ 4 / (10 - 1 / 5) :=
      div_le_div_of_nonneg_right ((sub_le_self _ h2.le).trans h1) (by norm_num)
    rw [r20, s20]; norm_num at h1 h3 ⊢; linarith
  have hk1 : (0.0815 : ℝ) ≤ kern (1 / 5) 1 := by
    have h1 := one_sub_le_exp (1 / 5 * 1)
    have h2 := exp_neg_le_half_pow 10 (x := 10 * 1) (by norm_num)
    have h3 : (1 - 1 / 5 * 1 - (1 / 2) ^ 10) / (10 - 1 / 5) ≤ kern (1 / 5) 1 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    exact le_trans (by norm_num) h3
  have hs : (0.74 : ℝ) ≤ s22 (1 / 5) := by
    have h1 := mul_pos (s21_pos (J := 1 / 5)) (Real.exp_pos (-(1 / 5)))
    have h2 := mul_le_mul hr hk1 (by norm_num) (by linarith)
    rw [s22]; norm_num at h1 h2 ⊢; linarith
  have he : (0.36 : ℝ) ≤ Real.exp (-(5 * (1 / 5))) := by
    have := Real.exp_neg_one_gt_d9; norm_num at this ⊢; linarith
  have hk := kern_ge (J := 1 / 5) (by norm_num) (by norm_num) ha he
  refine le_trans ?_ (inf4_ge (J := 1 / 5) (k := 0.036) (by norm_num) (by norm_num)
    (le_trans (by norm_num) hk))
  linarith

theorem pressure_four_lt : pressure 8 < 8 := by
  have hs : s22 8 ≤ 1 := by
    have h1 := s22_add_r22 (J := 8) (by norm_num) (by norm_num)
    have h2 := r22_nonneg (J := 8) (by norm_num) (by norm_num)
    have h3 := s20_add_r20 (J := 8) (by norm_num) (by norm_num)
    have h4 := s21_le (J := 8) (by norm_num)
    linarith
  refine pressure_lt (c := (1 / 2) ^ 20 + 1 * 8 * ((1 / 2) ^ 16 / (10 - 8))) (by norm_num) fun a ha => ?_
  exact inf4_le (by norm_num) (by norm_num) ha.1 hs
    (exp_neg_le_half_pow 16 (by push_cast; linarith [ha.1]))

/-! ### Three equilibria -/

theorem exists_three : ∃ J₁ J₂ J₃ : ℝ, 0 < J₁ ∧ J₁ < J₂ ∧ J₂ < J₃ ∧ J₃ < 10 ∧
    pressure J₁ = J₁ ∧ pressure J₂ = J₂ ∧ pressure J₃ = J₃ := by
  have hc : ∀ a b : ℝ, b < 10 → ContinuousOn (fun J => pressure J - J) (Icc a b) := fun a b hb =>
    (pressure_continuousOn.mono fun x (hx : x ∈ Icc a b) => lt_of_le_of_lt hx.2 hb).sub continuousOn_id
  have h1 := lt_pressure_one
  have h2 := pressure_two_lt
  have h3 := lt_pressure_three
  have h4 := pressure_four_lt
  obtain ⟨J₁, hJ₁, e₁⟩ := intermediate_value_Ioo' (by norm_num) (hc (1 / 10000) (1 / 400) (by norm_num))
    (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨J₂, hJ₂, e₂⟩ := intermediate_value_Ioo (by norm_num) (hc (1 / 400) (1 / 5) (by norm_num))
    (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨J₃, hJ₃, e₃⟩ := intermediate_value_Ioo' (by norm_num) (hc (1 / 5) 8 (by norm_num))
    (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
  exact ⟨J₁, J₂, J₃, lt_trans (by norm_num) hJ₁.1, hJ₁.2.trans hJ₂.1, hJ₂.2.trans hJ₃.1,
    hJ₃.2.trans (by norm_num), sub_eq_zero.1 e₁, sub_eq_zero.1 e₂, sub_eq_zero.1 e₃⟩

theorem threeEndemic {B : ℝ} (hB : 0 < B) : (rates B).ThreeEndemic := by
  obtain ⟨J₁, J₂, J₃, h0, h12, h23, h3, e₁, e₂, e₃⟩ := exists_three
  refine ⟨_, _, _, _, _, _, _, _, _, isEndemic_of_pressure hB h0 (by linarith) e₁,
    isEndemic_of_pressure hB (by linarith) (by linarith) e₂,
    isEndemic_of_pressure hB (by linarith) h3 e₃, fun a _ => ?_⟩
  have hs := suscept_pos a
  rw [force_eq hB, force_eq hB, force_eq hB, e₁, e₂, e₃]
  exact ⟨mul_pos hs h0, mul_lt_mul_of_pos_left h12 hs, mul_lt_mul_of_pos_left h23 hs⟩

end SIRS.AgeStructure
