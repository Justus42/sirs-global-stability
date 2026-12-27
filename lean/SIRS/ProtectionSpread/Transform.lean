module

public import SIRS.ProtectionSpread.Sequence

@[expose] public section

/-!
# Fourier coefficients of kernels

`tr ω f n` is `∫ a in Ioi 0, f a * exp (-n * ω * a * I)`. Convolution with `f` multiplies the coefficients of a function by it.
-/

open Set Filter Topology MeasureTheory
open scoped lp ENNReal

namespace SIRS.ProtectionSpread

/-- The transform of a kernel at the frequency `n * ω`. -/
noncomputable def tr (ω : ℝ) (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ a in Ioi (0 : ℝ), f a * Complex.exp ((-(n * (ω * a)) : ℝ) * Complex.I)

variable {ω : ℝ} {f g : ℝ → ℂ}

lemma tr_integrable (hf : IntegrableOn f (Ioi 0)) (n : ℤ) :
    IntegrableOn (fun a : ℝ => f a * Complex.exp ((-(n * (ω * a)) : ℝ) * Complex.I)) (Ioi 0) :=
  hf.mul_bdd (c := 1) (by fun_prop) (.of_forall fun a => (Complex.norm_exp_ofReal_mul_I _).le)

lemma tr_add (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (n : ℤ) :
    tr ω (fun a => f a + g a) n = tr ω f n + tr ω g n := by
  simp only [tr, add_mul]
  exact integral_add (tr_integrable hf n) (tr_integrable hg n)

lemma tr_const_mul (c : ℂ) (n : ℤ) : tr ω (fun a => c * f a) n = c * tr ω f n := by
  simp only [tr, mul_assoc]
  exact integral_const_mul _ _

lemma tr_zero (f : ℝ → ℂ) : tr ω f 0 = ∫ a in Ioi 0, f a := by simp [tr]

lemma tr_conj (f : ℝ → ℂ) (n : ℤ) : tr ω (fun a => (starRingEnd ℂ) (f a)) n = (starRingEnd ℂ) (tr ω f (-n)) := by
  simp only [tr]
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [map_mul]
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

lemma tr_ofReal_conj (f : ℝ → ℝ) (n : ℤ) : (starRingEnd ℂ) (tr ω (fun a => (f a : ℂ)) (-n)) = tr ω (fun a => (f a : ℂ)) n := by
  rw [← tr_conj]; simp only [Complex.conj_ofReal]

lemma norm_tr_le (f : ℝ → ℂ) (n : ℤ) : ‖tr ω f n‖ ≤ ∫ a in Ioi 0, ‖f a‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Riemann-Lebesgue. -/
lemma tr_tendsto (hω : 0 < ω) (f : ℝ → ℂ) : Tendsto (tr ω f) cofinite (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact (indicator (Ioi 0) f)
  have h2 : Tendsto (fun n : ℤ => (n : ℝ) * (ω / (2 * Real.pi))) cofinite (cocompact ℝ) := by
    have h3 : Tendsto (fun n : ℤ => (n : ℝ)) cofinite (cocompact ℝ) := Int.tendsto_coe_cofinite
    have hc : ω / (2 * Real.pi) ≠ 0 := by have := Real.pi_pos; positivity
    exact (Homeomorph.mulRight₀ _ hc).isClosedEmbedding.tendsto_cocompact.comp h3
  refine (h.comp h2).congr fun n => ?_
  simp only [Function.comp_apply, tr]
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [indicator]
  split_ifs
  · rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 3
    have := Real.pi_ne_zero
    push_cast; field_simp
  · simp

/-- Convolution with a kernel multiplies the coefficients. -/
lemma ev_mulOp (hf : IntegrableOn f (Ioi 0)) {C : ℝ} (hC : ∀ n, ‖tr ω f n‖ ≤ C) (x : W) (t : ℝ) :
    ev ω t (mulOp (tr ω f) hC x) = ∫ a in Ioi 0, f a * ev ω (t - a) x := by
  have h1 : ∀ n : ℤ, IntegrableOn (fun a : ℝ => f a * (x n * Complex.exp ((n * (ω * (t - a)) : ℝ) * Complex.I))) (Ioi 0) := fun n =>
    hf.mul_bdd (c := ‖x n‖) (by fun_prop) (.of_forall fun a => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
  have h2 : Summable fun n : ℤ => ∫ a in Ioi 0, ‖f a * (x n * Complex.exp ((n * (ω * (t - a)) : ℝ) * Complex.I))‖ := by
    refine (x.summable_norm.mul_left (∫ a in Ioi 0, ‖f a‖)).congr fun n => ?_
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h3 := hasSum_integral_of_summable_integral_norm h1 h2
  rw [ev_apply]
  refine Eq.trans (tsum_congr fun n => ?_) (h3.tsum_eq.trans (integral_congr_ae (.of_forall fun a => ?_)))
  · rw [mulOp_apply, tr, mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only
    have : ((n * (ω * (t - a)) : ℝ) : ℂ) * Complex.I = (-(n * (ω * a)) : ℝ) * Complex.I + (n * (ω * t) : ℝ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add]; ring
  · simp only [tsum_mul_left]; rfl

/-! ## Blocks -/

/-- The constant function `1` on an interval of length `h` that starts at `s`. -/
noncomputable def block (s h : ℝ) : ℝ → ℂ := indicator (Ico s (s + h)) 1

lemma block_measurable (s h : ℝ) : Measurable (block s h) := measurable_one.indicator measurableSet_Ico

lemma norm_block_le (s h a : ℝ) : ‖block s h a‖ ≤ 1 := by
  unfold block indicator; split_ifs <;> simp

lemma block_integrable (s h : ℝ) : IntegrableOn (block s h) (Ioi 0) := by
  refine Integrable.integrableOn ?_
  rw [block, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp) (by simp)

lemma tr_block {s h : ℝ} (hs : 0 ≤ s) (n : ℤ) :
    tr ω (block s h) n = Complex.exp ((-(n * (ω * s)) : ℝ) * Complex.I) * tr ω (block 0 h) n := by
  have key : ∀ s : ℝ, 0 ≤ s → tr ω (block s h) n = ∫ a, indicator (Ico s (s + h)) (fun a : ℝ => Complex.exp ((-(n * (ω * a)) : ℝ) * Complex.I)) a := by
    intro s hs
    rw [tr, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    by_cases h1 : a ∈ Ico s (s + h)
    · have h2 : a ∈ Ioi (0 : ℝ) := lt_of_le_of_ne (hs.trans h1.1) (Ne.symm ha)
      simp [block, h1, h2]
    · by_cases h2 : a ∈ Ioi (0 : ℝ) <;> simp [block, h1, h2]
  rw [key s hs, key 0 le_rfl, ← integral_const_mul, ← integral_add_right_eq_self _ s]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [indicator, mem_Ico]
  have h1 : (s ≤ a + s ∧ a + s < s + h) ↔ (0 ≤ a ∧ a < 0 + h) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [h1]
  split_ifs
  · rw [← Complex.exp_add]; push_cast; ring_nf
  · simp

lemma tr_block_zero {h : ℝ} (hh : 0 < h) : tr ω (block 0 h) 0 = h := by
  rw [tr_zero, ← integral_indicator measurableSet_Ioi]
  have : ∫ a, indicator (Ioi (0 : ℝ)) (block 0 h) a = ∫ a, indicator (Ico (0 : ℝ) h) (fun _ => (1 : ℂ)) a := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    by_cases h1 : a ∈ Ico 0 h
    · have h2 : a ∈ Ioi (0 : ℝ) := lt_of_le_of_ne h1.1 (Ne.symm ha)
      simp only [block, zero_add, indicator_of_mem h1, indicator_of_mem h2]; rfl
    · by_cases h2 : a ∈ Ioi (0 : ℝ) <;> simp [block, h1, h2]
  rw [this, integral_indicator measurableSet_Ico]
  simp [hh.le]

lemma tr_block_ne {h : ℝ} (hω : 0 < ω) (hh : 0 < h) {n : ℤ} (hn : n ≠ 0) :
    tr ω (block 0 h) n = (1 - Complex.exp ((-(n * (ω * h)) : ℝ) * Complex.I)) / (n * ω * Complex.I) := by
  have hc : (-(n * ω * Complex.I) : ℂ) ≠ 0 := by
    have : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp [*]
  have h1 : tr ω (block 0 h) n = ∫ a in (0 : ℝ)..h, Complex.exp (-(n * ω * Complex.I) * a) := by
    rw [intervalIntegral.integral_of_le hh.le, ← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico, tr,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    by_cases h1 : a ∈ Ico 0 h
    · have h2 : a ∈ Ioi (0 : ℝ) := lt_of_le_of_ne h1.1 (Ne.symm ha)
      rw [indicator_of_mem h1, indicator_of_mem h2, block, zero_add, indicator_of_mem h1, Pi.one_apply, one_mul]
      push_cast; ring_nf
    · by_cases h2 : a ∈ Ioi (0 : ℝ) <;> simp [block, h1, h2]
  rw [h1, integral_exp_mul_complex hc]
  have : (-(n * ω * Complex.I) * h : ℂ) = (-(n * (ω * h)) : ℝ) * Complex.I := by push_cast; ring
  rw [this]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [div_neg, ← neg_div, neg_sub]

end SIRS.ProtectionSpread
