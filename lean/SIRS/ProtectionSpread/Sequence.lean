module

public import Mathlib

@[expose] public section

/-!
# Absolutely summable Fourier coefficients

`W` is the space of absolutely summable families `x : ℤ → ℂ`. Such a family stands for the function
`t ↦ ∑ n, x n * exp (n * ω * t * I)`, called `ev ω t x`. Convolution of functions with a kernel is multiplication of the
coefficients (`mulOp`), and the product of two functions is `conv`.
-/

open Set Filter Topology MeasureTheory
open scoped lp ENNReal

namespace SIRS.ProtectionSpread

/-- Absolutely summable families of complex numbers, indexed by the integers. -/
abbrev W := lp (fun _ : ℤ => ℂ) 1

lemma W.summable_norm (x : W) : Summable fun n => ‖x n‖ := by
  simpa using (lp.memℓp x).summable (by simp)

lemma W.norm_eq (x : W) : ‖x‖ = ∑' n, ‖x n‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp

lemma W.norm_apply_le (x : W) (n : ℤ) : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm one_ne_zero x n

/-- The family with the single value `1` at `n`. -/
noncomputable def e (n : ℤ) : W := lp.single 1 n (1 : ℂ)

lemma e_apply (n k : ℤ) : e n k = if k = n then 1 else 0 := by
  rw [e, lp.single_apply, Pi.single_apply]

lemma norm_e (n : ℤ) : ‖e n‖ = 1 := by rw [e, lp.norm_single one_pos, norm_one]

lemma W.ext_clm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {f g : W →L[ℂ] B} (h : ∀ n, f (e n) = g (e n)) : f = g := by
  refine lp.ext_continuousLinearMap ENNReal.one_ne_top fun n => ?_
  ext
  exact h n

section Gen

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

lemma gen_summable (T : ℤ → B) {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) (x : W) : Summable fun n => x n • T n := by
  refine Summable.of_norm_bounded (x.summable_norm.mul_right C) fun n => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hT n) (norm_nonneg _)

/-- The continuous linear map with given bounded values at the `e n`. -/
noncomputable def gen (T : ℤ → B) {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) : W →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n, x n • T n
      map_add' := fun x y => by
        rw [← (gen_summable T hT x).tsum_add (gen_summable T hT y)]
        exact tsum_congr fun n => add_smul _ _ _
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← tsum_const_smul'']
        exact tsum_congr fun n => mul_smul _ _ _ }
    C fun x => by
      refine (tsum_of_norm_bounded (x.summable_norm.mul_left C).hasSum fun n => ?_).trans (by rw [tsum_mul_left, W.norm_eq])
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _)

lemma gen_apply (T : ℤ → B) {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) (x : W) : gen T hT x = ∑' n, x n • T n := rfl

lemma gen_e (T : ℤ → B) {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) (n : ℤ) : gen T hT (e n) = T n := by
  rw [gen_apply, tsum_eq_single n fun k hk => by rw [e_apply, ite_eq_right hk, zero_smul], e_apply, ite_eq_left rfl, one_smul]

end Gen

/-! ## Multiplication of coefficients -/

/-- Multiplication of the coefficients by a bounded family. -/
noncomputable def mulOp (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) : W →L[ℂ] W :=
  gen (fun n => m n • e n) (C := C) fun n => by rw [norm_smul, norm_e, mul_one]; exact hm n

lemma mulOp_e (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) (n : ℤ) : mulOp m hm (e n) = m n • e n := gen_e _ _ n

lemma mulOp_apply (m : ℤ → ℂ) {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) (x : W) (n : ℤ) : mulOp m hm x n = m n * x n := by
  have : (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 n).comp (mulOp m hm) = m n • lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 n := by
    refine W.ext_clm fun k => ?_
    change mulOp m hm (e k) n = m n * e k n
    rw [mulOp_e]
    change m k * e k n = m n * e k n
    rw [e_apply]
    split_ifs with h
    · rw [h]
    · simp
  exact congrArg (fun f => f x) this

/-! ## Evaluation -/

/-- The value at time `t` of the function with the coefficients `x`. -/
noncomputable def ev (ω t : ℝ) : W →L[ℂ] ℂ :=
  gen (fun n => Complex.exp ((n * (ω * t) : ℝ) * Complex.I)) (C := 1) fun _ => (Complex.norm_exp_ofReal_mul_I _).le

lemma ev_e (ω t : ℝ) (n : ℤ) : ev ω t (e n) = Complex.exp ((n * (ω * t) : ℝ) * Complex.I) := gen_e _ _ n

lemma ev_apply (ω t : ℝ) (x : W) : ev ω t x = ∑' n, x n * Complex.exp ((n * (ω * t) : ℝ) * Complex.I) := rfl

lemma norm_ev_le (ω t : ℝ) (x : W) : ‖ev ω t x‖ ≤ ‖x‖ := by
  rw [ev_apply, W.norm_eq]
  refine tsum_of_norm_bounded x.summable_norm.hasSum fun n => ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma ev_continuous (ω : ℝ) (x : W) : Continuous fun t => ev ω t x := by
  simp_rw [ev_apply]
  refine continuous_tsum (fun n => by fun_prop) x.summable_norm fun n t => ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma ev_periodic {ω : ℝ} (hω : 0 < ω) (x : W) (t : ℝ) : ev ω (t + 2 * Real.pi / ω) x = ev ω t x := by
  simp_rw [ev_apply]
  refine tsum_congr fun n => ?_
  have : ((n * (ω * (t + 2 * Real.pi / ω)) : ℝ) : ℂ) * Complex.I = (n * (ω * t) : ℝ) * Complex.I + n * (2 * Real.pi * Complex.I) := by
    rw [mul_add, mul_div_cancel₀ _ hω.ne']; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## Products -/

/-- Multiplication of the function by `exp (k * ω * t * I)`. -/
noncomputable def shift (k : ℤ) : W →L[ℂ] W := gen (fun n => e (n + k)) (C := 1) fun _ => (norm_e _).le

lemma shift_e (k n : ℤ) : shift k (e n) = e (n + k) := gen_e _ _ n

lemma shift_apply (k : ℤ) (x : W) (n : ℤ) : shift k x n = x (n - k) := by
  have : (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 n).comp (shift k) = lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 (n - k) := by
    refine W.ext_clm fun j => ?_
    change shift k (e j) n = e j (n - k)
    rw [shift_e, e_apply, e_apply]
    simp only [sub_eq_iff_eq_add]
  exact congrArg (fun f => f x) this

lemma norm_shift_le (k : ℤ) : ‖shift k‖ ≤ 1 := by
  unfold shift gen; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The coefficients of the product of two functions. -/
noncomputable def conv : W →L[ℂ] W →L[ℂ] W := gen shift norm_shift_le

lemma conv_e (n : ℤ) : conv (e n) = shift n := gen_e _ _ n

lemma ev_conv (ω t : ℝ) (x y : W) : ev ω t (conv x y) = ev ω t x * ev ω t y := by
  have h1 : ∀ n, (ev ω t).comp (shift n) = Complex.exp ((n * (ω * t) : ℝ) * Complex.I) • ev ω t := fun n => by
    refine W.ext_clm fun k => ?_
    change ev ω t (shift n (e k)) = Complex.exp ((n * (ω * t) : ℝ) * Complex.I) * ev ω t (e k)
    rw [shift_e, ev_e, ev_e, ← Complex.exp_add]
    push_cast; ring_nf
  have h2 : (ev ω t).comp (conv.flip y) = ev ω t y • ev ω t := by
    refine W.ext_clm fun n => ?_
    change ev ω t (conv (e n) y) = ev ω t y * ev ω t (e n)
    rw [conv_e, ev_e, mul_comm]
    exact congrArg (fun f => f y) (h1 n)
  have := congrArg (fun f => f x) h2
  exact this.trans (mul_comm _ _)

lemma conv_apply (x y : W) (n : ℤ) : conv x y n = ∑' k, x k * y (n - k) := by
  have h := (gen_summable shift norm_shift_le x).hasSum
  have h2 := h.mapL ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 n).comp ((ContinuousLinearMap.apply ℂ W) y))
  have h3 := h2.tsum_eq
  refine h3.symm.trans (tsum_congr fun k => ?_)
  change (x k • shift k y) n = _
  change x k * shift k y n = _
  rw [shift_apply]

/-! ## Conjugation -/

/-- The coefficients of the complex conjugate function. -/
noncomputable def bar (x : W) : W := ⟨fun n => (starRingEnd ℂ) (x (-n)), by
  refine memℓp_gen ?_
  have := (Equiv.neg ℤ).summable_iff.2 x.summable_norm
  simpa [Function.comp_def] using this⟩

lemma bar_apply (x : W) (n : ℤ) : bar x n = (starRingEnd ℂ) (x (-n)) := rfl

lemma norm_bar (x : W) : ‖bar x‖ = ‖x‖ := by
  rw [W.norm_eq, W.norm_eq, ← (Equiv.neg ℤ).tsum_eq]
  simp [bar_apply]

lemma bar_conv (x y : W) : bar (conv x y) = conv (bar x) (bar y) := by
  ext n
  rw [bar_apply, conv_apply, conv_apply, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, map_mul, bar_apply]
  congr 3
  ring

lemma bar_add (x y : W) : bar (x + y) = bar x + bar y := by
  ext n; exact map_add (starRingEnd ℂ) (x (-n)) (y (-n))

lemma bar_smul (c : ℂ) (x : W) : bar (c • x) = (starRingEnd ℂ) c • bar x := by
  ext n; exact map_mul (starRingEnd ℂ) c (x (-n))

lemma bar_mulOp {m m' : ℤ → ℂ} {C C' : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) (hm' : ∀ n, ‖m' n‖ ≤ C')
    (h : ∀ n, (starRingEnd ℂ) (m (-n)) = m' n) (x : W) : bar (mulOp m hm x) = mulOp m' hm' (bar x) := by
  ext n; rw [bar_apply, mulOp_apply, mulOp_apply, map_mul, h, bar_apply]

lemma ev_bar (ω t : ℝ) (x : W) : ev ω t (bar x) = (starRingEnd ℂ) (ev ω t x) := by
  rw [ev_apply, ev_apply, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [Equiv.neg_apply, bar_apply, neg_neg, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

/-- A family that is its own conjugate stands for a real function. -/
lemma ev_real {x : W} (h : bar x = x) (ω t : ℝ) : ((ev ω t x).re : ℂ) = ev ω t x := by
  rw [← Complex.conj_eq_iff_re, ← ev_bar, h]

end SIRS.ProtectionSpread
