module

public import SIRS.AgeStructure.Statement

@[expose] public section

/-!
# One cohort under a constant infection pressure

`sus J`, `inf J`, `imm J` are the shares of the susceptible, infected and immune people of each age for the
rates of the example, if the force of infection at age `a` is `J` times the susceptibility. They are given
by formulas on the four ranges of age that end at 20, 21, 22 and 27.
-/

open Set Filter Topology

namespace SIRS.AgeStructure

/-- Four functions, one for each range of age. -/
noncomputable def glue (f₁ f₂ f₃ f₄ : ℝ → ℝ) (a : ℝ) : ℝ :=
  if a < 20 then f₁ a else if a < 21 then f₂ a else if a < 22 then f₃ a else f₄ a

section glue

variable {f₁ f₂ f₃ f₄ : ℝ → ℝ}

theorem glue_one {a : ℝ} (h : a < 20) : glue f₁ f₂ f₃ f₄ a = f₁ a := by simp [glue, h]

theorem glue_two {a : ℝ} (h : 20 ≤ a) (h' : a < 21) : glue f₁ f₂ f₃ f₄ a = f₂ a := by
  simp [glue, h.not_gt, h']

theorem glue_three {a : ℝ} (h : 21 ≤ a) (h' : a < 22) : glue f₁ f₂ f₃ f₄ a = f₃ a := by
  simp [glue, h.not_gt, h', show ¬ a < 20 by linarith]

theorem glue_four {a : ℝ} (h : 22 ≤ a) : glue f₁ f₂ f₃ f₄ a = f₄ a := by
  simp [glue, h.not_gt, show ¬ a < 20 by linarith, show ¬ a < 21 by linarith]

theorem glue_deriv_one {a v : ℝ} (h : a < 20) (hf : HasDerivAt f₁ v a) :
    HasDerivAt (glue f₁ f₂ f₃ f₄) v a :=
  hf.congr_of_eventuallyEq (mem_of_superset (Iio_mem_nhds h) fun _ hx => glue_one hx)

theorem glue_deriv_two {a v : ℝ} (h : 20 < a) (h' : a < 21) (hf : HasDerivAt f₂ v a) :
    HasDerivAt (glue f₁ f₂ f₃ f₄) v a :=
  hf.congr_of_eventuallyEq (mem_of_superset (Ioo_mem_nhds h h') fun _ hx => glue_two hx.1.le hx.2)

theorem glue_deriv_three {a v : ℝ} (h : 21 < a) (h' : a < 22) (hf : HasDerivAt f₃ v a) :
    HasDerivAt (glue f₁ f₂ f₃ f₄) v a :=
  hf.congr_of_eventuallyEq (mem_of_superset (Ioo_mem_nhds h h') fun _ hx => glue_three hx.1.le hx.2)

theorem glue_deriv_four {a v : ℝ} (h : 22 < a) (hf : HasDerivAt f₄ v a) :
    HasDerivAt (glue f₁ f₂ f₃ f₄) v a :=
  hf.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds h) fun _ hx => glue_four (le_of_lt hx))

theorem continuous_ite_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ)
    (h : f c = g c) : Continuous fun a => if a < c then f a else g a := by
  have := hg.if_le hf continuous_const continuous_id (fun a (ha : c = a) => by rw [← ha, h])
  refine this.congr fun a => ?_
  by_cases hc : a < c
  · simp [hc, hc.not_ge]
  · simp [hc, not_lt.1 hc]

theorem glue_continuous (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    (h₄ : Continuous f₄) (h20 : f₁ 20 = f₂ 20) (h21 : f₂ 21 = f₃ 21) (h22 : f₃ 22 = f₄ 22) :
    Continuous (glue f₁ f₂ f₃ f₄) := by
  have c3 := continuous_ite_lt h₃ h₄ 22 h22
  have c2 := continuous_ite_lt h₂ c3 21 (by norm_num [h21])
  exact continuous_ite_lt h₁ c2 20 (by norm_num [h20])

end glue

/-- `kern J x` is the solution of `k' = exp (-(J * x)) - 10 * k`, `k 0 = 0`, for `J ≠ 10`. -/
noncomputable def kern (J x : ℝ) : ℝ := (Real.exp (-(J * x)) - Real.exp (-(10 * x))) / (10 - J)

theorem kern_mul {J : ℝ} (hJ : J < 10) (x : ℝ) :
    (10 - J) * kern J x = Real.exp (-(J * x)) - Real.exp (-(10 * x)) := by
  have : 10 - J ≠ 0 := by linarith
  rw [kern]; field_simp

theorem kern_zero (J : ℝ) : kern J 0 = 0 := by simp [kern]

theorem kern_nonneg {J x : ℝ} (hJ : J < 10) (hx : 0 ≤ x) : 0 ≤ kern J x := by
  refine div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 ?_)) (by linarith)
  nlinarith

theorem exp_deriv (c b a : ℝ) :
    HasDerivAt (fun a => Real.exp (-(c * (a - b)))) (-c * Real.exp (-(c * (a - b)))) a := by
  have h : HasDerivAt (fun a : ℝ => -(c * (a - b))) (-(c * 1)) a :=
    (((hasDerivAt_id a).sub_const b).const_mul c).neg
  convert h.exp using 1; ring

theorem kern_deriv {J : ℝ} (hJ : J < 10) (b a : ℝ) :
    HasDerivAt (fun a => kern J (a - b)) (Real.exp (-(J * (a - b))) - 10 * kern J (a - b)) a := by
  have h : HasDerivAt (fun a => kern J (a - b)) _ a :=
    ((exp_deriv J b a).sub (exp_deriv 10 b a)).div_const (10 - J)
  convert h using 1
  have : 10 - J ≠ 0 := by linarith
  rw [kern]; field_simp; ring

theorem kern_continuous (J b : ℝ) : Continuous fun a => kern J (a - b) := by
  unfold kern; fun_prop

/-- The infected and susceptible after a time `x` without loss of immunity are at most everybody. -/
theorem exp_add_kern_le {J : ℝ} (hJ0 : 0 ≤ J) (hJ : J < 10) (x : ℝ) :
    Real.exp (-(J * x)) + J * kern J x ≤ 1 := by
  have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-(10 * x)))
    (show 0 ≤ 1 - J / 10 by linarith) (show 0 ≤ J / 10 by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  rw [show J / 10 * -(10 * x) = -(J * x) by ring] at hc
  have h10 : (0 : ℝ) < 10 - J := by linarith
  have := kern_mul hJ x
  have key : (10 - J) * (Real.exp (-(J * x)) + J * kern J x) ≤ (10 - J) * 1 := by
    have : (10 - J) * (Real.exp (-(J * x)) + J * kern J x)
        = 10 * Real.exp (-(J * x)) - J * Real.exp (-(10 * x)) := by linear_combination J * this
    rw [this]; linarith
  exact le_of_mul_le_mul_left key h10

/-! ### The values at ages 20, 21 and 22 -/

noncomputable def s20 (J : ℝ) : ℝ := Real.exp (-(J * 20))
noncomputable def r20 (J : ℝ) : ℝ := 1 - s20 J - J * kern J 20
noncomputable def s21 (J : ℝ) : ℝ := s20 J * Real.exp (-(2000 * J))
noncomputable def s22 (J : ℝ) : ℝ := s21 J * Real.exp (-J) + 10 * r20 J * kern J 1
noncomputable def r22 (J : ℝ) : ℝ := r20 J * Real.exp (-10)
noncomputable def i22 (J : ℝ) : ℝ := 1 - s22 J - r22 J

/-- The infected from age 22 on. -/
noncomputable def inf4 (J a : ℝ) : ℝ :=
  i22 J * Real.exp (-(10 * (a - 22))) + s22 J * J * kern J (a - 22)

/-- The share of the susceptible. -/
noncomputable def sus (J : ℝ) : ℝ → ℝ :=
  glue (fun a => Real.exp (-(J * (a - 0)))) (fun a => s20 J * Real.exp (-(2000 * J * (a - 20))))
    (fun a => s21 J * Real.exp (-(J * (a - 21))) + 10 * r20 J * kern J (a - 21))
    (fun a => s22 J * Real.exp (-(J * (a - 22))))

/-- The share of the immune. -/
noncomputable def imm (J : ℝ) : ℝ → ℝ :=
  glue (fun a => 1 - Real.exp (-(J * (a - 0))) - J * kern J (a - 0)) (fun _ => r20 J)
    (fun a => r20 J * Real.exp (-(10 * (a - 21))))
    (fun a => 1 - s22 J * Real.exp (-(J * (a - 22))) - inf4 J a)

/-- The share of the infected. -/
noncomputable def inf (J a : ℝ) : ℝ := 1 - sus J a - imm J a

variable {J : ℝ}

theorem inf_eq_inf4 {a : ℝ} (ha : 22 ≤ a) : inf J a = inf4 J a := by
  rw [inf, sus, imm, glue_four ha, glue_four ha]; ring

theorem sus_continuous (J : ℝ) : Continuous (sus J) := by
  have k := kern_continuous J
  refine glue_continuous (by fun_prop) (by fun_prop)
    (((by fun_prop : Continuous fun a => s21 J * Real.exp (-(J * (a - 21))))).add ((k 21).const_mul _))
    (by fun_prop) ?_ ?_ ?_
  · simp [s20]
  · norm_num [s21, kern_zero]
  · norm_num [s22]

theorem imm_continuous (J : ℝ) : Continuous (imm J) := by
  have k := kern_continuous J
  have k0 := k 0
  have k2 := k 22
  refine glue_continuous (by fun_prop) (by fun_prop) (by fun_prop) (by unfold inf4; fun_prop) ?_ ?_ ?_
  · simp [r20, s20]
  · simp
  · norm_num [inf4, kern_zero, i22, r22]

theorem inf_continuous (J : ℝ) : Continuous (inf J) :=
  (continuous_const.sub (sus_continuous J)).sub (imm_continuous J)

theorem sus_zero (J : ℝ) : sus J 0 = 1 := by
  rw [sus, glue_one (by norm_num)]; simp

theorem imm_zero (J : ℝ) : imm J 0 = 0 := by
  rw [imm, glue_one (by norm_num)]; simp [kern_zero]

/-! ### Signs -/

theorem s20_pos : 0 < s20 J := Real.exp_pos _

theorem r20_nonneg (h0 : 0 ≤ J) (hJ : J < 10) : 0 ≤ r20 J := by
  have := exp_add_kern_le h0 hJ 20
  rw [r20, s20]; linarith

theorem s20_add_r20 (h0 : 0 ≤ J) (hJ : J < 10) : s20 J + r20 J ≤ 1 := by
  have := mul_nonneg h0 (kern_nonneg hJ (show (0 : ℝ) ≤ 20 by norm_num))
  rw [r20]; linarith

theorem s21_pos : 0 < s21 J := mul_pos s20_pos (Real.exp_pos _)

theorem s21_le (h0 : 0 ≤ J) : s21 J ≤ s20 J :=
  mul_le_of_le_one_right s20_pos.le (Real.exp_le_one_iff.2 (by linarith))

theorem s22_pos (h0 : 0 ≤ J) (hJ : J < 10) : 0 < s22 J := by
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (r20_nonneg h0 hJ))
    (kern_nonneg hJ zero_le_one)
  have := mul_pos (s21_pos (J := J)) (Real.exp_pos (-J))
  rw [s22]; linarith

/-- Between 21 and 22 the susceptible and the immune together do not become more. -/
theorem stage3_le (h0 : 0 ≤ J) (hJ : J < 10) {x : ℝ} (hx : 0 ≤ x) :
    s21 J * Real.exp (-(J * x)) + 10 * r20 J * kern J x + r20 J * Real.exp (-(10 * x))
      ≤ s21 J + r20 J := by
  have h1 := exp_add_kern_le h0 hJ x
  have h2 := kern_mul hJ x
  have h3 : Real.exp (-(J * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h4 : s21 J * Real.exp (-(J * x)) ≤ s21 J := mul_le_of_le_one_right s21_pos.le h3
  have h5 : r20 J * (Real.exp (-(J * x)) + J * kern J x) ≤ r20 J :=
    mul_le_of_le_one_right (r20_nonneg h0 hJ) h1
  have h6 : 10 * r20 J * kern J x + r20 J * Real.exp (-(10 * x))
      = r20 J * (Real.exp (-(J * x)) + J * kern J x) := by linear_combination r20 J * h2
  linarith

theorem s22_add_r22 (h0 : 0 ≤ J) (hJ : J < 10) : s22 J + r22 J ≤ s21 J + r20 J := by
  have := stage3_le h0 hJ (zero_le_one)
  simpa [s22, r22] using this

theorem i22_nonneg (h0 : 0 ≤ J) (hJ : J < 10) : 0 ≤ i22 J := by
  have := s22_add_r22 h0 hJ
  have := s20_add_r20 h0 hJ
  have := s21_le h0
  rw [i22]; linarith

theorem r22_nonneg (h0 : 0 ≤ J) (hJ : J < 10) : 0 ≤ r22 J :=
  mul_nonneg (r20_nonneg h0 hJ) (Real.exp_pos _).le

theorem inf4_nonneg (h0 : 0 ≤ J) (hJ : J < 10) {a : ℝ} (ha : 22 ≤ a) : 0 ≤ inf4 J a :=
  add_nonneg (mul_nonneg (i22_nonneg h0 hJ) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (s22_pos h0 hJ).le h0) (kern_nonneg hJ (by linarith)))

theorem sus_nonneg (h0 : 0 ≤ J) (hJ : J < 10) (a : ℝ) : 0 ≤ sus J a := by
  rcases lt_or_ge a 20 with h | h
  · rw [sus, glue_one h]; positivity
  rcases lt_or_ge a 21 with h' | h'
  · rw [sus, glue_two h h']; exact (mul_pos s20_pos (Real.exp_pos _)).le
  rcases lt_or_ge a 22 with h'' | h''
  · rw [sus, glue_three h' h'']
    exact add_nonneg (mul_pos s21_pos (Real.exp_pos _)).le
      (mul_nonneg (mul_nonneg (by norm_num) (r20_nonneg h0 hJ)) (kern_nonneg hJ (by linarith)))
  · rw [sus, glue_four h'']; exact (mul_pos (s22_pos h0 hJ) (Real.exp_pos _)).le

theorem imm_nonneg (h0 : 0 ≤ J) (hJ : J < 10) (a : ℝ) : 0 ≤ imm J a := by
  rcases lt_or_ge a 20 with h | h
  · rw [imm, glue_one h]
    have := exp_add_kern_le h0 hJ (a - 0)
    linarith
  rcases lt_or_ge a 21 with h' | h'
  · rw [imm, glue_two h h']; exact r20_nonneg h0 hJ
  rcases lt_or_ge a 22 with h'' | h''
  · rw [imm, glue_three h' h'']; exact mul_nonneg (r20_nonneg h0 hJ) (Real.exp_pos _).le
  · rw [imm, glue_four h'', inf4]
    have hx : 0 ≤ a - 22 := by linarith
    have h1 := mul_le_mul_of_nonneg_left (exp_add_kern_le h0 hJ (a - 22)) (s22_pos h0 hJ).le
    have h2 : i22 J * Real.exp (-(10 * (a - 22))) ≤ i22 J :=
      mul_le_of_le_one_right (i22_nonneg h0 hJ) (Real.exp_le_one_iff.2 (by linarith))
    have h3 := r22_nonneg h0 hJ
    have h4 : i22 J = 1 - s22 J - r22 J := rfl
    linarith

theorem inf_nonneg (h0 : 0 ≤ J) (hJ : J < 10) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ inf J a := by
  rcases lt_or_ge a 20 with h | h
  · rw [inf, sus, imm, glue_one h, glue_one h]
    have := mul_nonneg h0 (kern_nonneg hJ (show 0 ≤ a - 0 by linarith))
    linarith
  rcases lt_or_ge a 21 with h' | h'
  · rw [inf, sus, imm, glue_two h h', glue_two h h']
    have h1 : s20 J * Real.exp (-(2000 * J * (a - 20))) ≤ s20 J :=
      mul_le_of_le_one_right s20_pos.le (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg (by linarith) (by linarith))))
    have := s20_add_r20 h0 hJ
    linarith
  rcases lt_or_ge a 22 with h'' | h''
  · rw [inf, sus, imm, glue_three h' h'', glue_three h' h'']
    have := stage3_le h0 hJ (show 0 ≤ a - 21 by linarith)
    have := s20_add_r20 h0 hJ
    have := s21_le h0
    linarith
  · rw [inf_eq_inf4 h'']; exact inf4_nonneg h0 hJ h''

/-! ### The equations -/

/-- The susceptibility at each age. -/
noncomputable def suscept (a : ℝ) : ℝ := if 20 ≤ a ∧ a < 21 then 2000 else 1

theorem sus_deriv (hJ : J < 10) (B : ℝ) {a : ℝ} (h20 : a ≠ 20) (h21 : a ≠ 21) (h22 : a ≠ 22) :
    HasDerivAt (sus J) (-(suscept a * J) * sus J a + (rates B).δ a * imm J a) a := by
  simp only [rates, suscept]
  rcases h20.lt_or_gt with h | h
  · rw [sus, imm]
    refine glue_deriv_one h ?_
    convert exp_deriv J 0 a using 1
    simp [glue_one h, h.not_ge, show ¬ 21 ≤ a by linarith]
  rcases h21.lt_or_gt with h' | h'
  · rw [sus, imm]
    refine glue_deriv_two h h' ?_
    convert (exp_deriv (2000 * J) 20 a).const_mul (s20 J) using 1
    simp only [glue_two h.le h', h.le, h', and_self, ite_true, h'.not_ge, false_and, ite_false]; ring
  rcases h22.lt_or_gt with h'' | h''
  · rw [sus, imm]
    refine glue_deriv_three h' h'' ?_
    convert ((exp_deriv J 21 a).const_mul (s21 J)).add
      ((kern_deriv hJ 21 a).const_mul (10 * r20 J)) using 1
    simp only [glue_three h'.le h'', h'.le, h'', and_self, ite_true, h'.not_gt, and_false, ite_false]
    linear_combination (10 * r20 J) * kern_mul hJ (a - 21)
  · rw [sus, imm]
    refine glue_deriv_four h'' ?_
    convert (exp_deriv J 22 a).const_mul (s22 J) using 1
    simp only [glue_four h''.le, h''.not_gt, h'.not_gt, and_false, ite_false]; ring

theorem imm_deriv (hJ : J < 10) (B : ℝ) {a : ℝ} (h20 : a ≠ 20) (h21 : a ≠ 21) (h22 : a ≠ 22) :
    HasDerivAt (imm J) ((rates B).γ a * inf J a - (rates B).δ a * imm J a) a := by
  simp only [rates]
  rcases h20.lt_or_gt with h | h
  · rw [inf, sus, imm]
    refine glue_deriv_one h ?_
    convert ((hasDerivAt_const a (1 : ℝ)).sub (exp_deriv J 0 a)).sub
      ((kern_deriv hJ 0 a).const_mul J) using 1
    simp only [glue_one h, h, true_or, ite_true, show ¬ 21 ≤ a by linarith, false_and, ite_false]; ring
  rcases h21.lt_or_gt with h' | h'
  · rw [inf, sus, imm]
    refine glue_deriv_two h h' ?_
    convert hasDerivAt_const a (r20 J) using 1
    simp [h.not_gt, h'.not_ge, show ¬ 22 ≤ a by linarith]
  rcases h22.lt_or_gt with h'' | h''
  · rw [inf, sus, imm]
    refine glue_deriv_three h' h'' ?_
    convert (exp_deriv 10 21 a).const_mul (r20 J) using 1
    simp only [glue_three h'.le h'', h.not_gt, h''.not_ge, or_self, ite_false, h'.le, h'', and_self,
      ite_true]
    ring
  · rw [inf, sus, imm]
    refine glue_deriv_four h'' ?_
    have h4 : HasDerivAt (inf4 J) _ a := ((exp_deriv 10 22 a).const_mul (i22 J)).add
      ((kern_deriv hJ 22 a).const_mul (s22 J * J))
    convert ((hasDerivAt_const a (1 : ℝ)).sub ((exp_deriv J 22 a).const_mul (s22 J))).sub h4 using 1
    simp only [glue_four h''.le, h''.not_gt, h''.le, or_true, ite_true, and_false, ite_false, inf4]
    ring

end SIRS.AgeStructure
