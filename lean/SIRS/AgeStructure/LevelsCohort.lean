module

public import SIRS.AgeStructure.LevelsChain
public import SIRS.AgeStructure.LevelsStatement

@[expose] public section

/-!
# One life under the rates of `levelRates`

`Life` is a cohort under a level `j` that depends on age and stays between `L` and `U`. The theorems follow it
through the seven stages of life. `Life.young` and `Life.old` give the shares at the ages 22 and 24 up to
small errors, `Life.diff_young` and `Life.diff_old` bound the difference between two lives whose levels differ
by at most `d`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- The rates of recovery `g` and of loss of immunity `w` in each stage of life. -/
structure Stages (g w : ℝ → ℝ) : Prop where
  hg : Rate 8 g
  hw : Rate 8 w
  g1 : ∀ t ∈ Ioo (0 : ℝ) 20, g t = 0
  g2 : ∀ t ∈ Ioo (20 : ℝ) 21, g t = 8
  g3 : ∀ t ∈ Ioo (21 : ℝ) 23, g t = 0
  g5 : ∀ t ∈ Ioo (23 : ℝ) 24, g t = 8
  g6 : ∀ t ∈ Ioo (24 : ℝ) 70, g t = 0
  w1 : ∀ t ∈ Ioo (0 : ℝ) 22, w t = 0
  w4 : ∀ t ∈ Ioo (22 : ℝ) 23, w t = 8
  w5 : ∀ t ∈ Ioo (23 : ℝ) 70, w t = 0

theorem levelSuscept_mem (t : ℝ) : levelSuscept t ∈ Icc (1 / 10 ^ 8 : ℝ) 400 := by
  unfold levelSuscept; split_ifs <;> constructor <;> norm_num

theorem suscept_one {t : ℝ} (h : t < 20) : levelSuscept t = 1 / 20 := by simp [levelSuscept, h]

theorem suscept_two {t : ℝ} (h : 20 ≤ t) (h' : t < 21) : levelSuscept t = 1 / 10 ^ 8 := by
  simp [levelSuscept, h.not_gt, h']

theorem suscept_three {t : ℝ} (h : 21 ≤ t) (h' : t < 22) : levelSuscept t = 400 := by
  simp [levelSuscept, h.not_gt, h', show ¬ t < 20 by linarith]

theorem suscept_four {t : ℝ} (h : 22 ≤ t) (h' : t < 24) : levelSuscept t = 1 / 10 ^ 8 := by
  simp [levelSuscept, h.not_gt, h', show ¬ t < 20 by linarith, show ¬ t < 21 by linarith]

theorem suscept_six {t : ℝ} (h : 24 ≤ t) (h' : t < 44) : levelSuscept t = 1 / 20 := by
  simp [levelSuscept, h.not_gt, h', show ¬ t < 20 by linarith, show ¬ t < 21 by linarith,
    show ¬ t < 22 by linarith]

theorem suscept_seven {t : ℝ} (h : 44 ≤ t) : levelSuscept t = 1 / 10 ^ 8 := by
  simp [levelSuscept, h.not_gt, show ¬ t < 20 by linarith, show ¬ t < 21 by linarith,
    show ¬ t < 22 by linarith, show ¬ t < 24 by linarith]

theorem exp_neg_eight : Real.exp (-8) ≤ 0.00034 := by
  have h2 : Real.exp (-1) ≤ 0.368 := by have := Real.exp_neg_one_lt_d9; norm_num at this ⊢; linarith
  calc Real.exp (-8) = Real.exp ((8 : ℕ) * (-1)) := by norm_num
    _ = Real.exp (-1) ^ 8 := Real.exp_natCast_mul _ _
    _ ≤ 0.368 ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h2 8
    _ ≤ _ := by norm_num

/-- A cohort up to age `T` under a level `j` between `L` and `U`. -/
structure Life (M L U T : ℝ) (g w j i r : ℝ → ℝ) : Prop where
  st : Stages g w
  coh : Cohort g w (fun t => j t * levelSuscept t) T i r
  rate : Rate M (fun t => j t * levelSuscept t)
  mem : ∀ t ∈ Ioo 0 T, j t ∈ Icc L U
  L0 : 0 ≤ L
  U5 : U ≤ 5
  M8 : 8 ≤ M
  T70 : T ≤ 70

namespace Life

variable {M L U T d : ℝ} {g w j i r j' i' r' : ℝ → ℝ}

theorem int (H : Life M L U T g w j i r) (a b : ℝ) :
    IntervalIntegrable (fun t => j t * levelSuscept t) volume a b := H.rate.intervalIntegrable a b

theorem chain (H : Life M L U T g w j i r) :
    Chain g w (fun t => j t * levelSuscept t) (fun _ => 0) 0 T (fun t => 1 - i t - r t) i r := H.coh.chain

theorem nonneg (H : Life M L U T g w j i r) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ i t ∧ 0 ≤ r t ∧ 0 ≤ 1 - i t - r t :=
  H.coh.shares_nonneg ⟨H.st.hg.measurable, H.st.hg.nonneg, fun t => (H.st.hg.le t).trans H.M8⟩
    ⟨H.st.hw.measurable, H.st.hw.nonneg, fun t => (H.st.hw.le t).trans H.M8⟩ H.rate ht

/-- The pressure in a stage with susceptibility `k`, integrated over the stage. -/
theorem int_mem (H : Life M L U T g w j i r) {a b k : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hk0 : 0 ≤ k) (hk : ∀ t ∈ Ioo a b, levelSuscept t = k) :
    ∫ t in a..b, j t * levelSuscept t ∈ Icc (L * k * (b - a)) (U * k * (b - a)) := by
  have hm := fun t (ht : t ∈ Ioo a b) => H.mem t ⟨h0.trans_lt ht.1, ht.2.trans_le hb⟩
  exact ⟨integral_ge hab (H.int a b) fun t ht => by
      rw [hk t ht]; exact mul_le_mul_of_nonneg_right (hm t ht).1 hk0,
    integral_le hab (H.int a b) fun t ht => by
      rw [hk t ht]; exact mul_le_mul_of_nonneg_right (hm t ht).2 hk0⟩

theorem int_diff (H : Life M L U T g w j i r) (H' : Life M L U T g w j' i' r')
    (hd : ∀ t ∈ Ioo 0 T, |j' t - j t| ≤ d) {a b k : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hk0 : 0 ≤ k) (hk : ∀ t ∈ Ioo a b, levelSuscept t = k) :
    |(∫ t in a..b, j' t * levelSuscept t) - ∫ t in a..b, j t * levelSuscept t| ≤ d * k * (b - a) := by
  rw [← intervalIntegral.integral_sub (H'.int a b) (H.int a b), abs_le]
  have key : ∀ t ∈ Ioo a b, |j' t * levelSuscept t - j t * levelSuscept t| ≤ d * k := fun t ht => by
    rw [hk t ht, ← sub_mul, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right (hd t ⟨h0.trans_lt ht.1, ht.2.trans_le hb⟩) hk0
  have hi := (H'.int a b).sub (H.int a b)
  exact ⟨by linarith [integral_ge hab hi fun t ht => (abs_le.1 (key t ht)).1],
    integral_le hab hi fun t ht => (abs_le.1 (key t ht)).2⟩

/-- In a stage with susceptibility `1 / 10 ^ 8` the pressure is small. -/
theorem small (H : Life M L U T g w j i r) {t : ℝ} (ht : t ∈ Ioo 0 T) (hk : levelSuscept t = 1 / 10 ^ 8) :
    0 ≤ j t * levelSuscept t ∧ j t * levelSuscept t ≤ 5 / 10 ^ 8 := by
  have h1 := H.mem t ht
  have h2 := H.L0
  have h3 := H.U5
  rw [hk]
  constructor
  · exact mul_nonneg (h2.trans h1.1) (by norm_num)
  · linarith [h1.2]

/-- The new infections in such a stage. -/
theorem small_mul (H : Life M L U T g w j i r) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hk : levelSuscept t = 1 / 10 ^ 8) :
    |j t * levelSuscept t * (1 - i t - r t) + 0| ≤ 5 / 10 ^ 8 := by
  obtain ⟨h1, h2⟩ := H.small ht hk
  obtain ⟨n1, n2, n3⟩ := H.nonneg (Ioo_subset_Icc_self ht)
  rw [add_zero, abs_of_nonneg (mul_nonneg h1 n3)]
  exact (mul_le_of_le_one_right h1 (by linarith)).trans h2

/-! ### Up to age 23 -/

/-- At age 20 nobody is immune, and the susceptible have decayed. -/
theorem at_twenty (H : Life M L U T g w j i r) (hT : 20 ≤ T) :
    r 20 = 0 ∧ 1 - i 20 - r 20 = Real.exp (-∫ t in (0 : ℝ)..20, j t * levelSuscept t) ∧
      ∫ t in (0 : ℝ)..20, j t * levelSuscept t ∈ Icc L U := by
  have C := H.chain.mono le_rfl (by norm_num : (0 : ℝ) ≤ 20) hT
  have hw : ∀ t ∈ Ioo (0 : ℝ) 20, w t = 0 := fun t ht => H.st.w1 t ⟨ht.1, by linarith [ht.2]⟩
  have h1 := C.s_eq (by norm_num) (H.int 0 20) hw
  have h2 := C.r_eq (by norm_num) H.st.g1 hw
  simp only [H.coh.x_zero, H.coh.y_zero, sub_zero, one_mul] at h1 h2
  refine ⟨h2, h1, ?_⟩
  have := H.int_mem (k := 1 / 20) le_rfl (by norm_num : (0 : ℝ) ≤ 20) hT (by norm_num)
    fun t ht => suscept_one ht.2
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The shares at age 22 and until age 23. -/
theorem young (H : Life M L U T g w j i r) (hT : 22 ≤ T) {Y : ℝ} (hY : Real.exp (-(400 * L)) ≤ Y) :
    1 - Real.exp (-L) - 0.0004 ≤ r 22 ∧ (Real.exp (-U) - 0.0000001) * (1 - Y) ≤ i 22 ∧
      ∀ a ∈ Icc 22 23, a ≤ T → |i a - i 22| ≤ 5 / 10 ^ 8 := by
  have he := exp_neg_eight
  obtain ⟨r20, s20, x1, x2⟩ := H.at_twenty (by linarith)
  have C2 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 20) (by norm_num : (20 : ℝ) ≤ 21) (by linarith)
  have C3 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 21) (by norm_num : (21 : ℝ) ≤ 22) (by linarith)
  have k2 : ∀ t ∈ Ioo (20 : ℝ) 21, levelSuscept t = 1 / 10 ^ 8 := fun t ht => suscept_two ht.1.le ht.2
  have w2 : ∀ t ∈ Ioo (20 : ℝ) 21, w t = 0 := fun t ht => H.st.w1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have w3 : ∀ t ∈ Ioo (21 : ℝ) 22, w t = 0 := fun t ht => H.st.w1 t ⟨by linarith [ht.1], ht.2⟩
  have g3 : ∀ t ∈ Ioo (21 : ℝ) 22, g t = 0 := fun t ht => H.st.g3 t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨p1, p2, p3⟩ := H.nonneg (t := 20) ⟨by norm_num, by linarith⟩
  obtain ⟨q1, q2, q3⟩ := H.nonneg (t := 21) ⟨by norm_num, by linarith⟩
  obtain ⟨o1, o2, o3⟩ := H.nonneg (t := 22) ⟨by norm_num, hT⟩
  -- stage 2
  have a1 := C2.i_recover (K := 5 / 10 ^ 8) (by norm_num) H.st.g2
    (fun t ht => H.small_mul ⟨by linarith [ht.1], by linarith [ht.2]⟩ (k2 t ht)) (by norm_num)
  rw [abs_of_nonneg p1, abs_of_nonneg q1] at a1
  norm_num at a1
  have a2 : Real.exp (-8) * i 20 ≤ 0.00034 * 1 := mul_le_mul he (by linarith) p1 (by norm_num)
  have b1 := C2.s_eq (by norm_num) (H.int 20 21) w2
  have b2 := H.int_mem (by norm_num) (by norm_num : (20 : ℝ) ≤ 21) (by linarith) (by norm_num) k2
  have b3 := Real.add_one_le_exp (-∫ t in (20 : ℝ)..21, j t * levelSuscept t)
  have b4 : Real.exp (-∫ t in (20 : ℝ)..21, j t * levelSuscept t) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg H.L0 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)
    linarith [b2.1])
  have b5 : 1 - 5 / 10 ^ 8 ≤ Real.exp (-∫ t in (20 : ℝ)..21, j t * levelSuscept t) := by
    linarith [b2.2, H.U5]
  have hL : Real.exp (-∫ t in (0 : ℝ)..20, j t * levelSuscept t) ≤ Real.exp (-L) :=
    Real.exp_le_exp.2 (by linarith)
  have hU : Real.exp (-U) ≤ Real.exp (-∫ t in (0 : ℝ)..20, j t * levelSuscept t) :=
    Real.exp_le_exp.2 (by linarith)
  -- stage 3
  have c1 := C3.s_eq (by norm_num) (H.int 21 22) w3
  have c2 := C3.r_eq (by norm_num) g3 w3
  have c3 := H.int_mem (by norm_num) (by norm_num : (21 : ℝ) ≤ 22) hT (by norm_num)
    fun t ht => suscept_three ht.1.le ht.2
  have c4 : Real.exp (-∫ t in (21 : ℝ)..22, j t * levelSuscept t) ≤ Y :=
    (Real.exp_le_exp.2 (by linarith [c3.1])).trans hY
  have hY1 : 0 ≤ Y := (Real.exp_pos _).le.trans hY
  refine ⟨?_, ?_, fun a ha haT => ?_⟩
  · rw [c2]
    have : 1 - i 21 - r 21 ≤ 1 - i 20 - r 20 := by rw [b1]; exact mul_le_of_le_one_right p3 b4
    linarith
  · have d1 : (1 - i 21 - r 21) * Real.exp (-∫ t in (21 : ℝ)..22, j t * levelSuscept t)
        ≤ (1 - i 21 - r 21) * Y := mul_le_mul_of_nonneg_left c4 q3
    have d2 : Real.exp (-U) - 0.0000001 ≤ 1 - i 21 - r 21 := by
      have := mul_le_mul_of_nonneg_left b5 p3
      rw [← b1] at this
      linarith
    rcases le_total Y 1 with hy | hy
    · have := mul_le_mul_of_nonneg_right d2 (sub_nonneg.2 hy)
      linarith
    · refine le_trans ?_ o1
      refine mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith)
      have h5 : Real.exp (-5) ≤ Real.exp (-U) := Real.exp_le_exp.2 (by linarith [H.U5])
      have h6 : Real.exp (-1) ^ 5 = Real.exp (-5) := by rw [← Real.exp_natCast_mul]; norm_num
      have h7 : (0.36 : ℝ) ≤ Real.exp (-1) := by have := Real.exp_neg_one_gt_d9; norm_num at this ⊢; linarith
      have h8 := pow_le_pow_left₀ (by norm_num) h7 5
      norm_num at h8 ⊢; linarith
  · have C4 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 22) ha.1 haT
    have := C4.i_hold (K := 5 / 10 ^ 8) ha.1 (fun t ht => H.st.g3 t ⟨by linarith [ht.1], ht.2.trans_le ha.2⟩)
      (fun t ht => H.small_mul ⟨by linarith [ht.1], ht.2.trans_le haT⟩
        (suscept_four ht.1.le (by linarith [ht.2, ha.2]))) (by norm_num)
    exact this.trans (mul_le_of_le_one_right (by norm_num) (by linarith [ha.2]))

/-! ### After age 24 -/

/-- The susceptible and infected at age 24, and the infected after age 44. -/
theorem old (H : Life M L U T g w j i r) (hT : 44 ≤ T) :
    1 - i 24 - r 24 ≤ 1 - i 22 + 0.0000001 ∧ r 22 - 0.0004 ≤ 1 - i 24 - r 24 ∧ i 24 ≤ 0.0004 ∧
      ∀ a ∈ Icc 44 T, |i a - (i 24 + (1 - i 24 - r 24) *
        (1 - Real.exp (-∫ t in (24 : ℝ)..44, j t * levelSuscept t)))| ≤ 0.000002 := by
  have he := exp_neg_eight
  have hT7 := H.T70
  have y := (H.young (by linarith) le_rfl).2.2 23 ⟨by norm_num, le_rfl⟩ (by linarith)
  have C4 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 22) (by norm_num : (22 : ℝ) ≤ 23) (by linarith)
  have C5 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 23) (by norm_num : (23 : ℝ) ≤ 24) (by linarith)
  have C6 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 24) (by norm_num : (24 : ℝ) ≤ 44) (by linarith)
  have k5 : ∀ t ∈ Ioo (23 : ℝ) 24, levelSuscept t = 1 / 10 ^ 8 :=
    fun t ht => suscept_four (by linarith [ht.1]) ht.2
  have w5 : ∀ t ∈ Ioo (23 : ℝ) 24, w t = 0 := fun t ht => H.st.w5 t ⟨ht.1, by linarith [ht.2]⟩
  have w6 : ∀ t ∈ Ioo (24 : ℝ) 44, w t = 0 := fun t ht => H.st.w5 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨o1, o2, o3⟩ := H.nonneg (t := 22) ⟨by norm_num, by linarith⟩
  obtain ⟨p1, p2, p3⟩ := H.nonneg (t := 23) ⟨by norm_num, by linarith⟩
  obtain ⟨q1, q2, q3⟩ := H.nonneg (t := 24) ⟨by norm_num, by linarith⟩
  -- stage 4
  have a1 := C4.r_wane (by norm_num) (fun t ht => H.st.g3 t ⟨by linarith [ht.1], ht.2⟩) H.st.w4
  rw [abs_of_nonneg p2, abs_of_nonneg o2] at a1
  norm_num at a1
  have a2 : Real.exp (-8) * r 22 ≤ 0.00034 * 1 := mul_le_mul he (by linarith) o2 (by norm_num)
  -- stage 5
  have b0 := C5.i_recover (K := 5 / 10 ^ 8) (by norm_num) H.st.g5
    (fun t ht => H.small_mul ⟨by linarith [ht.1], by linarith [ht.2]⟩ (k5 t ht)) (by norm_num)
  rw [abs_of_nonneg p1, abs_of_nonneg q1] at b0
  norm_num at b0
  have b00 : Real.exp (-8) * i 23 ≤ 0.00034 * 1 := mul_le_mul he (by linarith) p1 (by norm_num)
  have b1 := C5.s_eq (by norm_num) (H.int 23 24) w5
  have b2 := H.int_mem (by norm_num) (by norm_num : (23 : ℝ) ≤ 24) (by linarith) (by norm_num) k5
  have b3 := Real.add_one_le_exp (-∫ t in (23 : ℝ)..24, j t * levelSuscept t)
  have b4 : Real.exp (-∫ t in (23 : ℝ)..24, j t * levelSuscept t) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg H.L0 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)
    linarith [b2.1])
  have b5 : 1 - 5 / 10 ^ 8 ≤ Real.exp (-∫ t in (23 : ℝ)..24, j t * levelSuscept t) := by
    linarith [b2.2, H.U5]
  have b6 := mul_le_mul_of_nonneg_left b5 p3
  have b7 := mul_le_mul_of_nonneg_left b4 p3
  rw [← b1] at b6 b7
  obtain ⟨y1, y2⟩ := abs_le.1 y
  -- stage 6
  have c1 := C6.s_eq (by norm_num) (H.int 24 44) w6
  have c2 := C6.r_eq (by norm_num) (fun t ht => H.st.g6 t ⟨ht.1, by linarith [ht.2]⟩) w6
  have c3 : i 44 = i 24 + (1 - i 24 - r 24) * (1 - Real.exp (-∫ t in (24 : ℝ)..44, j t * levelSuscept t)) := by
    linear_combination -c1 - c2
  refine ⟨by norm_num at *; linarith, by norm_num at *; linarith, by norm_num at *; linarith, fun a ha => ?_⟩
  rw [← c3]
  have C7 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 44) ha.1 ha.2
  have := C7.i_hold (K := 5 / 10 ^ 8) ha.1
    (fun t ht => H.st.g6 t ⟨by linarith [ht.1], by linarith [ht.2, ha.2]⟩)
    (fun t ht => H.small_mul ⟨by linarith [ht.1], ht.2.trans_le ha.2⟩ (suscept_seven ht.1.le)) (by norm_num)
  refine this.trans ?_
  norm_num; linarith [ha.2]

/-! ### The difference of two lives -/

/-- The difference of two lives as a chain. -/
theorem sub (H : Life M L U T g w j i r) (H' : Life M L U T g w j' i' r') :
    Chain g w (fun t => j' t * levelSuscept t)
      (fun t => (j' t * levelSuscept t - j t * levelSuscept t) * (1 - i t - r t)) 0 T
      (fun t => (1 - i' t - r' t) - (1 - i t - r t)) (fun t => i' t - i t) (fun t => r' t - r t) :=
  H.chain.sub H'.chain

/-- In a stage with susceptibility `1 / 10 ^ 8` the additional flow is small. -/
theorem small_flow (H : Life M L U T g w j i r) (hd : ∀ t ∈ Ioo 0 T, |j' t - j t| ≤ d) (hd0 : 0 ≤ d)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hk : levelSuscept t = 1 / 10 ^ 8) :
    |(j' t * levelSuscept t - j t * levelSuscept t) * (1 - i t - r t)| ≤ 1 / 10 ^ 8 * d := by
  obtain ⟨n1, n2, n3⟩ := H.nonneg (Ioo_subset_Icc_self ht)
  rw [hk, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg n3, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 8)]
  have h1 := hd t ht
  have h2 := mul_le_mul h1 (by linarith : 1 - i t - r t ≤ 1) n3 hd0
  linarith

/-- If the susceptible differ by at most `4 * d`, so do the new infections up to a small factor. -/
theorem small_diff (H : Life M L U T g w j i r) (H' : Life M L U T g w j' i' r')
    (hd : ∀ t ∈ Ioo 0 T, |j' t - j t| ≤ d) (hd0 : 0 ≤ d) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hk : levelSuscept t = 1 / 10 ^ 8) (hs : |(1 - i' t - r' t) - (1 - i t - r t)| ≤ 4 * d) :
    |j' t * levelSuscept t * ((1 - i' t - r' t) - (1 - i t - r t))
      + (j' t * levelSuscept t - j t * levelSuscept t) * (1 - i t - r t)| ≤ 3 / 10 ^ 7 * d := by
  obtain ⟨h1, h2⟩ := H'.small ht hk
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (j' t * levelSuscept t), abs_of_nonneg h1]
  have h3 := mul_le_mul h2 hs (abs_nonneg _) (by norm_num)
  have h4 := H.small_flow hd hd0 ht hk
  linarith

/-- The differences at age 22 and until age 23. -/
theorem diff_young (H : Life M L U T g w j i r) (H' : Life M L U T g w j' i' r')
    (hd : ∀ t ∈ Ioo 0 T, |j' t - j t| ≤ d) (hd0 : 0 ≤ d) (hT : 22 ≤ T) {Y : ℝ}
    (hY : Real.exp (-(400 * L)) ≤ Y) (hY1 : Y ≤ 0.0004) :
    |r' 22 - r 22| ≤ (1.0004 * Real.exp (-L) + 0.000001) * d ∧
      ∀ a ∈ Icc 22 23, a ≤ T → |i' a - i a| ≤ (1.0004 * Real.exp (-L) + 401 * Y + 0.000002) * d := by
  have he := exp_neg_eight
  set E := Real.exp (-L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 H.L0)
  have hEd := mul_nonneg hE0.le hd0
  have hEd1 := mul_le_mul_of_nonneg_right hE1 hd0
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hYd := mul_nonneg hY0.le hd0
  have hYd1 := mul_le_mul_of_nonneg_right hY1 hd0
  obtain ⟨r20, s20, x1, x2⟩ := H.at_twenty (by linarith)
  obtain ⟨r20', s20', x1', x2'⟩ := H'.at_twenty (by linarith)
  have k2 : ∀ t ∈ Ioo (20 : ℝ) 21, levelSuscept t = 1 / 10 ^ 8 := fun t ht => suscept_two ht.1.le ht.2
  have w2 : ∀ t ∈ Ioo (20 : ℝ) 21, w t = 0 := fun t ht => H.st.w1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have w3 : ∀ t ∈ Ioo (21 : ℝ) 22, w t = 0 := fun t ht => H.st.w1 t ⟨by linarith [ht.1], ht.2⟩
  have g3 : ∀ t ∈ Ioo (21 : ℝ) 22, g t = 0 := fun t ht => H.st.g3 t ⟨ht.1, by linarith [ht.2]⟩
  -- stage 1
  have a1 : |(1 - i' 20 - r' 20) - (1 - i 20 - r 20)| ≤ E * d := by
    rw [s20, s20']
    refine (exp_diff_le x1' x1).trans (mul_le_mul_of_nonneg_left ?_ hE0.le)
    have := H.int_diff H' hd (k := 1 / 20) le_rfl (by norm_num : (0 : ℝ) ≤ 20) (by linarith) (by norm_num)
      fun t ht => suscept_one ht.2
    linarith
  have a2 : |i' 20 - i 20| ≤ E * d := by
    rw [show i' 20 - i 20 = -((1 - i' 20 - r' 20) - (1 - i 20 - r 20)) by rw [r20, r20']; ring, abs_neg]
    exact a1
  -- stage 2
  have D := H.sub H'
  have b1 : ∀ t ∈ Icc (20 : ℝ) 21, |(1 - i' t - r' t) - (1 - i t - r t)| ≤ (E + 1 / 10 ^ 8) * d := by
    intro t ht
    have := (D.mono (by norm_num : (0 : ℝ) ≤ 20) ht.1 (by linarith [ht.2])).s_le (K := 1 / 10 ^ 8 * d) ht.1
      (H'.int _ _) (fun x hx => H'.rate.nonneg x) (fun x hx => w2 x ⟨hx.1, hx.2.trans_le ht.2⟩)
      (fun x hx => H.small_flow hd hd0 ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
        (k2 x ⟨hx.1, hx.2.trans_le ht.2⟩)) (by positivity)
    have h2 : 1 / 10 ^ 8 * d * (t - 20) ≤ 1 / 10 ^ 8 * d * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
    linarith
  have b2 := (D.mono (by norm_num : (0 : ℝ) ≤ 20) (by norm_num : (20 : ℝ) ≤ 21) (by linarith)).i_recover
    (K := 3 / 10 ^ 7 * d) (by norm_num) H.st.g2 (fun t ht => H.small_diff H' hd hd0
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (k2 t ht)
        ((b1 t (Ioo_subset_Icc_self ht)).trans (by norm_num; linarith))) (by positivity)
  norm_num at b2
  have b3 : Real.exp (-8) * |i' 20 - i 20| ≤ 0.00034 * (E * d) :=
    mul_le_mul he a2 (abs_nonneg _) (by norm_num)
  have b4 := b1 21 ⟨by norm_num, le_rfl⟩
  -- stage 3
  have C3 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 21) (by norm_num : (21 : ℝ) ≤ 22) (by linarith)
  have C3' := H'.chain.mono (by norm_num : (0 : ℝ) ≤ 21) (by norm_num : (21 : ℝ) ≤ 22) (by linarith)
  have c1 := C3.s_eq (by norm_num) (H.int 21 22) w3
  have c1' := C3'.s_eq (by norm_num) (H'.int 21 22) w3
  have c2 := C3.r_eq (by norm_num) g3 w3
  have c2' := C3'.r_eq (by norm_num) g3 w3
  have k3 : ∀ t ∈ Ioo (21 : ℝ) 22, levelSuscept t = 400 := fun t ht => suscept_three ht.1.le ht.2
  have c3 := H.int_mem (by norm_num) (by norm_num : (21 : ℝ) ≤ 22) hT (by norm_num) k3
  have c3' := H'.int_mem (by norm_num) (by norm_num : (21 : ℝ) ≤ 22) hT (by norm_num) k3
  have c4 := H.int_diff H' hd (by norm_num) (by norm_num : (21 : ℝ) ≤ 22) hT (by norm_num) k3
  obtain ⟨q1, q2, q3⟩ := H.nonneg (t := 21) ⟨by norm_num, by linarith⟩
  have d1 : |r' 22 - r 22| ≤ (1.0004 * E + 0.000001) * d := by
    rw [c2, c2', show r' 21 - r 21 = -((1 - i' 21 - r' 21) - (1 - i 21 - r 21)) - (i' 21 - i 21) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    norm_num at b4 ⊢; linarith
  have d2 : |(1 - i' 22 - r' 22) - (1 - i 22 - r 22)| ≤ 401 * Y * d + 0.0000001 * d := by
    set y := ∫ t in (21 : ℝ)..22, j t * levelSuscept t
    set y' := ∫ t in (21 : ℝ)..22, j' t * levelSuscept t
    have e1 : |Real.exp (-y') - Real.exp (-y)| ≤ Y * (400 * d) := by
      refine (exp_diff_le (L := 400 * L) (by linarith [c3'.1]) (by linarith [c3.1])).trans ?_
      exact mul_le_mul hY (by linarith) (abs_nonneg _) hY0.le
    have e2 : Real.exp (-y') ≤ Y := (Real.exp_le_exp.2 (by linarith [c3'.1])).trans hY
    rw [c1, c1', show (1 - i' 21 - r' 21) * Real.exp (-y') - (1 - i 21 - r 21) * Real.exp (-y)
      = ((1 - i' 21 - r' 21) - (1 - i 21 - r 21)) * Real.exp (-y')
        + (1 - i 21 - r 21) * (Real.exp (-y') - Real.exp (-y)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg q3]
    have e3 : |(1 - i' 21 - r' 21) - (1 - i 21 - r 21)| ≤ 1 * d + 1 / 10 ^ 8 * d := by linarith
    have e4 := mul_le_mul e3 e2 (Real.exp_pos _).le (by positivity)
    have e5 := mul_le_mul (by linarith : 1 - i 21 - r 21 ≤ 1) e1 (abs_nonneg _) zero_le_one
    norm_num at e4 hY1 ⊢
    nlinarith
  have d3 : |i' 22 - i 22| ≤ (1.0004 * E + 401 * Y + 0.0000015) * d := by
    rw [show i' 22 - i 22 = -((1 - i' 22 - r' 22) - (1 - i 22 - r 22)) - (r' 22 - r 22) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    norm_num at d1 d2 ⊢; linarith
  refine ⟨d1, fun a ha haT => ?_⟩
  -- stage 4
  have g4 : ∀ t ∈ Ioo (22 : ℝ) a, g t = 0 := fun t ht =>
    H.st.g3 t ⟨by linarith [ht.1], ht.2.trans_le ha.2⟩
  have f1 : ∀ t ∈ Ioo (22 : ℝ) a, |r' t - r t| ≤ 2 * d := fun t ht => by
    have h1 := (D.mono (by norm_num : (0 : ℝ) ≤ 22) ht.1.le (ht.2.le.trans haT)).r_wane ht.1.le
      (fun x hx => g4 x ⟨hx.1, hx.2.trans ht.2⟩) (fun x hx => H.st.w4 x ⟨hx.1, by linarith [hx.2, ht.2, ha.2]⟩)
    refine h1.trans ((mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith [ht.1]))).trans
      (d1.trans ?_))
    norm_num; linarith
  have f2 := (D.mono (by norm_num : (0 : ℝ) ≤ 22) ha.1 haT).di.decay
    (p := fun t => j' t * levelSuscept t) (m := 0) (c := 3 / 10 ^ 7 * d) ha.1 (H'.int _ _)
    (fun t _ => H'.rate.nonneg t)
    (intervalIntegral.integral_nonneg ha.1 fun t _ => H'.rate.nonneg t)
    (ae_of_all _ fun t ht => by
      have ht' : t ∈ Ioo 0 T := ⟨by linarith [ht.1], ht.2.trans_le haT⟩
      have hk : levelSuscept t = 1 / 10 ^ 8 := suscept_four ht.1.le (by linarith [ht.2, ha.2])
      obtain ⟨h1, h2⟩ := H'.small ht' hk
      rw [g4 t ht, show j' t * levelSuscept t * ((1 - i' t - r' t) - (1 - i t - r t)) - 0 * (i' t - i t)
          + (j' t * levelSuscept t - j t * levelSuscept t) * (1 - i t - r t)
          + j' t * levelSuscept t * (i' t - i t)
        = (j' t * levelSuscept t - j t * levelSuscept t) * (1 - i t - r t)
          - j' t * levelSuscept t * (r' t - r t) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (j' t * levelSuscept t), abs_of_nonneg h1]
      have h3 := mul_le_mul h2 (f1 t ht) (abs_nonneg _) (by norm_num)
      have h4 := H.small_flow hd hd0 ht' hk
      linarith) (by positivity)
  rw [neg_zero, Real.exp_zero, one_mul] at f2
  have f3 : 3 / 10 ^ 7 * d * (a - 22) ≤ 3 / 10 ^ 7 * d * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [ha.2]) (by positivity)
  norm_num at d3 ⊢; linarith

/-- The differences after age 44. `S` bounds the susceptible at age 24. -/
theorem diff_old (H : Life M L U T g w j i r) (H' : Life M L U T g w j' i' r')
    (hd : ∀ t ∈ Ioo 0 T, |j' t - j t| ≤ d) (hd0 : 0 ≤ d) (hT : 44 ≤ T) {Y S Z : ℝ}
    (hY : Real.exp (-(400 * L)) ≤ Y) (hY1 : Y ≤ 0.0004) (hS : 1 - i 24 - r 24 ≤ S)
    (hZ : 1 - Real.exp (-U) ≤ Z) {a : ℝ} (ha : a ∈ Icc 44 T) :
    |i' a - i a| ≤ ((1.0004 * Real.exp (-L) + 401 * Y + 0.0004) * Z + S * Real.exp (-L) + 0.0005) * d := by
  have he := exp_neg_eight
  have hT7 := H.T70
  obtain ⟨y1, y2⟩ := H.diff_young H' hd hd0 (by linarith) hY hY1
  have y3 := y2 23 ⟨by norm_num, le_rfl⟩ (by linarith)
  set E := Real.exp (-L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 H.L0)
  have hEd := mul_nonneg hE0.le hd0
  have hEd1 := mul_le_mul_of_nonneg_right hE1 hd0
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hYd := mul_nonneg hY0.le hd0
  have hYd1 := mul_le_mul_of_nonneg_right hY1 hd0
  have D := H.sub H'
  have k5 : ∀ t ∈ Ioo (23 : ℝ) 24, levelSuscept t = 1 / 10 ^ 8 :=
    fun t ht => suscept_four (by linarith [ht.1]) ht.2
  have w5 : ∀ t ∈ Ioo (23 : ℝ) 24, w t = 0 := fun t ht => H.st.w5 t ⟨ht.1, by linarith [ht.2]⟩
  have w6 : ∀ t ∈ Ioo (24 : ℝ) 44, w t = 0 := fun t ht => H.st.w5 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have g6 : ∀ t ∈ Ioo (24 : ℝ) 44, g t = 0 := fun t ht => H.st.g6 t ⟨ht.1, by linarith [ht.2]⟩
  -- stage 4
  have a1 := (D.mono (by norm_num : (0 : ℝ) ≤ 22) (by norm_num : (22 : ℝ) ≤ 23) (by linarith)).r_wane
    (by norm_num) (fun t ht => H.st.g3 t ⟨by linarith [ht.1], ht.2⟩) H.st.w4
  norm_num at a1
  have a2 := mul_le_mul he y1 (abs_nonneg _) (by norm_num)
  have a3 : |(1 - i' 23 - r' 23) - (1 - i 23 - r 23)| ≤ (1.0004 * E + 401 * Y + 0.00039) * d := by
    rw [show (1 - i' 23 - r' 23) - (1 - i 23 - r 23) = -(i' 23 - i 23) - (r' 23 - r 23) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    norm_num at y3 a2 ⊢; linarith
  -- stage 5
  have b1 : ∀ t ∈ Icc (23 : ℝ) 24, |(1 - i' t - r' t) - (1 - i t - r t)|
      ≤ (1.0004 * E + 401 * Y + 0.0004) * d := by
    intro t ht
    have := (D.mono (by norm_num : (0 : ℝ) ≤ 23) ht.1 (by linarith [ht.2])).s_le (K := 1 / 10 ^ 8 * d) ht.1
      (H'.int _ _) (fun x hx => H'.rate.nonneg x) (fun x hx => w5 x ⟨hx.1, hx.2.trans_le ht.2⟩)
      (fun x hx => H.small_flow hd hd0 ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
        (k5 x ⟨hx.1, hx.2.trans_le ht.2⟩)) (by positivity)
    have h2 : 1 / 10 ^ 8 * d * (t - 23) ≤ 1 / 10 ^ 8 * d * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
    norm_num at a3 h2 this ⊢; linarith
  have b2 := (D.mono (by norm_num : (0 : ℝ) ≤ 23) (by norm_num : (23 : ℝ) ≤ 24) (by linarith)).i_recover
    (K := 3 / 10 ^ 7 * d) (by norm_num) H.st.g5 (fun t ht => H.small_diff H' hd hd0
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (k5 t ht)
        ((b1 t (Ioo_subset_Icc_self ht)).trans (by norm_num at hYd1 ⊢; linarith))) (by positivity)
  norm_num at b2
  have b3 := mul_le_mul he y3 (abs_nonneg _) (by norm_num)
  have b4 := b1 24 ⟨by norm_num, le_rfl⟩
  have b5 : |i' 24 - i 24| ≤ 0.00041 * d := by norm_num at b3 hYd1 ⊢; linarith
  -- stage 6
  have C6 := H.chain.mono (by norm_num : (0 : ℝ) ≤ 24) (by norm_num : (24 : ℝ) ≤ 44) (by linarith)
  have C6' := H'.chain.mono (by norm_num : (0 : ℝ) ≤ 24) (by norm_num : (24 : ℝ) ≤ 44) (by linarith)
  have c1 := C6.s_eq (by norm_num) (H.int 24 44) w6
  have c1' := C6'.s_eq (by norm_num) (H'.int 24 44) w6
  have c2 := C6.r_eq (by norm_num) g6 w6
  have c2' := C6'.r_eq (by norm_num) g6 w6
  have k6 : ∀ t ∈ Ioo (24 : ℝ) 44, levelSuscept t = 1 / 20 := fun t ht => suscept_six ht.1.le ht.2
  have c3 := H.int_mem (by norm_num) (by norm_num : (24 : ℝ) ≤ 44) hT (by norm_num) k6
  have c3' := H'.int_mem (by norm_num) (by norm_num : (24 : ℝ) ≤ 44) hT (by norm_num) k6
  have c4 := H.int_diff H' hd (by norm_num) (by norm_num : (24 : ℝ) ≤ 44) hT (by norm_num) k6
  obtain ⟨q1, q2, q3⟩ := H.nonneg (t := 24) ⟨by norm_num, by linarith⟩
  set z := ∫ t in (24 : ℝ)..44, j t * levelSuscept t
  set z' := ∫ t in (24 : ℝ)..44, j' t * levelSuscept t
  have e1 : |Real.exp (-z) - Real.exp (-z')| ≤ E * d := by
    refine (exp_diff_le (L := L) (by linarith [c3.1]) (by linarith [c3'.1])).trans
      (mul_le_mul_of_nonneg_left ?_ hE0.le)
    rw [abs_sub_comm]; linarith
  have hz1 : Real.exp (-z') ≤ 1 := Real.exp_le_one_iff.2 (by linarith [c3'.1, H.L0])
  have hz2 : 1 - Real.exp (-z') ≤ Z := by
    have := Real.exp_le_exp.2 (show -U ≤ -z' by linarith [c3'.2])
    linarith
  have c5 : i' 44 - i 44 = (i' 24 - i 24) + ((1 - i' 24 - r' 24) - (1 - i 24 - r 24)) * (1 - Real.exp (-z'))
      + (1 - i 24 - r 24) * (Real.exp (-z) - Real.exp (-z')) := by
    linear_combination -c1' - c2' + c1 + c2
  have c6 : |i' 44 - i 44| ≤ 0.00041 * d + (1.0004 * E + 401 * Y + 0.0004) * d * Z + S * (E * d) := by
    rw [c5]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hz1), abs_of_nonneg q3]
    have h1 := mul_le_mul b4 hz2 (sub_nonneg.2 hz1) (by positivity)
    have h2 := mul_le_mul hS e1 (abs_nonneg _) (q3.trans hS)
    linarith
  -- stage 7
  have g7 : ∀ t ∈ Ioo (24 : ℝ) a, g t = 0 := fun t ht => H.st.g6 t ⟨ht.1, by linarith [ht.2, ha.2]⟩
  have w7 : ∀ t ∈ Ioo (24 : ℝ) a, w t = 0 := fun t ht =>
    H.st.w5 t ⟨by linarith [ht.1], by linarith [ht.2, ha.2]⟩
  have f1 : |r' 24 - r 24| ≤ 2 * d := by
    rw [show r' 24 - r 24 = -((1 - i' 24 - r' 24) - (1 - i 24 - r 24)) - (i' 24 - i 24) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    norm_num at b4 b5 hYd1 ⊢; linarith
  have f2 := (D.mono (by norm_num : (0 : ℝ) ≤ 44) ha.1 ha.2).di.decay
    (p := fun t => j' t * levelSuscept t) (m := 0) (c := 3 / 10 ^ 7 * d) ha.1 (H'.int _ _)
    (fun t _ => H'.rate.nonneg t)
    (intervalIntegral.integral_nonneg ha.1 fun t _ => H'.rate.nonneg t)
    (ae_of_all _ fun t ht => by
      have ht' : t ∈ Ioo 0 T := ⟨by linarith [ht.1], ht.2.trans_le ha.2⟩
      have hk : levelSuscept t = 1 / 10 ^ 8 := suscept_seven ht.1.le
      obtain ⟨h1, h2⟩ := H'.small ht' hk
      have h5 : r' t - r t = r' 24 - r 24 :=
        (D.mono (by norm_num : (0 : ℝ) ≤ 24) (by linarith [ht.1]) ht'.2.le).r_eq (by linarith [ht.1])
          (fun x hx => g7 x ⟨hx.1, hx.2.trans ht.2⟩) fun x hx => w7 x ⟨hx.1, hx.2.trans ht.2⟩
      rw [g7 t ⟨by linarith [ht.1], ht.2⟩,
        show j' t * levelSuscept t * ((1 - i' t - r' t) - (1 - i t - r t)) - 0 * (i' t - i t)
          + (j' t * levelSuscept t - j t * levelSuscept t) * (1 - i t - r t)
          + j' t * levelSuscept t * (i' t - i t)
        = (j' t * levelSuscept t - j t * levelSuscept t) * (1 - i t - r t)
          - j' t * levelSuscept t * (r' t - r t) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (j' t * levelSuscept t), abs_of_nonneg h1, h5]
      have h3 := mul_le_mul h2 f1 (abs_nonneg _) (by norm_num)
      have h4 := H.small_flow hd hd0 ht' hk
      linarith) (by positivity)
  rw [neg_zero, Real.exp_zero, one_mul] at f2
  have f3 : 3 / 10 ^ 7 * d * (a - 44) ≤ 3 / 10 ^ 7 * d * 26 :=
    mul_le_mul_of_nonneg_left (by linarith [ha.2]) (by positivity)
  norm_num at c6 ⊢; linarith

end Life

end SIRS.AgeStructure
