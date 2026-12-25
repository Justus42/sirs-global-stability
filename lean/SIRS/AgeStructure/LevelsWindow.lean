module

public import SIRS.AgeStructure.LevelsRates

@[expose] public section

/-!
# Two windows for the level

`Window L U ε`: a level that stays between `L` and `U` during a life leads to a level strictly between `L`
and `U`, even if the shares are changed by `ε` (`hold`), and two such levels that differ by at most `d` lead
to levels that differ by at most `d / 2` (`contract`). `low_window` and `high_window` are the two windows of
the example.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- Bounds `L`, `U` for the level that a life under such levels preserves, with room for an error `ε` of the
shares. -/
structure Window (L U ε : ℝ) : Prop where
  L_pos : 0 < L
  L_le : L ≤ U
  U5 : U ≤ 5
  hold : ∃ u u' v v' : ℝ, L < (u - ε) / 40 + 4 * (v - ε) ∧ (u' + ε) / 40 + 4 * (v' + ε) < U ∧
    ∀ {M T : ℝ} {g w j i r : ℝ → ℝ}, Life M L U T g w j i r →
      (∀ a ∈ Ioo (22 : ℝ) 23, a ≤ T → i a ∈ Icc u u') ∧ (∀ a ∈ Ioo (44 : ℝ) 70, a ≤ T → i a ∈ Icc v v')
  contract : ∃ c c' : ℝ, c / 40 + 4 * c' ≤ 1 / 2 ∧
    ∀ {M T d : ℝ} {g w j i r j' i' r' : ℝ → ℝ}, Life M L U T g w j i r → Life M L U T g w j' i' r' →
      0 ≤ d → (∀ t ∈ Ioo 0 T, |j' t - j t| ≤ d) →
      (∀ a ∈ Ioo (22 : ℝ) 23, a ≤ T → |i' a - i a| ≤ c * d) ∧
        (∀ a ∈ Ioo (44 : ℝ) 70, a ≤ T → |i' a - i a| ≤ c' * d)

/-- The pressure between the ages 24 and 44. -/
theorem Life.int_six {M L U T : ℝ} {g w j i r : ℝ → ℝ} (H : Life M L U T g w j i r) (hT : 44 ≤ T) :
    ∫ t in (24 : ℝ)..44, j t * levelSuscept t ∈ Icc L U := by
  have := H.int_mem (k := 1 / 20) (by norm_num) (by norm_num : (24 : ℝ) ≤ 44) hT (by norm_num)
    fun t ht => suscept_six ht.1.le ht.2
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem low_window : Window (1 / 50) (1 / 20) (1 / 1100) where
  L_pos := by norm_num
  L_le := by norm_num
  U5 := by norm_num
  hold := by
    refine ⟨0.9496, 1, 0, 0.00293, by norm_num, by norm_num, fun {M T g w j i r} H => ?_⟩
    have hU : (0.95 : ℝ) ≤ Real.exp (-(1 / 20)) := by
      have := Real.add_one_le_exp (-(1 / 20) : ℝ); norm_num at this ⊢; linarith
    have hY : Real.exp (-(400 * (1 / 50 : ℝ))) ≤ 0.00034 := by
      have := exp_neg_eight; norm_num at this ⊢; exact this
    have i22 : 22 ≤ T → 0.94966 ≤ i 22 := fun hT => by
      obtain ⟨-, h2, -⟩ := H.young hT hY
      refine le_trans ?_ h2
      have := mul_le_mul_of_nonneg_right (sub_le_sub_right hU 0.0000001) (by norm_num : (0 : ℝ) ≤ 1 - 0.00034)
      refine le_trans ?_ this
      norm_num
    constructor
    · intro a ha haT
      have hT : 22 ≤ T := ha.1.le.trans haT
      have h1 := (abs_le.1 ((H.young hT hY).2.2 a (Ioo_subset_Icc_self ha) haT)).1
      obtain ⟨n1, n2, n3⟩ := H.nonneg (t := a) ⟨by linarith [ha.1], haT⟩
      have := i22 hT
      norm_num at h1 this ⊢
      constructor <;> linarith
    · intro a ha haT
      have hT : 44 ≤ T := ha.1.le.trans haT
      obtain ⟨h1, -, h3, h4⟩ := H.old hT
      obtain ⟨n1, n2, n3⟩ := H.nonneg (t := a) ⟨by linarith [ha.1], haT⟩
      obtain ⟨-, -, p3⟩ := H.nonneg (t := 24) ⟨by norm_num, by linarith⟩
      have h5 := (abs_le.1 (h4 a ⟨ha.1.le, haT⟩)).2
      have z := H.int_six hT
      have z1 := Real.add_one_le_exp (-∫ t in (24 : ℝ)..44, j t * levelSuscept t)
      have h6 := i22 (by linarith)
      have h7 : 1 - i 24 - r 24 ≤ 0.05035 := by norm_num at h1 h6 ⊢; linarith
      have h8 := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-∫ t in (24 : ℝ)..44, j t * levelSuscept t)
        ≤ 1 / 20 by linarith [z.2]) p3
      refine ⟨n1, ?_⟩
      norm_num at h3 h5 h7 h8 ⊢; linarith
  contract := by
    refine ⟨1.137, 0.108, by norm_num, fun {M T d g w j i r j' i' r'} H H' hd0 hd => ?_⟩
    have hU : (0.95 : ℝ) ≤ Real.exp (-(1 / 20)) := by
      have := Real.add_one_le_exp (-(1 / 20) : ℝ); norm_num at this ⊢; linarith
    have hY : Real.exp (-(400 * (1 / 50 : ℝ))) ≤ 0.00034 := by
      have := exp_neg_eight; norm_num at this ⊢; exact this
    have hE : Real.exp (-(1 / 50 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    constructor
    · intro a ha haT
      refine ((H.diff_young H' hd hd0 (ha.1.le.trans haT) hY (by norm_num)).2 a (Ioo_subset_Icc_self ha)
        haT).trans (mul_le_mul_of_nonneg_right ?_ hd0)
      norm_num; linarith
    · intro a ha haT
      have hT : 44 ≤ T := ha.1.le.trans haT
      have hS : 1 - i 24 - r 24 ≤ 0.05035 := by
        obtain ⟨-, h2, -⟩ := H.young (by linarith) hY
        have := mul_le_mul_of_nonneg_right (sub_le_sub_right hU 0.0000001)
          (by norm_num : (0 : ℝ) ≤ 1 - 0.00034)
        have h1 := (H.old hT).1
        norm_num at this h1 h2 ⊢; linarith
      refine (H.diff_old H' hd hd0 hT hY (by norm_num) hS (Z := 0.05) (by norm_num at hU ⊢; linarith)
        ⟨ha.1.le, haT⟩).trans (mul_le_mul_of_nonneg_right ?_ hd0)
      norm_num; linarith

theorem high_window : Window 3 5 (1 / 7) where
  L_pos := by norm_num
  L_le := by norm_num
  U5 := le_rfl
  hold := by
    refine ⟨0, 1, 0.902, 1, by norm_num, by norm_num, fun {M T g w j i r} H => ?_⟩
    have hE : Real.exp (-3) ≤ 0.04984 := by
      have h2 : Real.exp (-1) ≤ 0.368 := by have := Real.exp_neg_one_lt_d9; norm_num at this ⊢; linarith
      calc Real.exp (-3) = Real.exp ((3 : ℕ) * (-1)) := by norm_num
        _ = Real.exp (-1) ^ 3 := Real.exp_natCast_mul _ _
        _ ≤ 0.368 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 3
        _ ≤ _ := by norm_num
    constructor
    · intro a ha haT
      obtain ⟨n1, n2, n3⟩ := H.nonneg (t := a) ⟨by linarith [ha.1], haT⟩
      exact ⟨n1, by linarith⟩
    · intro a ha haT
      have hT : 44 ≤ T := ha.1.le.trans haT
      obtain ⟨-, h2, -, h4⟩ := H.old hT
      have h1 := (H.young (by linarith) le_rfl).1
      obtain ⟨n1, n2, n3⟩ := H.nonneg (t := a) ⟨by linarith [ha.1], haT⟩
      obtain ⟨p1, -, p3⟩ := H.nonneg (t := 24) ⟨by norm_num, by linarith⟩
      have h5 := (abs_le.1 (h4 a ⟨ha.1.le, haT⟩)).1
      have z := (H.int_six hT).1
      have z1 : Real.exp (-∫ t in (24 : ℝ)..44, j t * levelSuscept t) ≤ 0.04984 :=
        (Real.exp_le_exp.2 (neg_le_neg z)).trans hE
      have h7 : 0.94936 ≤ 1 - i 24 - r 24 := by norm_num at h1 h2 hE ⊢; linarith
      have h8 := mul_le_mul h7 (show 0.95016 ≤ 1 - Real.exp (-∫ t in (24 : ℝ)..44, j t * levelSuscept t) by
        norm_num at z1 ⊢; linarith) (by norm_num) p3
      refine ⟨?_, by linarith⟩
      norm_num at h5 h8 ⊢; linarith
  contract := by
    refine ⟨0.0504, 0.1011, by norm_num, fun {M T d g w j i r j' i' r'} H H' hd0 hd => ?_⟩
    have hE : Real.exp (-3) ≤ 0.04984 := by
      have h2 : Real.exp (-1) ≤ 0.368 := by have := Real.exp_neg_one_lt_d9; norm_num at this ⊢; linarith
      calc Real.exp (-3) = Real.exp ((3 : ℕ) * (-1)) := by norm_num
        _ = Real.exp (-1) ^ 3 := Real.exp_natCast_mul _ _
        _ ≤ 0.368 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 3
        _ ≤ _ := by norm_num
    have hY : Real.exp (-(400 * 3)) ≤ 0.000001 := by
      calc Real.exp (-(400 * 3)) ≤ Real.exp ((2 : ℕ) * (-8)) := Real.exp_le_exp.2 (by norm_num)
        _ = Real.exp (-8) ^ 2 := Real.exp_natCast_mul _ _
        _ ≤ 0.00034 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_eight 2
        _ ≤ _ := by norm_num
    constructor
    · intro a ha haT
      refine ((H.diff_young H' hd hd0 (ha.1.le.trans haT) hY (by norm_num)).2 a (Ioo_subset_Icc_self ha)
        haT).trans (mul_le_mul_of_nonneg_right ?_ hd0)
      norm_num at hE ⊢; linarith
    · intro a ha haT
      have hT : 44 ≤ T := ha.1.le.trans haT
      obtain ⟨p1, p2, -⟩ := H.nonneg (t := 24) ⟨by norm_num, by linarith⟩
      refine (H.diff_old H' hd hd0 hT hY (by norm_num) (S := 1) (by linarith) (Z := 1)
        (by linarith [Real.exp_pos (-5)]) ⟨ha.1.le, haT⟩).trans (mul_le_mul_of_nonneg_right ?_ hd0)
      norm_num at hE ⊢; linarith

end SIRS.AgeStructure
