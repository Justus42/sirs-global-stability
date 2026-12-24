module

public import SIRS.FatalNetwork.EndZeroSecond

@[expose] public section

/-!
# The slope of the storage function of a city, and the end `μ = 0`

`slope` is the function `g` of `verallgemeinerung/todesfaelle-netz/SATZ.md`, section 6. The storage function of the
immune is its primitive. `end_zero_above`, `end_zero_below` and `end_zero_one` are the result of section 7.
-/

open Real Set

namespace SIRS.FatalNetwork

/-- The number `f` of the table in section 6. -/
noncomputable def slopeF (ℓ m : ℝ) : ℝ := if ℓ ≤ 1 / 2 ∨ m ≤ 1 then m / (1 + m) else 1 - 1 / (2 * m)

/-- The number `a` of the table in section 6. For `n = 0` the second branch is `0`. -/
noncomputable def slopeA (ℓ n ζ : ℝ) : ℝ :=
  max ((1 + n) * (1 - ζ) / (1 + ℓ)) (((1 + n) * (1 - ζ) - 1) / n)

/-- The slope of the storage function. -/
noncomputable def slope (ℓ n ζ : ℝ) : ℝ :=
  if ℓ ≤ n then 1 - 1 / ζ
  else if 1 ≤ ζ then slopeF ℓ ((1 + n) * (ζ - 1)) / (1 + ℓ) else -(slopeA ℓ n ζ / ζ)

variable {ℓ n s ζ g X m : ℝ}

theorem slope_fast (h : ℓ ≤ n) : slope ℓ n ζ = 1 - 1 / ζ := by simp [slope, h]

theorem slope_slow_above (h : n < ℓ) (hζ : 1 ≤ ζ) :
    slope ℓ n ζ = slopeF ℓ ((1 + n) * (ζ - 1)) / (1 + ℓ) := by simp [slope, h.not_ge, hζ]

theorem slope_slow_below (h : n < ℓ) (hζ : ζ < 1) : slope ℓ n ζ = -(slopeA ℓ n ζ / ζ) := by
  simp [slope, h.not_ge, hζ.not_ge]

theorem slope_one : slope ℓ n 1 = 0 := by
  unfold slope slopeF
  split_ifs <;> simp_all

/-! ### The number `f` -/

theorem slopeF_ge : m / (1 + m) ≤ slopeF ℓ m := by
  unfold slopeF
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have h1 : 0 < m := by linarith [h.2]
    have e : 1 - 1 / (2 * m) = (2 * m - 1) / (2 * m) := by field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [h.2]

theorem slopeF_le_one (hm : 0 ≤ m) : slopeF ℓ m ≤ 1 := by
  unfold slopeF
  split_ifs with h
  · rw [div_le_one (by linarith)]; linarith
  · push Not at h
    have : 0 ≤ 1 / (2 * m) := by positivity
    linarith

theorem slopeF_le (hm : 0 ≤ m) : slopeF ℓ m ≤ m := by
  by_cases h : ℓ ≤ 1 / 2 ∨ m ≤ 1
  · rw [slopeF, ite_eq_left h, div_le_iff₀ (by linarith)]
    nlinarith
  · push Not at h
    exact (slopeF_le_one hm).trans h.2.le

theorem slopeF_pos (hm : 0 < m) : 0 < slopeF ℓ m := lt_of_lt_of_le (by positivity) slopeF_ge

theorem continuousOn_slopeF : ContinuousOn (slopeF ℓ) (Ici 0) := by
  by_cases h : ℓ ≤ 1 / 2
  · have : slopeF ℓ = fun m => m / (1 + m) := by funext m; exact ite_eq_left (Or.inl h)
    rw [this]
    refine continuousOn_id.div (by fun_prop) fun m hm => ?_
    have : 0 ≤ m := hm
    exact (by linarith : 0 < 1 + m).ne'
  · have e : ∀ m, 0 ≤ m → slopeF ℓ m = min m 1 / (1 + min m 1) + (1 / 2 - 1 / (2 * max m 1)) := by
      intro m _
      unfold slopeF
      by_cases h1 : m ≤ 1
      · rw [ite_eq_left (Or.inr h1), min_eq_left h1, max_eq_right h1]; ring
      · push Not at h1
        rw [ite_eq_right (not_or.2 ⟨h, not_le.2 h1⟩), min_eq_right h1.le, max_eq_left h1.le]; ring
    refine ContinuousOn.congr ?_ fun m hm => e m hm
    refine ContinuousOn.add ?_ (Continuous.continuousOn ?_)
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun m hm => ?_
      have : 0 ≤ min m 1 := le_min hm zero_le_one
      exact (by linarith : 0 < 1 + min m 1).ne'
    · refine continuous_const.sub (continuous_const.div (by fun_prop) fun m => ?_)
      have : 1 ≤ max m 1 := le_max_right _ _
      exact (by linarith : 0 < 2 * max m 1).ne'

/-! ### Properties of the slope -/

theorem slopeA_one (hn : 0 ≤ n) : slopeA ℓ n 1 = 0 := by
  have : (-1 : ℝ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hn
  simp only [slopeA, sub_self, mul_zero, zero_div, zero_sub]
  exact max_eq_left this

theorem continuousOn_slope (hn : 0 ≤ n) : ContinuousOn (slope ℓ n) (Ioi 0) := by
  by_cases h : ℓ ≤ n
  · have : slope ℓ n = fun ζ => 1 - 1 / ζ := by funext ζ; exact slope_fast h
    rw [this]
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id fun ζ hζ => (ne_of_gt hζ))
  push Not at h
  have e : ∀ ζ, slope ℓ n ζ
      = slopeF ℓ ((1 + n) * (max ζ 1 - 1)) / (1 + ℓ) - slopeA ℓ n (min ζ 1) / ζ := fun ζ => by
    rcases le_or_gt 1 ζ with h1 | h1
    · rw [slope_slow_above h h1, max_eq_left h1, min_eq_right h1, slopeA_one hn]; ring
    · rw [slope_slow_below h h1, max_eq_right h1.le, min_eq_left h1.le]; simp [slopeF]
  have h1 : ContinuousOn (fun ζ => slopeF ℓ ((1 + n) * (max ζ 1 - 1)) / (1 + ℓ)) (Ioi 0) := by
    refine ContinuousOn.div_const (continuousOn_slopeF.comp (by fun_prop) fun ζ _ => ?_) _
    exact mul_nonneg (by linarith) (by linarith [le_max_right ζ 1])
  have h2 : ContinuousOn (fun ζ => slopeA ℓ n (min ζ 1) / ζ) (Ioi 0) := by
    refine ContinuousOn.div ?_ continuousOn_id fun ζ hζ => (ne_of_gt hζ)
    unfold slopeA
    fun_prop
  exact (h1.sub h2).congr fun ζ _ => e ζ

/-- What the inequalities use about the slope above the equilibrium. -/
theorem slope_above (hℓ : 0 < ℓ) (hn : 0 ≤ n) (hζ : 1 < ζ) :
    0 < slope ℓ n ζ ∧ slope ℓ n ζ ≤ 1 - 1 / ζ := by
  have hζ0 : 0 < ζ := by linarith
  have h1ζ : 1 / ζ < 1 := by rw [div_lt_one hζ0]; exact hζ
  rcases le_or_gt ℓ n with h | h
  · rw [slope_fast h]; exact ⟨by linarith, le_rfl⟩
  rw [slope_slow_above h hζ.le]
  obtain ⟨m, hm⟩ : ∃ m, m = (1 + n) * (ζ - 1) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (by linarith) (by linarith)
  rw [← hm]
  refine ⟨div_pos (slopeF_pos hm0) (by linarith), ?_⟩
  have e : 1 - 1 / ζ = (ζ - 1) / ζ := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) hζ0]
  have hζm : (1 + n) * ζ = 1 + n + m := by rw [hm]; ring
  have key : slopeF ℓ m * (1 + n + m) ≤ m * (1 + ℓ) := by
    by_cases h1 : ℓ ≤ 1 / 2 ∨ m ≤ 1
    · rw [slopeF, ite_eq_left h1, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have : 0 ≤ m * (ℓ - n + ℓ * m) := by
        have : 0 < ℓ - n := by linarith
        positivity
      nlinarith
    · rw [slopeF, ite_eq_right h1]
      push Not at h1
      obtain ⟨h2, h3⟩ := h1
      have e2 : (1 - 1 / (2 * m)) * (1 + n + m) * (2 * m) = (2 * m - 1) * (1 + n + m) := by field_simp
      have h4 : (2 * m - 1) * (1 + n + m) ≤ m * (1 + ℓ) * (2 * m) := by
        have h5 : (2 * m - 1) * (1 + n + m) ≤ (2 * m - 1) * (1 + ℓ + m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3), sq_nonneg (m - 1)]
      rw [← e2] at h4
      exact le_of_mul_le_mul_right h4 (by linarith)
  have h6 : (1 + n) * (slopeF ℓ m * ζ) ≤ (1 + n) * ((ζ - 1) * (1 + ℓ)) := by
    have e3 : (1 + n) * (slopeF ℓ m * ζ) = slopeF ℓ m * (1 + n + m) := by rw [← hζm]; ring
    have e4 : (1 + n) * ((ζ - 1) * (1 + ℓ)) = m * (1 + ℓ) := by rw [hm]; ring
    rw [e3, e4]; exact key
  exact le_of_mul_le_mul_left h6 (by linarith)

/-- What the inequalities use about the slope below the equilibrium: it is `-(a / ζ)` with `0 < a ≤ 1 - ζ`. -/
theorem slope_below (hℓ : 0 < ℓ) (hn : 0 ≤ n) (hζ0 : 0 < ζ) (hζ : ζ < 1) :
    ∃ a, slope ℓ n ζ = -(a / ζ) ∧ 0 < a ∧ a ≤ 1 - ζ ∧
      ((ℓ ≤ n ∧ a = 1 - ζ) ∨ (n < ℓ ∧ a = (1 + n) * (1 - ζ) / (1 + ℓ) ∧ a * (1 + ℓ - n) ≤ 1) ∨
        (n < ℓ ∧ 0 < n ∧ n * a = (1 + n) * (1 - ζ) - 1 ∧ (1 + n) * (1 - ζ) ≤ a * (1 + ℓ))) := by
  rcases le_or_gt ℓ n with h | h
  · refine ⟨1 - ζ, ?_, by linarith, le_rfl, Or.inl ⟨h, rfl⟩⟩
    rw [slope_fast h]; field_simp; ring
  refine ⟨slopeA ℓ n ζ, slope_slow_below h hζ, ?_, ?_, Or.inr ?_⟩
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · refine max_le ?_ ?_
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rcases hn.eq_or_lt with h1 | h1
      · rw [← h1]; simp; linarith
      · rw [div_le_iff₀ h1]; nlinarith
  · rcases hn.eq_or_lt with h1 | h1
    · left
      have e : slopeA ℓ n ζ = (1 + n) * (1 - ζ) / (1 + ℓ) := by
        rw [slopeA, ← h1, div_zero]
        exact max_eq_left (div_nonneg (by linarith) (by linarith))
      refine ⟨h, e, ?_⟩
      rw [e, ← h1, div_mul_eq_mul_div, div_le_one (by linarith)]
      nlinarith
    rcases le_total (((1 + n) * (1 - ζ) - 1) / n) ((1 + n) * (1 - ζ) / (1 + ℓ)) with h2 | h2
    · left
      refine ⟨h, max_eq_left h2, ?_⟩
      rw [slopeA, max_eq_left h2]
      rw [div_le_div_iff₀ h1 (by linarith)] at h2
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]
      nlinarith
    · right
      have e : slopeA ℓ n ζ = ((1 + n) * (1 - ζ) - 1) / n := max_eq_right h2
      refine ⟨h, h1, ?_, ?_⟩
      · rw [e]; field_simp
      · rw [e]; exact (div_le_iff₀ (by linarith)).1 h2

/-! ### The end `μ = 0` -/

/-- The loss at `μ = 0`. -/
noncomputable def lossZero (ℓ n s X : ℝ) : ℝ := if ℓ ≤ n ∧ 1 < ℓ ∧ s < 1 then hfun (1 + X) else X ^ 2 / 2

theorem end_zero_above (hℓ : 0 < ℓ) (hn : 0 ≤ n) (hζ : 1 < ζ) (hs : 0 < s) (hX : 0 ≤ X)
    (hX1 : X ≤ slope ℓ n ζ * (1 - ℓ * (s - 1))) :
    0 < core n s ζ (slope ℓ n ζ) - X - lossZero ℓ n s X := by
  obtain ⟨hg0, hg1⟩ := slope_above hℓ hn hζ
  have e : 1 - ℓ * (s - 1) = 1 + ℓ * (1 - s) := by ring
  rcases le_or_gt ℓ n with h | h
  · have hgs := slope_fast (ζ := ζ) h
    unfold lossZero
    split_ifs with h1
    · rw [hgs] at hX1 ⊢
      exact fast_above_left_log hζ hℓ h hs h1.2.2.le hX (e ▸ hX1)
    · rcases le_or_gt 1 s with h2 | h2
      · rw [hgs] at hX1 hg0 ⊢
        refine fast_above_right hζ hn h2 hX (hX1.trans ?_)
        have : 0 ≤ ℓ * (s - 1) := mul_nonneg hℓ.le (by linarith)
        nlinarith
      · rw [hgs] at hX1 ⊢
        have : ℓ ≤ 1 := by by_contra h3; exact h1 ⟨h, not_le.1 h3, h2⟩
        exact fast_above_left_sq hζ hℓ this h hs h2.le hX (e ▸ hX1)
  · have e1 : lossZero ℓ n s X = X ^ 2 / 2 := ite_eq_right fun h1 => h.not_ge h1.1
    rw [e1]
    obtain ⟨m, hm⟩ : ∃ m, m = (1 + n) * (ζ - 1) := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; exact mul_pos (by linarith) (by linarith)
    have hgs := slope_slow_above h hζ.le
    rw [← hm] at hgs
    have h1ℓ : 0 < 1 + ℓ := by linarith
    have hgF : slope ℓ n ζ * (1 + ℓ) = slopeF ℓ m := by rw [hgs]; field_simp
    rcases le_or_gt s 1 with h2 | h2
    · refine slow_above_left hζ hℓ hn hs h2 hg0 ?_ ?_ (hg1.trans ?_) hX (e ▸ hX1)
      · rw [hgF, ← hm]; exact slopeF_le hm0.le
      · rw [hgF]; exact slopeF_le_one hm0.le
      · have hζ0 : 0 < ζ := by linarith
        have : 1 - 1 / ζ = (ζ - 1) / ζ := by field_simp
        rw [this]; exact div_le_self (by linarith) hζ.le
    · have hge := slopeF_ge (ℓ := ℓ) (m := m)
      refine slow_above_right (p := 1 / (1 + ℓ)) hζ hℓ hn h.le h2.le (by field_simp) hm rfl ?_
        (Or.inr ⟨?_, hg1⟩) hX hX1
      · rw [hgs, div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hge h1ℓ.le
      · rw [hgs]
        exact div_le_div_of_nonneg_right (slopeF_le_one hm0.le) h1ℓ.le

theorem end_zero_below (hℓ : 0 < ℓ) (hn : 0 ≤ n) (hζ0 : 0 < ζ) (hζ : ζ < 1) (hs : 0 < s) (hX : 0 ≤ X)
    (hX1 : -slope ℓ n ζ * (1 - ℓ * (s - 1)) ≤ X) :
    0 < core n s ζ (slope ℓ n ζ) + log (1 + X) := by
  obtain ⟨a, hg, ha0, ha1, h | h | h⟩ := slope_below hℓ hn hζ0 hζ
  · obtain ⟨h, rfl⟩ := h
    have e : -((1 - ζ) / ζ) = 1 - 1 / ζ := by field_simp; ring
    rw [hg, e] at hX1 ⊢
    exact fast_below hζ0 hζ hℓ h hs hX (by rw [neg_sub] at hX1; exact hX1)
  · obtain ⟨h, h1, h2⟩ := h
    rw [hg, neg_neg] at hX1
    obtain ⟨c, hc⟩ : ∃ c, c = (1 + n) / (1 + ℓ) := ⟨_, rfl⟩
    have hac : a = c * (1 - ζ) := by rw [h1, hc]; ring
    have hc1 : c < 1 := by rw [hc, div_lt_one (by linarith)]; linarith
    have hc0 : 0 < c := by rw [hc]; exact div_pos (by linarith) (by linarith)
    have hcℓ : c * (1 + ℓ) = 1 + n := by rw [hc]; field_simp
    rw [hac] at hX1 h2 hg
    rw [hg]
    rcases lt_or_ge 1 s with h3 | h3
    · exact first_branch_right hζ0 (by linarith) rfl hn hc0 hc1 hcℓ h3 hX hX1
    · rcases le_or_gt s ζ with h4 | h4
      · exact first_branch_left hζ0 (by linarith) rfl hn hc0 hc1 hcℓ hs h4 hX hX1
      · refine first_branch_mid hζ0 (by linarith) rfl hn hc0 hc1 hcℓ ?_ h4 h3 hX hX1
        have h1ℓ : 0 < 1 + ℓ := by linarith
        have h5 : (1 + n) * ((1 - ζ) * (1 + ℓ - n)) ≤ 1 + ℓ := by
          rw [← hcℓ]
          have := mul_le_mul_of_nonneg_right h2 h1ℓ.le
          linarith
        have h6 : n * (1 - c) * (1 - ζ) * (1 + ℓ) ≤ ζ * (1 + ℓ) := by
          have : n * (1 - c) * (1 - ζ) * (1 + ℓ) = n * (1 + ℓ - (1 + n)) * (1 - ζ) := by rw [← hcℓ]; ring
          rw [this]
          linarith
        exact le_of_mul_le_mul_right h6 h1ℓ
  · obtain ⟨h, h1, h2, h3⟩ := h
    rw [hg, neg_neg] at hX1
    rw [hg]
    exact second_branch hζ0 hζ h1 h.le h2 ha0 h3 hs hX hX1

theorem end_zero_one (hn : 0 ≤ n) (hs : 0 < s) (h : s ≠ 1) : 0 < core n s 1 0 := by
  have h1 := hfun_pos (by positivity : 0 < 1 / s) (by rw [ne_eq, div_eq_one_iff_eq hs.ne']; exact h.symm)
  have e : core n s 1 0 = hfun (1 / s) + n * (s - 1) ^ 2 / s := by unfold core; field_simp; ring
  rw [e]
  positivity

end SIRS.FatalNetwork
