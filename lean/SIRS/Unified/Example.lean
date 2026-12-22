module

public import SIRS.Threshold.Example
public import SIRS.Unified.SpecialCases

@[expose] public section

/-!
# The hypotheses can be satisfied on both sides of the threshold

* `isSaturating_ratio`, `isSaturating_min`: `g y = y / (1 + |y|)` and `g y = min y 1` are saturating;
  the second is not differentiable at `1`.
* `ringAll c`: the one-way ring of three cities with infection rates `2, 4, 6` and recovery rate `c`.
  The first city has slow vaccination and three different death rates, the second has fast vaccination
  and three different death rates, the third is closed. Each city saturates in its own way.
  `1 < R0` for `c = 1/2`, and `R0 ≤ 1` for `c = 10`.
-/

open Set Filter Topology

namespace SIRS.Unified.Examples

open SIRS.Examples

theorem isSaturating_ratio : IsSaturating fun y => y / (1 + |y|) where
  zero := by simp
  increasing a ha b hb h := by
    have ha : 0 ≤ a := ha
    have hb : 0 ≤ b := hb
    simp only [abs_of_nonneg ha, abs_of_nonneg hb]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  ratio_decreasing a ha b hb h := by
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    simp only [abs_of_pos ha, abs_of_pos hb]
    rw [div_div_cancel_left₀ hb.ne', div_div_cancel_left₀ ha.ne']
    exact inv_anti₀ (by positivity) (by linarith)
  slope := by
    have h1 : Tendsto (fun y : ℝ => (1 + |y|)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have h2 : Continuous fun y : ℝ => (1 + |y|)⁻¹ :=
        (continuous_const.add continuous_abs).inv₀ fun y =>
          (add_pos_of_pos_of_nonneg one_pos (abs_nonneg y)).ne'
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (div_div_cancel_left₀ (mem_Ioi.1 ha).ne').symm
  lipschitz := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun a b => ?_).locallyLipschitz
    have ha : 0 < 1 + |a| := by positivity
    have hb : 0 < 1 + |b| := by positivity
    have h1 : a / (1 + |a|) - b / (1 + |b|)
        = ((a - b) * (1 + |a|) + a * (|b| - |a|)) / ((1 + |a|) * (1 + |b|)) := by
      field_simp
      ring
    rw [Real.dist_eq, Real.dist_eq, h1, abs_div, abs_of_pos (mul_pos ha hb),
      div_le_iff₀ (mul_pos ha hb)]
    have h2 : |a * (|b| - |a|)| ≤ |a| * |a - b| := by
      rw [abs_mul, abs_sub_comm a b]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub b a) (abs_nonneg a)
    have h3 := abs_add_le ((a - b) * (1 + |a|)) (a * (|b| - |a|))
    rw [abs_mul (a - b), abs_of_pos ha] at h3
    have h4 : 0 ≤ |a - b| * ((1 + |a|) * |b|) := by positivity
    have h5 := abs_nonneg (a - b)
    push_cast
    linarith

theorem isSaturating_min : IsSaturating fun y => min y 1 where
  zero := by simp
  increasing _ _ _ _ h := min_le_min_right 1 h
  ratio_decreasing a ha b hb h := by
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    simp only
    rw [div_le_div_iff₀ hb ha]
    rcases le_total b 1 with h1 | h1
    · rw [min_eq_left h1, min_eq_left (h.trans h1)]
      linarith
    · rw [min_eq_right h1, one_mul]
      rcases le_total a 1 with h2 | h2
      · rw [min_eq_left h2]
        exact le_mul_of_one_le_right ha.le h1
      · rw [min_eq_right h2, one_mul]
        exact h
  slope := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with a ha
    rw [min_eq_left ha.2.le, div_self ha.1.ne']
  lipschitz := (LipschitzWith.id.min_const 1).locallyLipschitz

/-- Three cities in a one-way ring with all extensions at once. -/
noncomputable def ringAll (c : ℝ) : Params (Fin 3) where
  W := ringW
  g _ j := ![fun y => y / (1 + |y|), fun y => min y 1, fun y => y] j
  γ _ := c
  δ _ := 1
  ν := ![1 / 10, 1, 1 / 2]
  μS := ![1 / 10, 1 / 10, 0]
  μI := ![3 / 10, 1 / 2, 0]
  μR := ![1 / 5, 2 / 5, 0]

theorem ringAll_valid {c : ℝ} (hc : 0 < c) : (ringAll c).Valid where
  irreducible := ringW_isIrreducible
  saturating _ j := by
    fin_cases j
    · exact isSaturating_ratio
    · exact isSaturating_min
    · exact isSaturating_id
  γ_pos _ := hc
  δ_pos _ := one_pos
  ν_nonneg i := by fin_cases i <;> norm_num [ringAll]
  μS_nonneg i := by fin_cases i <;> norm_num [ringAll]
  μS_le_μI i := by fin_cases i <;> norm_num [ringAll]
  μS_le_μR i := by fin_cases i <;> norm_num [ringAll]
  μR_le_μI i _ := by fin_cases i <;> norm_num [ringAll]
  closed i h := by
    fin_cases i
    · norm_num [ringAll] at h
    · norm_num [ringAll] at h
    · exact ⟨rfl, rfl⟩

/-- The susceptible people without infection: `6/7`, `7/27`, `2/3`. -/
theorem ringAll_x₀ (c : ℝ) : (ringAll c).x₀ = ![6 / 7, 7 / 27, 2 / 3] := by
  funext i
  fin_cases i <;> norm_num [Params.x₀, ringAll]

theorem ringAll_R0 : 1 < (ringAll (1 / 2)).R0 := by
  by_contra! h
  obtain ⟨v, hv, h1⟩ := (ringAll_valid one_half_pos).exists_subinvariant h
  rw [ringAll_x₀] at h1
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [ringAll, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

theorem ringAll_R0_le : (ringAll 10).R0 ≤ 1 := by
  have hP := ringAll_valid (c := 10) (by norm_num)
  rw [hP.R0_eq]
  refine (R0_le_one_iff hP.linear_valid).2 ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
  simp only [Params.Valid.linear, ringAll_x₀, Matrix.of_apply]
  fin_cases i <;> norm_num [ringAll, ringW, Fin.sum_univ_three]

/-- Above the threshold there is a stable equilibrium with infection. -/
theorem ringAll_stable : ∃ e ∈ (ringAll (1 / 2)).admissible, e ∈ infected (Fin 3) ∧
    (ringAll (1 / 2)).field e = 0 ∧
    StableIn (ringAll (1 / 2)).field (ringAll (1 / 2)).admissible e := by
  obtain ⟨-, -, e, he, hI, hF, -, hs, -⟩ :=
    (thresholdTheorem 3 _ (ringAll_valid one_half_pos)).2.2 ringAll_R0
  exact ⟨e, he, hI, hF, hs⟩

/-- With fast recovery the disease dies out. -/
theorem ringAll_extinction {u : ℝ → State (Fin 3)} (hu : Solves (ringAll 10).field u)
    (h0 : u 0 ∈ (ringAll 10).admissible) : Tendsto u atTop (𝓝 (ringAll 10).diseaseFree) :=
  ((thresholdTheorem 3 _ (ringAll_valid (by norm_num))).2.1 ringAll_R0_le).2.2 u hu h0

end SIRS.Unified.Examples
