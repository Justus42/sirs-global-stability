module

public import SIRS.VaccinatedNetwork.City

@[expose] public section

/-!
# The reserve of the two stages

Section 4 of `verallgemeinerung/impfung-netz-alle-raten/SATZ.md`. The function of a city contains
`∫ w (θ * (r - 1)) / r` from `1` to `(a / a*) / (y / y*)`, where `θ = (γ + μ) / (α + κ + μ)` may be larger than
`1`, and `w t = t / (1 + t)` for `t ≥ ε - 1`, constant below (`cut`). What this function leaves over in the
derivative is `reserve ε t = w t + log (1 - w t) + w t * t`, with `t = θ * (e / v - 1)`. It equals
`h (1 + t)` for `t ≥ ε - 1` and is the tangent of this function below.

* `reserve_pos`: it is positive for `t ≠ 0`.
* `reserve_ge`: Lemma 2, second half.
* `exists_primitive`: a function with a given derivative that changes its sign once. It is used for the term
  above and for the storage function of the immune.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

/-- `t / (1 + t)`, constant for `t ≤ ε - 1`. -/
noncomputable def cut (ε t : ℝ) : ℝ := max t (ε - 1) / (1 + max t (ε - 1))

/-- What is left over. -/
noncomputable def reserve (ε t : ℝ) : ℝ := cut ε t + Real.log (1 - cut ε t) + cut ε t * t

variable {ε t : ℝ}

theorem one_sub_cut (hε : 0 < ε) : 1 - cut ε t = 1 / (1 + max t (ε - 1)) := by
  have : 0 < 1 + max t (ε - 1) := by linarith [le_max_right t (ε - 1)]
  unfold cut
  field_simp
  ring

theorem cut_lt_one (hε : 0 < ε) : 0 < 1 - cut ε t := by
  have : 0 < 1 + max t (ε - 1) := by linarith [le_max_right t (ε - 1)]
  rw [one_sub_cut hε]; positivity

theorem cut_pos (h : 0 < t) : 0 < cut ε t := by
  have : 0 < max t (ε - 1) := lt_max_of_lt_left h
  unfold cut; positivity

theorem cut_neg (hε : 0 < ε) (hε1 : ε < 1) (h : t < 0) : cut ε t < 0 := by
  have h1 : max t (ε - 1) < 0 := max_lt h (by linarith)
  have h2 : 0 < 1 + max t (ε - 1) := by linarith [le_max_right t (ε - 1)]
  exact div_neg_of_neg_of_pos h1 h2

theorem cut_zero (hε1 : ε < 1) : cut ε 0 = 0 := by
  unfold cut; rw [max_eq_left (by linarith)]; simp

theorem continuous_cut (hε : 0 < ε) : Continuous (cut ε) := by
  have h : Continuous fun t : ℝ => max t (ε - 1) := continuous_id.max continuous_const
  exact h.div (continuous_const.add h) fun t => by
    have := le_max_right t (ε - 1)
    exact (by linarith : 0 < 1 + max t (ε - 1)).ne'

/-- Above the threshold the reserve is `h (1 + t)`. -/
theorem reserve_eq (hε : 0 < ε) (h : ε - 1 ≤ t) : reserve ε t = hfun (1 + t) := by
  have h1 : 0 < 1 + t := by linarith
  have h2 := one_sub_cut (t := t) hε
  rw [max_eq_left h] at h2
  have h3 : cut ε t = t / (1 + t) := by unfold cut; rw [max_eq_left h]
  unfold reserve hfun
  rw [h2, one_div, Real.log_inv, h3]
  field_simp
  ring

/-- **Lemma 2, second half.** -/
theorem reserve_ge {c Θ : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hεc : ε * (1 + c) ≤ 1) :
    c * Θ - (c - Real.log (1 + c)) ≤ reserve ε (-Θ) := by
  have hc1 : 0 < 1 + c := by linarith
  rcases le_or_gt (ε - 1) (-Θ) with h | h
  · have hΘ : 0 < 1 - Θ := by linarith
    rw [reserve_eq hε h, ← sub_eq_add_neg]
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hΘ hc1)
    rw [Real.log_mul hΘ.ne' hc1.ne'] at h1
    unfold hfun
    linarith
  · have h1 : 1 - cut ε (-Θ) = 1 / ε := by
      rw [one_sub_cut hε, max_eq_right h.le, add_sub_cancel]
    have h2 : cut ε (-Θ) = 1 - 1 / ε := by linarith
    have h3 := Real.log_le_sub_one_of_pos (mul_pos hε hc1)
    rw [Real.log_mul hε.ne' hc1.ne'] at h3
    have h4 : 1 + c ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h5 := mul_nonneg (sub_nonneg.2 h4) (by linarith : 0 ≤ Θ - (1 - ε))
    have h6 : 1 / ε * ε = 1 := by field_simp
    unfold reserve
    rw [h1, h2, one_div, Real.log_inv, ← one_div]
    linarith

theorem reserve_pos (hε : 0 < ε) (hε1 : ε < 1) (h : t ≠ 0) : 0 < reserve ε t := by
  rcases le_or_gt (ε - 1) t with h1 | h1
  · rw [reserve_eq hε h1]
    exact hfun_pos (by linarith) fun h2 => h (by linarith)
  · have h2 : 1 - cut ε t = 1 / ε := by rw [one_sub_cut hε, max_eq_right h1.le, add_sub_cancel]
    have h3 : cut ε t = 1 - 1 / ε := by linarith
    have h4 := Real.log_lt_sub_one_of_pos hε hε1.ne
    have h5 : 1 < 1 / ε := (one_lt_div hε).2 hε1
    have h6 := mul_pos (sub_pos.2 h5) (by linarith : 0 < ε - 1 - t)
    have h7 : 1 / ε * ε = 1 := by field_simp
    unfold reserve
    rw [h2, h3, one_div, Real.log_inv, ← one_div]
    linarith

theorem reserve_zero (hε : 0 < ε) (hε1 : ε < 1) : reserve ε 0 = 0 := by
  rw [reserve_eq hε (by linarith)]; simp [hfun]

theorem reserve_nonneg (hε : 0 < ε) (hε1 : ε < 1) : 0 ≤ reserve ε t := by
  by_cases h : t = 0
  · rw [h, reserve_zero hε hε1]
  · exact (reserve_pos hε hε1 h).le

/-! ### Primitives -/

/-- A continuous function on the positive half-line that is negative before `m` and positive after `m` has a
primitive with a strict minimum `0` at `m`. -/
theorem exists_primitive {g : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hg : ContinuousOn g (Ioi 0))
    (hneg : ∀ z, 0 < z → z < m → g z < 0) (hpos : ∀ z, m < z → 0 < g z) :
    ∃ S : ℝ → ℝ, (∀ z, 0 < z → HasDerivAt S (g z) z) ∧ S m = 0 ∧ ∀ z, 0 < z → z ≠ m → 0 < S z := by
  have hd : ∀ z, 0 < z → HasDerivAt (fun z => ∫ x in m..z, g x) (g z) z := fun z hz => by
    have hsub : uIcc m z ⊆ Ioi 0 := fun x hx => (lt_min hm hz).trans_le hx.1
    refine intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
      ?_ (hg.continuousAt (Ioi_mem_nhds hz))
    exact hg.stronglyMeasurableAtFilter isOpen_Ioi z hz
  refine ⟨fun z => ∫ x in m..z, g x, hd, by simp, fun z hz hne => ?_⟩
  have hc : ContinuousOn (fun z => ∫ x in m..z, g x) (Ioi 0) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  have h0 : (∫ x in m..m, g x) = 0 := by simp
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : StrictAntiOn (fun z => ∫ x in m..z, g x) (Icc z m) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc z m) (hc.mono fun x hx => hz.trans_le hx.1)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd x (hz.trans hx.1)).deriv]
      exact hneg x (hz.trans hx.1) hx.2
    have h2 := h1 (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h
    simp only at h2
    rwa [h0] at h2
  · have h1 : StrictMonoOn (fun z => ∫ x in m..z, g x) (Icc m z) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc m z) (hc.mono fun x hx => hm.trans_le hx.1)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd x (hm.trans hx.1)).deriv]
      exact hpos x hx.1
    have h2 := h1 (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h
    simp only at h2
    rwa [h0] at h2

end SIRS.VaccinatedNetwork
