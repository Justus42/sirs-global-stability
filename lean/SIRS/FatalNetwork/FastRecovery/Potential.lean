module

public import SIRS.FatalNetwork.Dini
public import SIRS.Demography.LyapunovV

@[expose] public section

/-!
# The potential for very short immunity

`pot ε τ e` is the integral of `(1 / (τ - ε * v) - 1) * (1 - 1 / v)` over `v` from `1` to `e`, written without the
integral, and `-force ε τ e` is its derivative with respect to `τ`. The scalar inequality of this case is
`potential_ineq`, and `frozen_ineq` replaces it when hardly anybody is susceptible.
-/

open Real Set Filter Topology

namespace SIRS.FatalNetwork.FastRecovery

/-- The potential. -/
noncomputable def pot (ε τ e : ℝ) : ℝ :=
  -(log ((τ - ε * e) / (τ - ε))) / ε - (log e - log ((τ - ε * e) / (τ - ε))) / τ - hfun e

/-- Minus the derivative of `pot` with respect to `τ`. -/
noncomputable def force (ε τ e : ℝ) : ℝ := hfun (e * (τ - ε) / (τ - ε * e)) / τ ^ 2

theorem hfun_def (q : ℝ) : hfun q = q - 1 - log q := rfl

theorem pot_one {ε τ : ℝ} (h : τ - ε ≠ 0) : pot ε τ 1 = 0 := by
  simp [pot, hfun_def, div_self h]

theorem force_nonneg {ε τ e : ℝ} (he : 0 < e) (h1 : 0 < τ - ε) (h2 : 0 < τ - ε * e) : 0 ≤ force ε τ e :=
  div_nonneg (hfun_nonneg (by positivity)) (sq_nonneg _)

theorem eq_one_of_force {ε τ e : ℝ} (hτ : 0 < τ) (he : 0 < e) (h1 : 0 < τ - ε) (h2 : 0 < τ - ε * e)
    (h : force ε τ e = 0) : e = 1 := by
  by_contra hne
  have h3 : e * (τ - ε) / (τ - ε * e) ≠ 1 := fun h4 => hne <| by
    rw [div_eq_one_iff_eq h2.ne'] at h4
    have : τ * (e - 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hτ.ne']
  have : 0 < force ε τ e := div_pos (hfun_pos (by positivity) h3) (by positivity)
  exact this.ne' h

/-- The derivative of the potential along a path. -/
theorem hasDerivWithinAt_pot {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℝ} {f' g' t : ℝ} {S : Set ℝ}
    (hf : HasDerivWithinAt f f' S t) (hg : HasDerivWithinAt g g' S t) (hτ : 0 < f t) (he : 0 < g t)
    (h1 : 0 < f t - ε) (h2 : 0 < f t - ε * g t) :
    HasDerivWithinAt (fun s => pot ε (f s) (g s))
      ((1 / (f t - ε * g t) - 1) * (1 - 1 / g t) * g' - force ε (f t) (g t) * f') S t := by
  have hq := ((hf.sub (hg.const_mul ε)).div (hf.sub_const ε) h1.ne').log (div_pos h2 h1).ne'
  have hl := hg.log he.ne'
  have hh := (hg.sub_const 1).sub hl
  refine (((hq.neg.div_const ε).sub ((hl.sub hq).div hf hτ.ne')).sub hh).congr_deriv ?_
  simp only [Pi.div_apply, Pi.sub_apply]
  have e1 : log ((f t - ε * g t) / (f t - ε)) = log (f t - ε * g t) - log (f t - ε) := log_div h2.ne' h1.ne'
  have e2 : log (g t * (f t - ε) / (f t - ε * g t)) = log (g t) + log (f t - ε) - log (f t - ε * g t) := by
    rw [log_div (by positivity) h2.ne', log_mul he.ne' h1.ne']
  rw [force, hfun_def, e1, e2]
  have := h1.ne'; have := h2.ne'; have := he.ne'; have := hτ.ne'; have := hε.ne'
  field_simp
  ring

theorem continuousOn_pot (ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => pot ε p.1 p.2) {p | 0 < p.1 ∧ 0 < p.2 ∧ 0 < p.1 - ε ∧ 0 < p.1 - ε * p.2} := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 - ε * p.2) / (p.1 - ε))
      {p | 0 < p.1 ∧ 0 < p.2 ∧ 0 < p.1 - ε ∧ 0 < p.1 - ε * p.2} :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop)) fun p hp => hp.2.2.1.ne'
  have h2 := h1.log fun p hp => (div_pos hp.2.2.2 hp.2.2.1).ne'
  have h3 : ContinuousOn (fun p : ℝ × ℝ => log p.2) {p | 0 < p.1 ∧ 0 < p.2 ∧ 0 < p.1 - ε ∧ 0 < p.1 - ε * p.2} :=
    continuousOn_snd.log fun p hp => hp.2.1.ne'
  unfold pot hfun
  exact ((h2.neg.div_const ε).sub ((h3.sub h2).div continuousOn_fst fun p hp => hp.1.ne')).sub
    ((continuousOn_snd.sub continuousOn_const).sub h3)

/-- Together with the share of the infected in the function of the network, the potential is bounded below. -/
theorem hfun_div_le {ε τ e : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (h1 : 0 < τ - ε) (h2 : 0 < τ - ε * e) :
    hfun e / τ ≤ hfun e + pot ε τ e := by
  have h3 := log_le_sub_one_of_pos (div_pos h2 h1)
  obtain ⟨L, hL⟩ : ∃ L, L = log ((τ - ε * e) / (τ - ε)) := ⟨_, rfl⟩
  rw [← hL] at h3
  have h4 : (τ - ε) * L ≤ -(ε * (e - 1)) := by
    have : (τ - ε) * ((τ - ε * e) / (τ - ε) - 1) = -(ε * (e - 1)) := by field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left h3 h1.le
  have h5 : hfun e + pot ε τ e - hfun e / τ = (-((τ - ε) * L) - ε * (e - 1)) / (ε * τ) := by
    rw [pot, ← hL, hfun_def]
    field_simp
    ring
  have h6 : 0 ≤ (-((τ - ε) * L) - ε * (e - 1)) / (ε * τ) := div_nonneg (by linarith) (by positivity)
  linarith

/-- `e * force ≤ (e - 1) ^ 2 / (s * s₁)`. -/
theorem force_le {ε s e : ℝ} (hε : 0 < ε) (hs : 0 < s) (he : 0 < e) (h1 : 0 < s + ε * e - ε) :
    e * force ε (s + ε * e) e ≤ (e - 1) ^ 2 / (s * (s + ε * e - ε)) := by
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s + ε * e - ε := ⟨_, rfl⟩
  have e0 : s + ε * e - ε * e = s := by ring
  rw [force, e0, ← hs₁]
  rw [← hs₁] at h1
  have hσ : 0 < s + ε * e := by positivity
  have hZ : 0 < e * s₁ / s := by positivity
  have h2 : hfun (e * s₁ / s) ≤ (e * s₁ / s - 1) ^ 2 / (e * s₁ / s) := by
    have h3 := log_le_sub_one_of_pos (inv_pos.2 hZ)
    rw [log_inv] at h3
    have h4 : (e * s₁ / s - 1) ^ 2 / (e * s₁ / s) = e * s₁ / s - 2 + (e * s₁ / s)⁻¹ := by
      field_simp; ring
    rw [h4, hfun_def]; linarith
  have h5 : (e * s₁ / s - 1) ^ 2 / (e * s₁ / s) = (e - 1) ^ 2 * (s + ε * e) ^ 2 / (s * e * s₁) := by
    have : e * s₁ / s - 1 = (e - 1) * (s + ε * e) / s := by rw [hs₁]; field_simp; ring
    rw [this]; field_simp
  rw [h5] at h2
  calc e * (hfun (e * s₁ / s) / (s + ε * e) ^ 2)
      ≤ e * ((e - 1) ^ 2 * (s + ε * e) ^ 2 / (s * e * s₁) / (s + ε * e) ^ 2) := by gcongr
    _ = (e - 1) ^ 2 / (s * s₁) := by field_simp

/-- **The scalar inequality**, with new infections `j` and return flow `ξ`. -/
theorem potential_ineq {ε s e j ξ : ℝ} (hε : 0 < ε) (hs : 0 < s) (he : 0 < e) (hj : 0 < j) (hξ : 0 < ξ)
    (h1 : 0 < s + ε * e - ε) :
    (1 / s - 1) * (1 - 1 / e) * (j - e) - ε * force ε (s + ε * e) e * (ξ - e) + (1 - 1 / s) * j
      + (e - 1) * (1 / (s + ε * e - ε) - 1) + hfun (j / (s * e)) ≤ log s + hfun (j / e) := by
  have h2 := force_le hε hs he h1
  have h3 : 0 ≤ force ε (s + ε * e) e := force_nonneg he h1 (by linarith)
  have h4 : hfun (j / (s * e)) = j / (s * e) - 1 - log j + log s + log e := by
    rw [hfun_def, log_div hj.ne' (by positivity), log_mul hs.ne' he.ne']; ring
  have h5 : hfun (j / e) = j / e - 1 - log j + log e := by
    rw [hfun_def, log_div hj.ne' he.ne']; ring
  have h6 : (e - 1) * (1 / s - 1) - (e - 1) * (1 / (s + ε * e - ε) - 1)
      = ε * ((e - 1) ^ 2 / (s * (s + ε * e - ε))) := by
    obtain ⟨D, hD⟩ : ∃ D, D = s + ε * e - ε := ⟨_, rfl⟩
    rw [← hD] at h1 ⊢
    have := h1.ne'
    field_simp
    linear_combination (e - 1) * hD
  have h7 : j / e - j / (s * e) = (1 / s - 1) * (1 - 1 / e) * (j - e) + (e - 1) * (1 / s - 1) + (1 - 1 / s) * j := by
    field_simp; ring
  have h8 := mul_le_mul_of_nonneg_left h2 hε.le
  have h9 : 0 ≤ ε * force ε (s + ε * e) e * ξ := by positivity
  rw [h4, h5]
  nlinarith

/-- The scalar inequality if hardly anybody is susceptible, `σ = s + ε * e ≤ ε + w`. The potential is taken at `ε + w`. -/
theorem frozen_ineq {ε s e j w : ℝ} (hε : 0 < ε) (hw : 0 < w) (hw1 : w < 1) (hs : w * (1 + ε) < s) (he : 0 < e) (hj : 0 < j)
    (h1 : s + ε * e ≤ ε + w) :
    e < 1 ∧ (1 / (ε + w - ε * e) - 1) * (1 - 1 / e) * (j - e) + (1 - 1 / s) * j + (e - 1) * (1 / w - 1)
      < log s + hfun (j / e) := by
  have hws : w < s := by nlinarith
  have hs0 : 0 < s := hw.trans hws
  have he1 : e < 1 := by nlinarith
  refine ⟨he1, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - e := ⟨_, rfl⟩
  obtain ⟨so, hso⟩ : ∃ so, so = ε + w - ε * e := ⟨_, rfl⟩
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  have hso' : so = w + ε * t := by rw [hso, ht]; ring
  have hso0 : 0 < so := by rw [hso']; positivity
  have hsso : s ≤ so := by linarith
  rw [← hso]
  -- the loss `c`
  obtain ⟨c, hc⟩ : ∃ c, c = t * (1 - s / so) := ⟨_, rfl⟩
  have hr0 : 0 < s / so := div_pos hs0 hso0
  have hr1 : s / so ≤ 1 := (div_le_one hso0).2 hsso
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg ht0.le (by linarith)
  have hc1 : s / so ≤ 1 - c := by rw [hc]; nlinarith
  have hc2 : 0 < 1 - c := hr0.trans_le hc1
  have hu : 0 < j / (s * e) := by positivity
  -- Young's inequality for `hfun`
  have h2 : log (1 - c) ≤ hfun (j / (s * e)) - c * (j / (s * e)) := by
    have h3 := log_le_sub_one_of_pos (mul_pos hc2 hu)
    rw [log_mul hc2.ne' hu.ne'] at h3
    rw [hfun_def]; linarith
  have h3 : -(c / (1 - c)) ≤ log (1 - c) := by
    have h4 := log_le_sub_one_of_pos (inv_pos.2 hc2)
    rw [log_inv] at h4
    have : (1 - c)⁻¹ - 1 = c / (1 - c) := by field_simp; ring
    linarith
  have h4 : c / (1 - c) < ε * t ^ 2 / s := by
    have h5 : c < ε * t ^ 2 / so := by
      rw [hc, lt_div_iff₀ hso0]
      have : t * (1 - s / so) * so = t * (so - s) := by field_simp
      rw [this, hso']; nlinarith
    calc c / (1 - c) ≤ c / (s / so) := div_le_div_of_nonneg_left hc0 hr0 hc1
      _ < ε * t ^ 2 / so / (s / so) := div_lt_div_of_pos_right h5 hr0
      _ = ε * t ^ 2 / s := by field_simp
  have h5 : ε * t ^ 2 / s ≤ t * (1 / w - 1 / so) := by
    have h6 : t * (1 / w - 1 / so) = ε * t ^ 2 / (w * so) := by
      rw [hso']; have : w + ε * t ≠ 0 := by positivity
      field_simp; ring
    rw [h6]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hw2 : so ≤ 1 + ε := by rw [hso']; nlinarith
    have := mul_le_mul_of_nonneg_left hw2 hw.le
    linarith
  have h6 : hfun (j / (s * e)) = j / (s * e) - 1 - log j + log s + log e := by
    rw [hfun_def, log_div hj.ne' (by positivity), log_mul hs0.ne' he.ne']; ring
  have h7 : hfun (j / e) = j / e - 1 - log j + log e := by
    rw [hfun_def, log_div hj.ne' he.ne']; ring
  have h8 : j / e - j / (s * e) - ((1 / so - 1) * (1 - 1 / e) * (j - e) + (1 - 1 / s) * j + (e - 1) * (1 / w - 1))
      = -(c * (j / (s * e))) + t * (1 / w - 1 / so) := by
    rw [hc, ht]; field_simp; ring
  linarith

end SIRS.FatalNetwork.FastRecovery
