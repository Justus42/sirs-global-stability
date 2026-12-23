module

public import SIRS.Demography.LyapunovV

@[expose] public section

/-!
# The logarithmic term for the two stages

For `ε = a / a*` and `v = y / y*` the function `V` contains

  `mix θ v ε = (log ((1 - θ) v + θ ε) - (1 - θ) log v - θ log ε) / (1 - θ)`   for `θ < 1`,

and its limit `v / ε - 1 - log (v / ε)` for `θ = 1`. In both cases `mix ≥ 0`, the derivative along a
curve is `(1 - 1 / m) (ε' / ε - v' / v)` with `m = 1 + θ (ε / v - 1)` (`hasDerivWithinAt_mix`), and a
bound on `mix` keeps `v` away from `0` as long as `ε` stays between two positive numbers (`mix_lower`).
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Real

/-- The logarithmic term. -/
noncomputable def mix (θ v ε : ℝ) : ℝ :=
  if θ = 1 then hfun (v / ε)
  else (log ((1 - θ) * v + θ * ε) - (1 - θ) * log v - θ * log ε) / (1 - θ)

variable {θ v ε : ℝ}

theorem mix_arg_pos (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hv : 0 < v) (hε : 0 < ε) :
    0 < (1 - θ) * v + θ * ε :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hv.le) (mul_pos hθ hε)

theorem mix_nonneg (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hv : 0 < v) (hε : 0 < ε) : 0 ≤ mix θ v ε := by
  unfold mix
  split_ifs with h
  · exact hfun_nonneg (div_pos hv hε)
  · have h0 : 0 < 1 - θ := sub_pos.2 (hθ1.lt_of_ne h)
    refine div_nonneg ?_ h0.le
    have hm := mix_arg_pos hθ hθ1 hv hε
    set m := (1 - θ) * v + θ * ε with hmdef
    have h1 := log_le_sub_one_of_pos (div_pos hv hm)
    have h2 := log_le_sub_one_of_pos (div_pos hε hm)
    rw [log_div hv.ne' hm.ne'] at h1
    rw [log_div hε.ne' hm.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 h0.le
    have h4 := mul_le_mul_of_nonneg_left h2 hθ.le
    have h5 : (1 - θ) * (v / m) + θ * (ε / m) = 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← hmdef, div_self hm.ne']
    linarith

theorem mix_self (θ : ℝ) : mix θ 1 1 = 0 := by
  unfold mix; split_ifs <;> simp [hfun]

/-- The derivative along a curve. -/
theorem hasDerivWithinAt_mix (hθ : 0 < θ) (hθ1 : θ ≤ 1) {f g : ℝ → ℝ} {f' g' t : ℝ} {S : Set ℝ}
    (hf : HasDerivWithinAt f f' S t) (hg : HasDerivWithinAt g g' S t) (hf0 : 0 < f t)
    (hg0 : 0 < g t) : HasDerivWithinAt (fun τ => mix θ (f τ) (g τ))
      ((1 - 1 / (1 + θ * (g t / f t - 1))) * (g' / g t - f' / f t)) S t := by
  have hm := mix_arg_pos hθ hθ1 hf0 hg0
  have h1 : 1 + θ * (g t / f t - 1) = ((1 - θ) * f t + θ * g t) / f t := by field_simp; ring
  rw [h1]
  unfold mix
  split_ifs with h
  · subst h
    have h2 := hf.div hg hg0.ne'
    have h3 : HasDerivWithinAt (fun τ => f τ / g τ - 1 - log (f τ / g τ)) _ S t :=
      (h2.sub_const 1).sub (h2.log (div_pos hf0 hg0).ne')
    unfold hfun
    refine h3.congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  · have h0 : 1 - θ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    refine (((((hf.const_mul (1 - θ)).add (hg.const_mul θ)).log hm.ne').sub
      ((hf.log hf0.ne').const_mul (1 - θ))).sub
      ((hg.log hg0.ne').const_mul θ)).div_const (1 - θ) |>.congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp
    ring

theorem continuousOn_mix (hθ : 0 < θ) (hθ1 : θ ≤ 1) {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {G : Set X} (hf : ContinuousOn f G) (hg : ContinuousOn g G) (hf0 : ∀ s ∈ G, 0 < f s)
    (hg0 : ∀ s ∈ G, 0 < g s) : ContinuousOn (fun s => mix θ (f s) (g s)) G := by
  unfold mix
  split_ifs with h
  · unfold hfun
    have h1 := hf.div hg fun s hs => (hg0 s hs).ne'
    exact (h1.sub continuousOn_const).sub
      (h1.log fun s hs => (div_pos (hf0 s hs) (hg0 s hs)).ne')
  · exact ((((((continuousOn_const.mul hf).add (continuousOn_const.mul hg)).log fun s hs =>
      (mix_arg_pos hθ hθ1 (hf0 s hs) (hg0 s hs)).ne')).sub
      (continuousOn_const.mul (hf.log fun s hs => (hf0 s hs).ne'))).sub
      (continuousOn_const.mul (hg.log fun s hs => (hg0 s hs).ne'))).div_const _

/-- **A bound on this term keeps `v` away from `0`.** -/
theorem mix_lower (hθ : 0 < θ) (hθ1 : θ ≤ 1) {l b : ℝ} (hl : 0 < l) (C : ℝ) :
    ∃ η > 0, ∀ v ε, 0 < v → l ≤ ε → ε ≤ b → mix θ v ε ≤ C → η ≤ v := by
  by_cases h : θ = 1
  · refine ⟨l * exp (-(C + 1)), mul_pos hl (exp_pos _), fun v ε hv hε hεb hC => ?_⟩
    have hε0 := hl.trans_le hε
    have h1 := div_pos hv hε0
    unfold mix at hC
    rw [ite_eq_left h] at hC
    unfold hfun at hC
    have h2 := (le_log_iff_exp_le h1).1 (by linarith : -(C + 1) ≤ log (v / ε))
    rw [le_div_iff₀ hε0] at h2
    refine le_trans ?_ h2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hε (exp_pos _).le
  · have h0 : 0 < 1 - θ := sub_pos.2 (hθ1.lt_of_ne h)
    refine ⟨exp ((log (θ * l) - θ * log b) / (1 - θ) - C), exp_pos _, fun v ε hv hε hεb hC => ?_⟩
    have hε0 := hl.trans_le hε
    unfold mix at hC
    rw [ite_eq_right h, div_le_iff₀ h0] at hC
    have h1 : log (θ * l) ≤ log ((1 - θ) * v + θ * ε) := by
      refine log_le_log (mul_pos hθ hl) ?_
      have := mul_le_mul_of_nonneg_left hε hθ.le
      have := mul_pos h0 hv
      linarith
    have h2 := mul_le_mul_of_nonneg_left (log_le_log hε0 hεb) hθ.le
    refine (le_log_iff_exp_le hv).1 ?_
    rw [sub_le_iff_le_add, div_le_iff₀ h0]
    linarith

end SIRS.VaccinatedNetwork
