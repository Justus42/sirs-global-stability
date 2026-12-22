module

public import SIRS.Demography.Fractions

@[expose] public section

/-!
# Three tools about functions of time

* `le_of_deriv_le`, `tendsto_zero_of_deriv_le`: `f' ≤ -c f + g` keeps `f` small if `g` is small, and
  `f` tends to zero if `g` does.
* `tendsto_deriv_zero`: **Barbalat's lemma** for a solution of `s' = F s` in a compact set. If a
  function of the state converges along the solution, then its derivative tends to zero.
* `tendsto_of_tendsto_zero`: in a compact set, a function `f` is close to `a` wherever `d` is close
  to zero, if `f = a` at all zeros of `d`.
-/

open Set Filter Topology

namespace SIRS

/-- If `f' ≤ -c f + c a` from the time `t₀` on, then `f - a` decays at least like `exp (-c t)`. -/
theorem le_exp_of_deriv_le {f f' : ℝ → ℝ} {c a t₀ : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivWithinAt f (f' t) (Ici t₀) t)
    (h : ∀ t, t₀ ≤ t → f' t ≤ -c * f t + c * a) {t : ℝ} (ht : t₀ ≤ t) :
    f t ≤ a + (f t₀ - a) * Real.exp (-c * (t - t₀)) := by
  have he : ∀ τ, HasDerivAt (fun τ => Real.exp (c * (τ - t₀))) (Real.exp (c * (τ - t₀)) * c) τ :=
    fun τ => by simpa using (((hasDerivAt_id τ).sub_const t₀).const_mul c).exp
  have hd : ∀ τ, t₀ ≤ τ → HasDerivWithinAt (fun τ => (f τ - a) * Real.exp (c * (τ - t₀)))
      (f' τ * Real.exp (c * (τ - t₀)) + (f τ - a) * (Real.exp (c * (τ - t₀)) * c)) (Ici t₀) τ :=
    fun τ hτ => ((hf τ hτ).sub_const a).mul (he τ).hasDerivWithinAt
  have hanti : AntitoneOn (fun τ => (f τ - a) * Real.exp (c * (τ - t₀))) (Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun τ hτ => (hd τ hτ).continuousWithinAt)
      (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
    have h1 := mul_le_mul_of_nonneg_right (h τ (interior_subset hτ))
      (Real.exp_pos (c * (τ - t₀))).le
    linarith
  have h1 := hanti self_mem_Ici ht ht
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * (t - t₀))).le
  rw [mul_assoc, ← Real.exp_add, show c * (t - t₀) + -c * (t - t₀) = 0 by ring, Real.exp_zero,
    mul_one] at h2
  linarith

/-- If `f' ≤ -c f + g`, `f ≤ a` at the start and `g ≤ c a` always, then `f ≤ a` always. -/
theorem le_of_deriv_le {f f' : ℝ → ℝ} {c a : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (h : ∀ t, 0 ≤ t → f' t ≤ -c * f t + c * a) (h0 : f 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) : f t ≤ a := by
  have h1 := le_exp_of_deriv_le hf h ht
  have h2 := mul_nonneg (sub_nonneg.2 h0) (Real.exp_pos (-c * (t - 0))).le
  linarith

/-- If `0 ≤ f`, `f' ≤ -c f + g` with `c > 0` and `g → 0`, then `f → 0`. -/
theorem tendsto_zero_of_deriv_le {f f' g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (h : ∀ t, 0 ≤ t → f' t ≤ -c * f t + g t) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ t in atTop, g t < c * (ε / 2) := hg.eventually_lt_const (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 0))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  have h2 : ∀ t, T ≤ t → f t ≤ ε / 2 + (f T - ε / 2) * Real.exp (-c * (t - T)) := fun t ht =>
    le_exp_of_deriv_le (fun τ hτ => (hf τ (hT0.trans hτ)).mono (Ici_subset_Ici.2 hT0))
      (fun τ hτ => (h τ (hT0.trans hτ)).trans (by linarith [(hT τ hτ).1])) ht
  have h3 : Tendsto (fun t => ε / 2 + (f T - ε / 2) * Real.exp (-c * (t - T))) atTop
      (𝓝 (ε / 2 + (f T - ε / 2) * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_))
    exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (by linarith)
  obtain ⟨T', hT'⟩ := eventually_atTop.1
    ((h3.eventually_lt_const (show _ < ε by linarith)).and (eventually_ge_atTop T))
  refine ⟨T', fun t ht => ?_⟩
  obtain ⟨h4, h5⟩ := hT' t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 t (hT0.trans h5))]
  exact (h2 t h5).trans_lt h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

/-- **Barbalat's lemma** along a solution `u` in a compact set `K`: if `g (u t)` converges and its
derivative is `d (u t)` with `d` continuous on `K`, then `d (u t)` tends to zero. -/
theorem tendsto_deriv_zero (hF : Continuous F) {u : ℝ → E} (hu : Solves F u) {K : Set E}
    (hK : IsCompact K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (huK : ∀ t, t₀ ≤ t → u t ∈ K) {g d : E → ℝ}
    (hd : ContinuousOn d K)
    (hg : ∀ t, t₀ ≤ t → HasDerivWithinAt (fun τ => g (u τ)) (d (u t)) (Ici t₀) t) {l : ℝ}
    (hl : Tendsto (fun t => g (u t)) atTop (𝓝 l)) : Tendsto (fun t => d (u t)) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ (huK t₀ le_rfl))
  -- `u` is Lipschitz, so `d (u t)` is uniformly continuous
  have hlip : ∀ s, t₀ ≤ s → ∀ t, t₀ ≤ t → ‖u t - u s‖ ≤ L * ‖t - s‖ := fun s hs t ht =>
    (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hu τ (ht₀.trans hτ)).mono (Ici_subset_Ici.2 ht₀))
      (fun τ hτ => hL _ (huK τ hτ)) hs ht
  have hunif := hK.uniformContinuousOn_of_continuous hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, h1⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (half_pos hε)
  -- on an interval of length `a` the derivative changes by less than `ε / 2`
  let a : ℝ := η / (L + 1)
  have ha : 0 < a := div_pos hη (by linarith)
  have h2 : ∀ s, t₀ ≤ s → ∀ t ∈ Icc s (s + a), |d (u t) - d (u s)| < ε / 2 := fun s hs t ht => by
    refine h1 _ (huK t (hs.trans ht.1)) _ (huK s hs) ?_
    rw [dist_eq_norm]
    refine (hlip s hs t (hs.trans ht.1)).trans_lt ?_
    rw [Real.norm_of_nonneg (sub_nonneg.2 ht.1)]
    have h3 : L * (t - s) ≤ L * a := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL0
    have h4 : (L + 1) * a = η := mul_div_cancel₀ _ (by linarith : L + 1 ≠ 0)
    linarith
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hl (ε * a / 4) (by positivity)
  refine ⟨max T t₀, fun s hs => ?_⟩
  have hs0 : t₀ ≤ s := (le_max_right _ _).trans hs
  have hsT : T ≤ s := (le_max_left _ _).trans hs
  rw [Real.dist_eq, sub_zero]
  by_contra! hbig
  -- compare `g (u t)` with the straight line of slope `d (u s)`
  have h3 : ‖(g (u (s + a)) - d (u s) * (s + a)) - (g (u s) - d (u s) * s)‖ ≤ ε / 2 * ‖s + a - s‖ :=
    (convex_Icc s (s + a)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => g (u t) - d (u s) * t) (f' := fun t => d (u t) - d (u s))
      (fun t ht => by
        have h4 := ((hg t (hs0.trans ht.1)).mono
          (fun τ hτ => hs0.trans hτ.1 : Icc s (s + a) ⊆ Ici t₀)).sub
          ((hasDerivWithinAt_id t (Icc s (s + a))).const_mul (d (u s)))
        exact h4.congr_deriv (by simp))
      (fun t ht => (h2 s hs0 t ht).le) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  rw [add_sub_cancel_left, Real.norm_of_nonneg ha.le, Real.norm_eq_abs] at h3
  have h4 := hT s hsT
  have h5 := hT (s + a) (by linarith)
  rw [Real.dist_eq] at h4 h5
  have h6 : |d (u s)| * a = |d (u s) * a| := by rw [abs_mul, abs_of_pos ha]
  have h7 : |d (u s) * a| < ε * a := by
    rw [abs_le] at h3
    rw [abs_lt] at h4 h5 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have h8 := mul_le_mul_of_nonneg_right hbig ha.le
  linarith

omit [NormedSpace ℝ E] in
/-- In a compact set, `f` is close to `a` wherever `d` is close to zero, if `f = a` at all zeros of
`d`. -/
theorem tendsto_of_tendsto_zero {K : Set E} (hK : IsCompact K) {f d : E → ℝ}
    (hf : ContinuousOn f K) (hd : ContinuousOn d K) {a : ℝ} (h : ∀ s ∈ K, d s = 0 → f s = a) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ s ∈ K, |d s| < η → |f s - a| < ε := by
  -- on the compact set where `|f - a| ≥ ε` the function `|d|` has a positive minimum
  have hf' : ContinuousOn (fun s => |f s - a|) K := (hf.sub continuousOn_const).abs
  have hS : IsCompact (K ∩ (fun s => |f s - a|) ⁻¹' Ici ε) :=
    hK.of_isClosed_subset (hf'.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici)
      inter_subset_left
  rcases (K ∩ (fun s => |f s - a|) ⁻¹' Ici ε).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    by_contra! hcon
    exact (hempty.subset ⟨hs, hcon⟩).elim
  · obtain ⟨s₀, hs₀, hmin⟩ := hS.exists_isMinOn hne (hd.abs.mono inter_subset_left)
    refine ⟨|d s₀|, abs_pos.2 fun h0 => ?_, fun s hs hlt => ?_⟩
    · have h1 : ε ≤ |f s₀ - a| := hs₀.2
      rw [h s₀ hs₀.1 h0, sub_self, abs_zero] at h1
      linarith
    · by_contra! hcon
      exact absurd (hmin ⟨hs, hcon⟩) (not_le.2 hlt)

end SIRS
