module

public import SIRS.Stages.Decay

@[expose] public section

/-!
# Tools about functions of time

* `exists_oscillator`: the equation `ξ'' + D₁ ξ' + D₀ ξ = f` has a solution that starts at rest.
* `tendsto_of_loss`: if a function that is bounded below decreases at least at a fixed rate whenever
  `s` is away from `1`, and `s` is Lipschitz, then `s` tends to `1` (a form of Barbalat's lemma).
* `pos_of_deriv_ge`: `f' ≥ - c f` keeps `f` positive.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

/-- A linear equation of first order with a complex coefficient. -/
theorem exists_first_order (l : ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    ∃ w : ℝ → ℂ, w 0 = 0 ∧ ∀ t, HasDerivAt w (l * w t + f t) t := by
  have he : ∀ (a : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => Complex.exp (a * t))
      (Complex.exp (a * t) * a) t := fun a t => by
    have h1 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
    exact h1.cexp
  have hc : Continuous fun t : ℝ => Complex.exp (-l * t) * f t := by fun_prop
  refine ⟨fun t => Complex.exp (l * t) * ∫ τ in (0 : ℝ)..t, Complex.exp (-l * τ) * f τ, by simp,
    fun t => ?_⟩
  refine ((he l t).mul (hc.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
  have : Complex.exp (l * t) * (Complex.exp (-l * t) * f t) = f t := by
    rw [← mul_assoc, ← Complex.exp_add]; simp
  rw [this]
  ring

/-- A damped or undamped oscillator that starts at rest. -/
theorem exists_oscillator (D₁ D₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ η₁ η₀ : ℝ → ℝ, η₁ 0 = 0 ∧ η₀ 0 = 0 ∧ (∀ t, HasDerivAt η₀ (η₁ t) t) ∧
      ∀ t, HasDerivAt η₁ (f t - D₁ * η₁ t - D₀ * η₀ t) t := by
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l * l + D₁ * l + D₀ = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((D₁ : ℂ) ^ 2 - 4 * D₀) two_pos
    exact ⟨(s - D₁) / 2, by linear_combination hs / 4⟩
  obtain ⟨w₁, h10, h1⟩ := exists_first_order l (f := fun t => (f t : ℂ)) (by fun_prop)
  have hw₁ : Continuous w₁ := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  obtain ⟨w₂, h20, h2⟩ := exists_first_order (-D₁ - l) hw₁
  have hre : ∀ {w : ℝ → ℂ} {w' : ℂ} {t : ℝ}, HasDerivAt w w' t →
      HasDerivAt (fun t => (w t).re) w'.re t := fun h =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h)
  refine ⟨fun t => ((-D₁ - l) * w₂ t + w₁ t).re, fun t => (w₂ t).re, by simp [h10, h20],
    by simp [h20], fun t => hre (h2 t), fun t => ?_⟩
  refine (hre (((h2 t).const_mul (-D₁ - l)).add (h1 t))).congr_deriv ?_
  have h3 : (-D₁ - l) * ((-D₁ - l) * w₂ t + w₁ t) + (l * w₁ t + f t)
      = (f t : ℂ) - D₁ * ((-D₁ - l) * w₂ t + w₁ t) - D₀ * w₂ t := by
    linear_combination w₂ t * hl
  rw [h3]
  simp

/-- If `f' ≥ - c f` and `f` is positive at the start, it stays positive. -/
theorem pos_of_deriv_ge {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (h : ∀ t, 0 ≤ t → -c * f t ≤ f' t) (h0 : 0 < f 0) {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  have h1 := le_exp_of_deriv_le (t₀ := 0) (c := c) (a := 0) (fun t ht => (hf t ht).neg)
    (fun t ht => by have := h t ht; simp only [Pi.neg_apply]; linarith) ht
  have h2 := mul_pos h0 (Real.exp_pos (-c * (t - 0)))
  simp only [Pi.neg_apply] at h1
  linarith

/-- A function whose derivative is not positive decreases. -/
theorem le_of_deriv_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h : ∀ t, 0 ≤ t → f' t ≤ 0)
    {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') : f t' ≤ f t := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun τ hτ => (hf τ hτ).continuousWithinAt)
      (fun τ hτ => (hf τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ => h τ (interior_subset hτ)) ht (ht.trans htt) htt

/-- If `f' ≤ c` on `[t, t']`, then `f t' ≤ f t + c (t' - t)`. -/
theorem le_add_of_deriv_le {f f' : ℝ → ℝ} {c t t' : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (ht : 0 ≤ t) (htt : t ≤ t')
    (h : ∀ τ ∈ Icc t t', f' τ ≤ c) : f t' ≤ f t + c * (t' - t) := by
  have hd : ∀ τ ∈ Icc t t', HasDerivWithinAt (fun τ => f τ - c * τ) (f' τ - c) (Icc t t') τ :=
    fun τ hτ => by
      have h1 : Icc t t' ⊆ Ici 0 := fun x hx => ht.trans hx.1
      exact (((hf τ (h1 hτ)).mono h1).fun_sub
        ((hasDerivWithinAt_id τ (Icc t t')).const_mul c)).congr_deriv (by ring)
  have h1 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t t')
    (fun τ hτ => (hd τ hτ).continuousWithinAt)
    (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset)
    (fun τ hτ => by linarith [h τ (interior_subset hτ)]) (left_mem_Icc.2 htt) (right_mem_Icc.2 htt) htt
  simp only at h1
  linarith

/-- **Convergence from a loss.** -/
theorem tendsto_of_loss {V V' s s' : ℝ → ℝ} {L B : ℝ}
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (V' t) (Ici 0) t) (hV0 : ∀ t, 0 ≤ t → V' t ≤ 0)
    (hB : ∀ t, 0 ≤ t → B ≤ V t)
    (hs : ∀ t, 0 ≤ t → HasDerivWithinAt s (s' t) (Ici 0) t) (hL : ∀ t, 0 ≤ t → |s' t| ≤ L)
    (hloss : ∀ ε > 0, ∃ c > 0, ∀ t, 0 ≤ t → ε ≤ |s t - 1| → V' t ≤ -c) :
    Tendsto s atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  by_contra! h
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨c, hc, hloss⟩ := hloss (ε / 2) (by positivity)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 le_rfl)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ε / 2 / (L + 1) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hLτ : L * τ ≤ ε / 2 := by
    have : (L + 1) * τ = ε / 2 := by rw [hτ]; field_simp
    linarith
  -- from every time on, `V` loses `c τ` once more
  have hstep : ∀ n : ℕ, ∃ t, 0 ≤ t ∧ V t ≤ V 0 - n * (c * τ) := by
    intro n
    induction n with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, hVt⟩ := ih
      obtain ⟨t₁, ht₁, h1⟩ := h t
      have ht₁0 : 0 ≤ t₁ := ht.trans ht₁
      refine ⟨t₁ + τ, by linarith, ?_⟩
      have h2 : ∀ x ∈ Icc t₁ (t₁ + τ), V' x ≤ -c := fun x hx => by
        refine hloss x (ht₁0.trans hx.1) ?_
        have h3 : ‖s x - s t₁‖ ≤ L * ‖x - t₁‖ :=
          (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun y hy => hs y hy) (fun y hy => hL y hy) ht₁0 (ht₁0.trans hx.1)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx.1)] at h3
        have h4 : L * (x - t₁) ≤ L * τ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL0
        rw [Real.dist_eq] at h1
        have h5 := abs_sub_abs_le_abs_sub (s t₁ - 1) (s x - 1)
        have h6 : |s t₁ - 1 - (s x - 1)| = |s x - s t₁| := by
          rw [abs_sub_comm]; congr 1; ring
        rw [h6] at h5
        linarith
      have h3 := le_add_of_deriv_le hV ht₁0 (by linarith : t₁ ≤ t₁ + τ) h2
      have h4 := le_of_deriv_nonpos hV hV0 ht ht₁
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((V 0 - B) / (c * τ))
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨t, ht, h1⟩ := hstep n
  linarith [hB t ht]

end SIRS.VaccinatedStages
