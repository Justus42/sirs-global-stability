module

public import SIRS.AgeStructure.Balance

@[expose] public section

/-!
# The pressure as a function of time

`Flow` collects what a solution of the model says about its pressure `J t` and about the shares `x t a`,
`y t a` of the infected and immune of age `a` at time `t`. If `g ≤ 2 * w` and `J₀` is a pressure that
reproduces itself, then `J` tends to `J₀` once it is positive at some time `t ≥ T` (`Flow.log_small`), and the
shares tend to those of the cohort with pressure `J₀` (`Flow.shares_close`).

The idea: `|log (J t / J₀)|` is smaller than its maximum over the last `T` units of time, by `Compare`. If its
upper limit `d` were positive, a limit of the pressures over windows of length `T` would attain `d` at the
end of the window, although it does not exceed `d` before. The limit exists by the theorem of Arzelà and
Ascoli.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- The pressure `J` of a solution, and the shares `x`, `y` of the infected and the immune. -/
structure Flow (T N : ℝ) (g w b H J : ℝ → ℝ) (x y : ℝ → ℝ → ℝ) : Prop where
  J_nonneg : ∀ t > 0, 0 ≤ J t
  J_le : ∀ t > 0, J t ≤ N
  uniform : ∀ η > 0, ∃ δ > 0, ∀ t > 0, ∀ ε ∈ Ico 0 δ, |J (t + ε) - J t| ≤ η
  cohort : ∀ a ∈ Ioo 0 T, ∀ t > a, Cohort g w (fun τ => J (t - a + τ) * b τ) a
    (fun τ => x (t - a + τ) τ) (fun τ => y (t - a + τ) τ)
  integrable : ∀ t > 0, IntervalIntegrable (fun a => H a * x t a) volume 0 T
  pressure : ∀ t > 0, ∫ a in 0..T, H a * x t a = J t

theorem Sys.congr_pressure {g w l l' : ℝ → ℝ} {T : ℝ} {i r : ℝ → ℝ} (h : Cohort g w l T i r)
    (e : ∀ t ∈ Ioo 0 T, l t = l' t) : Cohort g w l' T i r :=
  ⟨h.x_zero, h.y_zero, h.dx.congr' (ae_of_all _ fun t ht => by rw [e t ht]), h.dy⟩

theorem sysBound_mono {C a T : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ a) (h : a ≤ T) : sysBound C a ≤ sysBound C T := by
  refine Real.sqrt_le_sqrt (mul_le_mul h (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (h0.trans h))
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem abs_log_lt {J₀ Q m : ℝ} (h0 : 0 < J₀) (h1 : Real.exp (-m) * J₀ < Q) (h2 : Q < Real.exp m * J₀) :
    |Real.log (Q / J₀)| < m := by
  have hQ : 0 < Q := (mul_pos (Real.exp_pos _) h0).trans h1
  have hq : 0 < Q / J₀ := div_pos hQ h0
  exact abs_lt.2 ⟨(Real.lt_log_iff_exp_lt hq).2 ((lt_div_iff₀ h0).2 h1),
    (Real.log_lt_iff_lt_exp hq).2 ((div_lt_iff₀ h0).2 h2)⟩

namespace Setting

variable {C T ℓ : ℝ} {g w b H : ℝ → ℝ}

/-- Integration against `H` preserves strict inequalities, version for integrable functions. -/
theorem integral_lt' (S : Setting C T ℓ g w b H) {f₁ f₂ : ℝ → ℝ} {c : ℝ} (hc : c < T)
    (h1 : IntervalIntegrable (fun t => H t * f₁ t) volume 0 T)
    (h2 : IntervalIntegrable (fun t => H t * f₂ t) volume 0 T) (hle : ∀ t ∈ Ioo 0 T, f₁ t ≤ f₂ t)
    (hlt : ∀ t ∈ Ioo 0 T, c < t → f₁ t < f₂ t) :
    ∫ t in 0..T, H t * f₁ t < ∫ t in 0..T, H t * f₂ t := by
  obtain ⟨c', hc', hpos⟩ := S.H_pos
  set e := max c c' with he
  have heT : e < T := max_lt hc hc'.2
  have he0 : 0 ≤ e := hc'.1.trans (le_max_right _ _)
  rw [← sub_pos, ← intervalIntegral.integral_sub h2 h1]
  have hi := h2.sub h1
  have hsub : uIcc e T ⊆ uIcc 0 T := by
    rw [uIcc_of_le heT.le, uIcc_of_le S.T_pos.le]; exact Icc_subset_Icc_left he0
  have hsub' : uIcc 0 e ⊆ uIcc 0 T := by
    rw [uIcc_of_le he0, uIcc_of_le S.T_pos.le]; exact Icc_subset_Icc_right heT.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hsub') (hi.mono_set hsub)]
  refine add_pos_of_nonneg_of_pos ?_ ?_
  · rw [intervalIntegral.integral_of_le he0, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
    have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans heT⟩
    rw [← mul_sub]; exact mul_nonneg (S.H_nonneg t ht') (sub_nonneg.2 (hle t ht'))
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi.mono_set hsub) (fun t ht => ?_) heT
    rw [← mul_sub]
    exact mul_pos (hpos t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩)
      (sub_pos.2 (hlt t ⟨he0.trans_lt ht.1, ht.2⟩ ((le_max_left _ _).trans_lt ht.1)))

/-- The comparison for a pressure `J₀ * exp (u θ)` that depends on the time `θ` before now. -/
theorem compare_window (S : Setting C T ℓ g w b H) (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t)
    {J₀ m : ℝ} (h0 : 0 < J₀) (hm : 0 < m) {i r : ℝ → ℝ} (hi : Cohort g w (fun t => J₀ * b t) T i r)
    (e : ∫ t in 0..T, H t * i t = J₀) {u : ℝ → ℝ} (hu : Measurable u) (hum : ∀ θ, |u θ| ≤ m) {ξ : ℝ → ℝ}
    (hξ : ∀ a ∈ Ioo 0 T, ∃ i' r', Cohort g w (fun τ => J₀ * Real.exp (u (τ - a)) * b τ) a i' r' ∧ i' a = ξ a)
    (hint : IntervalIntegrable (fun t => H t * ξ t) volume 0 T) :
    Real.exp (-m) * J₀ < ∫ t in 0..T, H t * ξ t ∧ ∫ t in 0..T, H t * ξ t < Real.exp m * J₀ := by
  have h1 : (1 : ℝ) ≤ max J₀ 1 := le_max_right _ _
  have key : ∀ a ∈ Ioo 0 T, Real.exp (-m) * i a < ξ a ∧ ξ a < Real.exp m * i a := by
    intro a ha
    obtain ⟨i', r', hc, hv⟩ := hξ a ha
    rw [← hv]
    have hsub : ∀ {t}, t ∈ Ioo 0 a → t ∈ Ioo 0 T := fun ht => ⟨ht.1, ht.2.trans ha.2⟩
    exact compare (u := fun τ => u (τ - a)) ha.1.le hm (mul_pos h0 S.ℓ_pos) (S.up S.hg h1) (S.up S.hw h1)
      (S.rate h0.le (le_max_left _ _) h1) (hu.comp (measurable_id.sub_const a)) (fun τ => hum _)
      (hslow.mono fun t ht hta => ht (hsub hta))
      (ae_of_all _ fun t ht => mul_le_mul_of_nonneg_left (S.low t (hsub ht)) h0.le)
      (hi.mono ⟨ha.1.le, ha.2.le⟩) (hc.congr_pressure fun t _ => by ring) ⟨ha.1, le_rfl⟩
  have hic := hi.dx.continuousOn S.T_pos.le
  have ec : ∀ c : ℝ, ∫ t in 0..T, H t * (c * i t) = c * J₀ := fun c => by
    rw [← e, ← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  constructor
  · rw [← ec]
    exact S.integral_lt' S.T_pos (S.int_mul (hic.const_mul _)) hint (fun t ht => (key t ht).1.le)
      fun t ht _ => (key t ht).1
  · rw [← ec]
    exact S.integral_lt' S.T_pos hint (S.int_mul (hic.const_mul _)) (fun t ht => (key t ht).2.le)
      fun t ht _ => (key t ht).2

end Setting

namespace Flow

variable {C T ℓ N : ℝ} {g w b H J : ℝ → ℝ} {x y : ℝ → ℝ → ℝ}

theorem continuousOn (F : Flow T N g w b H J x y) : ContinuousOn J (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun η hη => ?_)
  obtain ⟨δ, hδ, h⟩ := F.uniform (η / 2) (by linarith)
  refine ⟨min δ t, lt_min hδ ht', fun {s} hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have h1 := hs.trans_le (min_le_left _ _)
  have h2 := hs.trans_le (min_le_right _ _)
  rcases le_total t s with h3 | h3
  · rw [abs_of_nonneg (sub_nonneg.2 h3)] at h1
    have := h t ht' (s - t) ⟨by linarith, h1⟩
    rw [add_sub_cancel] at this; linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3)] at h1 h2
    have := h s (by linarith) (t - s) ⟨by linarith, h1⟩
    rw [add_sub_cancel] at this
    rw [abs_sub_comm]; linarith

theorem N_nonneg (F : Flow T N g w b H J x y) : 0 ≤ N :=
  (F.J_nonneg 1 one_pos).trans (F.J_le 1 one_pos)

/-- The pressure over the window of length `T` that ends at time `t`. -/
noncomputable def window (T : ℝ) (hT : -T ≤ 0) (J : ℝ → ℝ) (t θ : ℝ) : ℝ := J (t + projIcc (-T) 0 hT θ)

theorem window_eq {hT : -T ≤ 0} {t θ : ℝ} (h : θ ∈ Icc (-T) 0) : window T hT J t θ = J (t + θ) := by
  rw [window, projIcc_of_mem hT h]

theorem window_pos {hT : -T ≤ 0} {t : ℝ} (ht : T < t) (θ : ℝ) : 0 < t + projIcc (-T) 0 hT θ := by
  linarith [(projIcc (-T) 0 hT θ).2.1]

theorem window_continuous (F : Flow T N g w b H J x y) {hT : -T ≤ 0} {t : ℝ} (ht : T < t) :
    Continuous (window T hT J t) :=
  F.continuousOn.comp_continuous
    (continuous_const.add (continuous_subtypeVal.comp continuous_projIcc)) fun θ => window_pos ht θ

/-- A pressure over a window times the susceptibility is a rate. -/
theorem rate_window (S : Setting C T ℓ g w b H) {v : ℝ → ℝ} (hv : Continuous v) (a : ℝ)
    (h0 : ∀ θ, 0 ≤ v θ) (hN : ∀ θ, v θ ≤ N) : Rate (C * max N 1) (fun τ => v (τ - a) * b τ) :=
  ⟨(hv.measurable.comp (measurable_id.sub_const a)).mul S.hb.measurable,
    fun τ => mul_nonneg (h0 _) (S.hb.nonneg τ), fun τ => by
      rw [mul_comm]
      exact mul_le_mul (S.hb.le τ) ((hN _).trans (le_max_left _ _)) (h0 _) S.C_nonneg⟩

/-- The cohort of age `a` at time `t`, with the pressure written over the window. -/
theorem cohort_window (F : Flow T N g w b H J x y) {hT : -T ≤ 0} {t : ℝ} (ht : T < t) {a : ℝ}
    (ha : a ∈ Ioo 0 T) : Cohort g w (fun τ => window T hT J t (τ - a) * b τ) a
      (fun τ => x (t - a + τ) τ) (fun τ => y (t - a + τ) τ) :=
  (F.cohort a ha t (ha.2.trans ht)).congr_pressure fun τ hτ => by
    rw [window_eq ⟨by linarith [hτ.1, ha.2], by linarith [hτ.2]⟩]; congr 2; ring

theorem rate_J (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H) {hT : -T ≤ 0} {t : ℝ} (ht : T < t)
    (a : ℝ) : Rate (C * max N 1) (fun τ => window T hT J t (τ - a) * b τ) :=
  rate_window S (F.window_continuous ht) a (fun θ => F.J_nonneg _ (window_pos ht θ))
    fun θ => F.J_le _ (window_pos ht θ)

/-! ### Persistence -/

theorem x_nonneg (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H) {t : ℝ} (ht : T < t) {a : ℝ}
    (ha : a ∈ Ioo 0 T) : 0 ≤ x t a ∧ 0 ≤ y t a ∧ x t a + y t a ≤ 1 := by
  have hT : -T ≤ 0 := by linarith [S.T_pos]
  have h1 : (1 : ℝ) ≤ max N 1 := le_max_right _ _
  have := (F.cohort_window (hT := hT) ht ha).shares_nonneg (S.up S.hg h1) (S.up S.hw h1) (F.rate_J S ht a)
    ⟨ha.1.le, le_rfl⟩
  rw [sub_add_cancel] at this
  exact ⟨this.1, this.2.1, by linarith [this.2.2]⟩

/-- Pressure at time `t₀` infects somebody who infects others later on. -/
theorem pos_step (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H) {t₀ t : ℝ} (ht0 : 0 < t₀)
    (htT : T < t) (hJ : 0 < J t₀) (ht : t ∈ Ioo t₀ (t₀ + T)) : 0 < J t := by
  have hT : -T ≤ 0 := by linarith [S.T_pos]
  have hT0 := S.T_pos
  have h1 : (1 : ℝ) ≤ max N 1 := le_max_right _ _
  obtain ⟨δ, hδ, hu⟩ := F.uniform (J t₀ / 2) (by linarith)
  have hx : ∀ a ∈ Ioo 0 T, t - t₀ < a → 0 < x t a := by
    intro a ha hta
    have hc := F.cohort_window (hT := hT) htT ha
    have hg := S.up S.hg h1
    have hw := S.up S.hw h1
    have hl := F.rate_J S (hT := hT) htT a
    set C' := C * max N 1
    set f : ℝ → ℝ := fun τ => x (t - a + τ) τ with hf
    have hfa : f a = x t a := by simp only [hf]; rw [sub_add_cancel]
    rw [← hfa]
    refine lt_of_le_of_ne (hc.shares_nonneg hg hw hl ⟨ha.1.le, le_rfl⟩).1 (Ne.symm fun hz => ?_)
    -- nobody was infected at any earlier age
    have hzero : ∀ τ ∈ Icc 0 a, f τ = 0 := by
      intro τ hτ
      by_contra hne
      have hpos := lt_of_le_of_ne (hc.shares_nonneg hg hw hl hτ).1 (Ne.symm hne)
      refine (((hc.dx.mono hτ.1 hτ.2 le_rfl).pos_of_pos hτ.2 (K := C') (ae_of_all _ fun z hz => ?_) hpos)).ne' hz
      have hz' : z ∈ Icc 0 a := ⟨hτ.1.trans hz.1.le, hz.2.le⟩
      obtain ⟨n1, -, n3⟩ := hc.shares_nonneg hg hw hl hz'
      have n4 := mul_nonneg (hl.nonneg z) n3
      have n5 := mul_le_mul_of_nonneg_right (hg.le z) n1
      linarith
    -- but there was pressure right after time `t₀`
    set a₀ := t₀ - t + a with ha₀
    have ha00 : 0 < a₀ := by linarith
    have haa : a₀ < min a (a₀ + δ) := lt_min (by linarith [ht.1]) (by linarith)
    obtain ⟨τ, hτ, hd⟩ := exists_of_ae haa (P := fun τ => HasDerivAt f _ τ) (by
      filter_upwards [hc.dx.2] with τ h2 hτ
      exact h2 ⟨ha00.trans hτ.1, hτ.2.trans_le (min_le_left _ _)⟩)
    have hτa : τ ∈ Ioo 0 a := ⟨ha00.trans hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    have h2 := hd.unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
      (mem_of_superset (Ioo_mem_nhds hτa.1 hτa.2) fun z hz => hzero z (Ioo_subset_Icc_self hz)))
    have h3 : f τ = 0 := hzero τ (Ioo_subset_Icc_self hτa)
    have hs := hc.sus_pos hg hw hl (Ioo_subset_Icc_self hτa)
    have hJτ : 0 < window T hT J t (τ - a) := by
      rw [window_eq ⟨by linarith [hτa.1, ha.2], by linarith [hτa.2]⟩]
      have h4 := hu t₀ ht0 (τ - a₀) ⟨by linarith [hτ.1], by linarith [hτ.2.trans_le (min_le_right a (a₀ + δ))]⟩
      rw [show t₀ + (τ - a₀) = t + (τ - a) by rw [ha₀]; ring] at h4
      linarith [(abs_le.1 h4).1]
    have hbτ := S.ℓ_pos.trans_le (S.low τ ⟨hτa.1, hτa.2.trans ha.2⟩)
    have h5 := mul_pos (mul_pos hJτ hbτ) hs
    simp only [hf] at h2 h3 h5
    rw [h3] at h2 h5
    linarith
  have := S.integral_lt' (f₁ := fun _ => 0) (f₂ := x t) (c := t - t₀) (by linarith [ht.2]) (by simp)
    (F.integrable t (hT0.trans htT)) (fun a ha => (F.x_nonneg S htT ha).1) hx
  rw [F.pressure t (hT0.trans htT)] at this
  simpa only [mul_zero, intervalIntegral.integral_zero] using this

/-- Pressure at any time `t₀ > 0` leads to pressure at a time after `T`. -/
theorem exists_late (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H) {t₀ : ℝ} (h0 : 0 < t₀)
    (hJ : 0 < J t₀) : ∃ t ≥ T, 0 < J t := by
  have hT0 := S.T_pos
  have h1 : max t₀ T < t₀ + T := max_lt (by linarith) (by linarith)
  obtain ⟨t, h2, h3⟩ := exists_between h1
  have h4 := (le_max_right t₀ T).trans_lt h2
  exact ⟨t, h4.le, F.pos_step S h0 h4 hJ ⟨(le_max_left _ _).trans_lt h2, h3⟩⟩

/-- Once the pressure is positive at a time `t₀ ≥ T`, it stays positive. -/
theorem persists (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H) {t₀ : ℝ} (h0 : T ≤ t₀)
    (hJ : 0 < J t₀) : ∀ t ≥ t₀, 0 < J t := by
  have hT0 := S.T_pos
  have key : ∀ n : ℕ, ∀ t, t₀ ≤ t → t ≤ t₀ + n * (T / 2) → 0 < J t := by
    intro n
    induction n with
    | zero =>
      intro t h1 h2
      have : t = t₀ := by simp only [Nat.cast_zero, zero_mul, add_zero] at h2; linarith
      rw [this]; exact hJ
    | succ n ih =>
      intro t h1 h2
      push_cast at h2
      rcases le_or_gt t (t₀ + n * (T / 2)) with h3 | h3
      · exact ih t h1 h3
      · have hn : 0 ≤ n * (T / 2) := by positivity
        exact F.pos_step S (by linarith) (by linarith) (ih (t₀ + n * (T / 2)) (by linarith) le_rfl) ⟨h3, by linarith⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - t₀) / (T / 2))
  rw [div_le_iff₀ (by linarith)] at hn
  exact key n t ht (by linarith)

/-! ### Convergence -/

section convergence

variable {J₀ : ℝ} {i r : ℝ → ℝ}

/-- `|log (J / J₀)|` is smaller than its bound over the last `T` units of time. -/
theorem log_lt (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H)
    (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t) (h0 : 0 < J₀) (hi : Cohort g w (fun t => J₀ * b t) T i r)
    (e : ∫ t in 0..T, H t * i t = J₀) {m t : ℝ} (hm : 0 < m) (ht : T < t)
    (hpos : ∀ s ∈ Icc (t - T) t, 0 < J s) (hle : ∀ s ∈ Icc (t - T) t, |Real.log (J s / J₀)| ≤ m) :
    |Real.log (J t / J₀)| < m := by
  have hT : -T ≤ 0 := by linarith [S.T_pos]
  have hmem : ∀ θ, t + (projIcc (-T) 0 hT θ : ℝ) ∈ Icc (t - T) t := fun θ => by
    have := (projIcc (-T) 0 hT θ).2
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have ht0 := S.T_pos.trans ht
  have := S.compare_window hslow h0 hm hi e (u := fun θ => Real.log (window T hT J t θ / J₀))
    ((F.window_continuous ht).measurable.div_const J₀).log (fun θ => hle _ (hmem θ)) (ξ := x t)
    (fun a ha => ⟨_, _, (F.cohort_window (hT := hT) ht ha).congr_pressure fun τ _ => by
      have h2 : 0 < window T hT J t (τ - a) := hpos _ (hmem _)
      rw [Real.exp_log (div_pos h2 h0)]; field_simp, by simp only [sub_add_cancel]⟩)
    (F.integrable t ht0)
  rw [F.pressure t ht0] at this
  exact abs_log_lt h0 this.1 this.2

/-- `|log (J / J₀)|` stays bounded. -/
theorem log_bounded (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H)
    (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t) (h0 : 0 < J₀) (hi : Cohort g w (fun t => J₀ * b t) T i r)
    (e : ∫ t in 0..T, H t * i t = J₀) {t₁ : ℝ} (h1 : T ≤ t₁) (hpos : ∀ t ≥ t₁, 0 < J t) :
    ∃ m, 0 < m ∧ ∀ t ≥ t₁, |Real.log (J t / J₀)| ≤ m := by
  have hT0 := S.T_pos
  have ht1 : 0 < t₁ := hT0.trans_le h1
  have hcont : ContinuousOn (fun t => |Real.log (J t / J₀)|) (Ici t₁) :=
    (((F.continuousOn.mono fun t ht => ht1.trans_le (mem_Ici.1 ht)).div_const J₀).log
      fun t ht => (div_pos (hpos t ht) h0).ne').abs
  obtain ⟨m₀, hm₀⟩ := (isCompact_Icc (a := t₁) (b := t₁ + T)).exists_bound_of_continuousOn
    (hcont.mono Icc_subset_Ici_self)
  set m := max m₀ 1
  have hm : 0 < m := lt_max_of_lt_right one_pos
  refine ⟨m, hm, fun t ht => ?_⟩
  by_contra hcon
  have hstart : ∀ s ∈ Icc t₁ (t₁ + T), |Real.log (J s / J₀)| ≤ m := fun s hs => by
    have := hm₀ s hs
    rw [Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_left _ _)
  set A := {s | t₁ ≤ s ∧ m < |Real.log (J s / J₀)|} with hA
  have hAne : A.Nonempty := ⟨t, ht, not_le.1 hcon⟩
  have hbd : BddBelow A := ⟨t₁, fun s hs => hs.1⟩
  set s₀ := sInf A
  have hs₀ : t₁ + T ≤ s₀ := le_csInf hAne fun s hs => by
    by_contra h2
    exact absurd (hstart s ⟨hs.1, (not_le.1 h2).le⟩) (not_le.2 hs.2)
  have hlt : ∀ s, t₁ ≤ s → s < s₀ → |Real.log (J s / J₀)| ≤ m := fun s h2 h3 => by
    by_contra h4
    exact absurd (csInf_le hbd ⟨h2, not_le.1 h4⟩) (not_le.2 h3)
  have hs1 : t₁ < s₀ := by linarith
  have hat := hcont.continuousAt (Ici_mem_nhds hs1)
  have hs₀m : |Real.log (J s₀ / J₀)| ≤ m := by
    refine le_of_tendsto (hat.mono_left (nhdsWithin_le_nhds (s := Iio s₀))) ?_
    filter_upwards [Ioo_mem_nhdsLT hs1] with s hs using hlt s hs.1.le hs.2
  have h5 := F.log_lt S hslow h0 hi e hm (by linarith : T < s₀) (fun s hs => hpos s (by linarith [hs.1]))
    fun s hs => by
      rcases hs.2.lt_or_eq with h6 | h6
      · exact hlt s (by linarith [hs.1]) h6
      · rw [h6]; exact hs₀m
  obtain ⟨z, hz, hball⟩ := Metric.eventually_nhds_iff.1 (hat.eventually (gt_mem_nhds h5))
  obtain ⟨s, hsA, hs⟩ := exists_lt_of_csInf_lt hAne (show s₀ < s₀ + z by linarith)
  have h7 : s₀ ≤ s := csInf_le hbd hsA
  have := hball (y := s) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  exact absurd this (not_lt.2 hsA.2.le)

/-- **Convergence of the pressure.** -/
theorem log_small (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H)
    (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t) (h0 : 0 < J₀) (hi : Cohort g w (fun t => J₀ * b t) T i r)
    (e : ∫ t in 0..T, H t * i t = J₀) {t₁ : ℝ} (h1 : T ≤ t₁) (hpos : ∀ t ≥ t₁, 0 < J t) :
    ∀ η > 0, ∃ t₂, ∀ t ≥ t₂, |Real.log (J t / J₀)| ≤ η := by
  have hT0 := S.T_pos
  have hT : -T ≤ 0 := by linarith
  obtain ⟨m, hm, hb⟩ := F.log_bounded S hslow h0 hi e h1 hpos
  set A := {d : ℝ | 0 ≤ d ∧ ∃ t₂, ∀ t ≥ t₂, |Real.log (J t / J₀)| ≤ d} with hA
  have hAne : A.Nonempty := ⟨m, hm.le, t₁, hb⟩
  have hbd : BddBelow A := ⟨0, fun d hd => hd.1⟩
  set d := sInf A with hd
  have hd0 : 0 ≤ d := le_csInf hAne fun d hd => hd.1
  suffices hdz : d = 0 by
    intro η hη
    obtain ⟨d', ⟨-, t₂, h2⟩, h3⟩ := exists_lt_of_csInf_lt hAne (show sInf A < η by rw [← hd, hdz]; exact hη)
    exact ⟨t₂, fun t ht => (h2 t ht).trans h3.le⟩
  by_contra hne
  have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hne)
  -- times at which the upper limit is almost attained
  have hseq : ∀ n : ℕ, ∃ t, t₁ + T + 1 ≤ t ∧ d - 1 / ((n : ℝ) + 1) < |Real.log (J t / J₀)| ∧
      ∀ s ≥ t - T, |Real.log (J s / J₀)| ≤ d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨d', ⟨-, t₂, h2⟩, h3⟩ := exists_lt_of_csInf_lt hAne (show sInf A < d + 1 / ((n : ℝ) + 1) by linarith)
    have h4 : ∃ t ≥ max (t₁ + T + 1) (t₂ + T), d - 1 / ((n : ℝ) + 1) < |Real.log (J t / J₀)| := by
      by_contra hcon
      push Not at hcon
      have h5 : 0 ≤ d - 1 / ((n : ℝ) + 1) := (abs_nonneg _).trans (hcon _ le_rfl)
      linarith [csInf_le hbd (show d - 1 / ((n : ℝ) + 1) ∈ A from ⟨h5, _, hcon⟩)]
    obtain ⟨t, ht, h5⟩ := h4
    exact ⟨t, (le_max_left _ _).trans ht, h5, fun s hs =>
      (h2 s (by linarith [(le_max_right (t₁ + T + 1) (t₂ + T)).trans ht])).trans h3.le⟩
  choose t ht htd hts using hseq
  have htT : ∀ n, T < t n := fun n => by linarith [ht n]
  -- a limit of the windows
  set j₀ := Real.exp (-m) * J₀ with hj₀
  have hj₀0 : 0 < j₀ := mul_pos (Real.exp_pos _) h0
  have hlow : ∀ s ≥ t₁, j₀ ≤ J s := fun s hs => by
    have h2 := (abs_le.1 (hb s hs)).1
    have h3 := (Real.le_log_iff_exp_le (div_pos (hpos s hs) h0)).1 h2
    exact (le_div_iff₀ h0).1 h3
  let W : ℕ → BoundedContinuousFunction (Icc (-T) 0) ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun θ => J (t n + θ),
      F.continuousOn.comp_continuous (continuous_const.add continuous_subtypeVal)
        fun θ => show 0 < t n + (θ : ℝ) by linarith [θ.2.1, htT n]⟩
  have hWv : ∀ n θ, W n θ = J (t n + θ) := fun n θ => rfl
  have hWm : ∀ n θ, W n θ ∈ Icc j₀ N := fun n θ =>
    ⟨hlow _ (by linarith [θ.2.1, ht n]), F.J_le _ (by linarith [θ.2.1, htT n])⟩
  have hcomp : IsCompact (closure (range W)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc j₀ N) isCompact_Icc _ ?_ ?_
    · rintro _ θ ⟨n, rfl⟩; exact hWm n θ
    · refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.2 fun η hη => ?_)
      obtain ⟨δ, hδ, hu⟩ := F.uniform (η / 2) (by linarith)
      refine ⟨δ, hδ, fun θ θ' hθ => ?_⟩
      rintro ⟨_, n, rfl⟩
      change dist (J (t n + θ)) (J (t n + θ')) < η
      rw [Subtype.dist_eq, Real.dist_eq] at hθ
      rw [Real.dist_eq]
      have p1 : 0 < t n + (θ : ℝ) := by linarith [θ.2.1, htT n]
      have p2 : 0 < t n + (θ' : ℝ) := by linarith [θ'.2.1, htT n]
      rcases le_total (θ : ℝ) θ' with h2 | h2
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)] at hθ
        have := hu _ p1 (θ' - θ) ⟨by linarith, hθ⟩
        rw [show t n + (θ : ℝ) + (θ' - θ) = t n + θ' by ring] at this
        rw [abs_sub_comm]; linarith
      · rw [abs_of_nonneg (sub_nonneg.2 h2)] at hθ
        have := hu _ p2 (θ - θ') ⟨by linarith, hθ⟩
        rw [show t n + (θ' : ℝ) + (θ - θ') = t n + θ by ring] at this
        linarith
  obtain ⟨v, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self (f := W) n)
  have hvθ : ∀ θ, Tendsto (fun n => W (φ n) θ) atTop (𝓝 (v θ)) := fun θ =>
    (((continuous_apply θ).comp BoundedContinuousFunction.continuous_coe).tendsto v).comp hlim
  have hvm : ∀ θ, v θ ∈ Icc j₀ N := fun θ =>
    isClosed_Icc.mem_of_tendsto (hvθ θ) (Eventually.of_forall fun n => hWm _ θ)
  have hinv : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hlogθ : ∀ θ, Tendsto (fun n => |Real.log (W (φ n) θ / J₀)|) atTop (𝓝 |Real.log (v θ / J₀)|) :=
    fun θ => (((hvθ θ).div_const J₀).log (div_pos (hj₀0.trans_le (hvm θ).1) h0).ne').abs
  have hvd : ∀ θ, |Real.log (v θ / J₀)| ≤ d := fun θ => by
    have h2 : Tendsto (fun n => d + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (d + 0)) := hinv.const_add d
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto (hlogθ θ) h2 (Eventually.of_forall fun n => hts _ _ (by linarith [θ.2.1]))
  -- the window that ends now
  let z0 : Icc (-T) 0 := ⟨0, hT, le_rfl⟩
  have hv0 : d ≤ |Real.log (v z0 / J₀)| := by
    have h2 : Tendsto (fun n => d - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (d - 0)) := hinv.const_sub d
    rw [sub_zero] at h2
    refine le_of_tendsto_of_tendsto h2 (hlogθ z0) (Eventually.of_forall fun n => ?_)
    have := (htd (φ n)).le
    simpa [hWv, z0] using this
  -- the cohorts of the limit
  set V : ℝ → ℝ := fun θ => v (projIcc (-T) 0 hT θ) with hV
  have hVc : Continuous V := v.continuous.comp continuous_projIcc
  have h1N : (1 : ℝ) ≤ max N 1 := le_max_right _ _
  have hg := S.up S.hg h1N
  have hw := S.up S.hw h1N
  have hVr : ∀ a, Rate (C * max N 1) (fun τ => V (τ - a) * b τ) := fun a =>
    rate_window S hVc a (fun θ => hj₀0.le.trans (hvm _).1) fun θ => (hvm _).2
  have hex : ∀ a, ∃ i' r', a ∈ Ioo 0 T → Cohort g w (fun τ => V (τ - a) * b τ) a i' r' := fun a => by
    by_cases ha : a ∈ Ioo 0 T
    · obtain ⟨i', r', h2⟩ := exists_cohort ha.1.le hg hw (hVr a); exact ⟨i', r', fun _ => h2⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose i' r' hc using hex
  have hxlim : ∀ a ∈ Ioo 0 T, Tendsto (fun n => x (t (φ n)) a) atTop (𝓝 (i' a a)) := by
    intro a ha
    rw [tendsto_iff_dist_tendsto_zero]
    have hz : Tendsto (fun n => sysBound (C * max N 1) a * (C * dist (W (φ n)) v)) atTop (𝓝 0) := by
      have := ((tendsto_iff_dist_tendsto_zero.1 hlim).const_mul C).const_mul (sysBound (C * max N 1) a)
      simpa using this
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hz
    have h2 := ((hc a ha).close (F.cohort_window (hT := hT) (htT (φ n)) ha) hg hw (hVr a)
      (F.rate_J S (htT (φ n)) a) (mul_nonneg S.C_nonneg (dist_nonneg (x := W (φ n)) (y := v))) (ae_of_all _ fun τ _ => ?_)
      (⟨ha.1.le, le_rfl⟩ : a ∈ Icc 0 a)).1
    · simp only [sub_add_cancel] at h2
      rw [Real.dist_eq]; exact h2
    · rw [← sub_mul, abs_mul, abs_of_nonneg (S.hb.nonneg τ), mul_comm]
      have h3 : dist (W (φ n) (projIcc (-T) 0 hT (τ - a))) (v (projIcc (-T) 0 hT (τ - a)))
          ≤ dist (W (φ n)) v := BoundedContinuousFunction.dist_coe_le_dist _
      exact mul_le_mul (S.hb.le τ) h3
        (abs_nonneg _) S.C_nonneg
  -- its pressure at the end of the window
  have hfm : ∀ n, AEStronglyMeasurable (fun a => H a * x (t (φ n)) a) (volume.restrict (uIoc 0 T)) :=
    fun n => (F.integrable _ (hT0.trans (htT _))).aestronglyMeasurable_restrict_uIoc
  have hae : ∀ᵐ a ∂volume.restrict (uIoc 0 T), a ∈ Ioo 0 T := by
    rw [uIoc_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc]; exact ae_restrict_mem measurableSet_Ioo
  have hbound : ∀ n, ∀ᵐ a ∂volume.restrict (uIoc 0 T), ‖H a * x (t (φ n)) a‖ ≤ |H a| := fun n => by
    filter_upwards [hae] with a ha
    obtain ⟨n1, n2, n3⟩ := F.x_nonneg S (htT (φ n)) ha
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg n1]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have hlimae : ∀ᵐ a ∂volume.restrict (uIoc 0 T),
      Tendsto (fun n => H a * x (t (φ n)) a) atTop (𝓝 (H a * i' a a)) := by
    filter_upwards [hae] with a ha using (hxlim a ha).const_mul _
  have hint : IntervalIntegrable (fun a => H a * i' a a) volume 0 T := by
    refine S.H_int.abs.mono_fun (aestronglyMeasurable_of_tendsto_ae _ hfm hlimae) ?_
    filter_upwards [hlimae, ae_all_iff.2 hbound] with a h2 h3
    rw [Real.norm_eq_abs |H a|, abs_abs]
    exact le_of_tendsto h2.norm (Eventually.of_forall h3)
  have hpress : ∫ a in 0..T, H a * i' a a = v z0 := by
    have h2 : Tendsto (fun n => ∫ a in 0..T, H a * x (t (φ n)) a) atTop (𝓝 (∫ a in 0..T, H a * i' a a)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun a => |H a|)
        (Eventually.of_forall hfm)
        (Eventually.of_forall fun n => (ae_restrict_iff' measurableSet_uIoc).1 (hbound n)) S.H_int.abs
        ((ae_restrict_iff' measurableSet_uIoc).1 hlimae)
    refine tendsto_nhds_unique h2 ((hvθ z0).congr fun n => ?_)
    rw [F.pressure _ (hT0.trans (htT _)), hWv]; simp [z0]
  have := S.compare_window hslow h0 hdpos hi e (u := fun θ => Real.log (V θ / J₀))
    (hVc.measurable.div_const J₀).log (fun θ => hvd _) (ξ := fun a => i' a a)
    (fun a ha => ⟨_, _, (hc a ha).congr_pressure fun τ _ => by
      have h2 : 0 < V (τ - a) := hj₀0.trans_le (hvm _).1
      rw [Real.exp_log (div_pos h2 h0)]; field_simp, rfl⟩) hint
  rw [hpress] at this
  exact absurd (abs_log_lt h0 this.1 this.2) (not_lt.2 hv0)

/-- **Convergence of the shares**, uniformly in age. -/
theorem shares_close (F : Flow T N g w b H J x y) (S : Setting C T ℓ g w b H)
    (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t) (h0 : 0 < J₀) (hi : Cohort g w (fun t => J₀ * b t) T i r)
    (e : ∫ t in 0..T, H t * i t = J₀) {t₁ : ℝ} (h1 : T ≤ t₁) (hpos : ∀ t ≥ t₁, 0 < J t) :
    ∀ η > 0, ∃ t₂ > T, ∀ t ≥ t₂, ∀ a ∈ Ioo 0 T, |x t a - i a| ≤ η ∧ |y t a - r a| ≤ η := by
  intro η hη
  have hT0 := S.T_pos
  have hT : -T ≤ 0 := by linarith
  set M := max N (max J₀ 1)
  have hM1 : (1 : ℝ) ≤ max N 1 := le_max_right _ _
  have hC := S.C_nonneg
  set C' := C * max (max N 1) (max J₀ 1) with hC'
  have hC0 : 0 ≤ C' := by positivity
  have up : ∀ {f q}, Rate (C * q) f → q ≤ max (max N 1) (max J₀ 1) → Rate C' f := fun hf hq =>
    ⟨hf.measurable, hf.nonneg, fun t => (hf.le t).trans (mul_le_mul_of_nonneg_left hq hC)⟩
  have hg := up (S.up S.hg hM1) (le_max_left _ _)
  have hw := up (S.up S.hw hM1) (le_max_left _ _)
  have hl := up (S.rate h0.le (le_max_left J₀ 1) (le_max_right _ _)) (le_max_right _ _)
  set K := sysBound C' T
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  -- the pressure is close to `J₀`
  have hJ : Tendsto (fun z : ℝ => J₀ * Real.exp z) (𝓝 0) (𝓝 J₀) := by
    have : Continuous fun z : ℝ => J₀ * Real.exp z := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨z, hz, hzb⟩ := Metric.tendsto_nhds_nhds.1 hJ (η / (K * C + 1)) (by positivity)
  obtain ⟨t₂, h2⟩ := F.log_small S hslow h0 hi e h1 hpos (z / 2) (by linarith)
  refine ⟨max t₁ t₂ + T + 1, by linarith [le_max_left t₁ t₂], fun t ht a ha => ?_⟩
  have htT : T < t := by linarith [le_max_left t₁ t₂]
  have hclose : ∀ s ≥ t - T, |J s - J₀| ≤ η / (K * C + 1) := fun s hs => by
    have hs1 : t₁ ≤ s := by linarith [le_max_left t₁ t₂]
    have hs2 : t₂ ≤ s := by linarith [le_max_right t₁ t₂]
    have := (hzb (x := Real.log (J s / J₀)) (by rw [Real.dist_eq, sub_zero]; linarith [h2 s hs2])).le
    rwa [Real.exp_log (div_pos (hpos s hs1) h0), mul_div_cancel₀ _ h0.ne', Real.dist_eq] at this
  have hε : 0 ≤ C * (η / (K * C + 1)) := by positivity
  have := (hi.mono ⟨ha.1.le, ha.2.le⟩).close (F.cohort_window (hT := hT) htT ha) hg hw hl
    (up (F.rate_J S htT a) (le_max_left _ _)) hε (ae_of_all _ fun τ _ => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (S.hb.nonneg τ), mul_comm]
      exact mul_le_mul (S.hb.le τ) (hclose _ (by linarith [(projIcc (-T) 0 hT (τ - a)).2.1]))
        (abs_nonneg _) hC) (⟨ha.1.le, le_rfl⟩ : a ∈ Icc 0 a)
  simp only [sub_add_cancel] at this
  have hfin : sysBound C' a * (C * (η / (K * C + 1))) ≤ η := by
    refine (mul_le_mul_of_nonneg_right (sysBound_mono hC0 ha.1.le ha.2.le) hε).trans ?_
    have h5 : K * (C * (η / (K * C + 1))) = K * C * η / (K * C + 1) := by ring
    change K * _ ≤ _
    rw [h5, div_le_iff₀ (by positivity)]; nlinarith
  exact ⟨this.1.trans hfin, this.2.trans hfin⟩

end convergence

end Flow

end SIRS.AgeStructure
