module

public import SIRS.FatalNetwork.Dini
public import SIRS.Demography.Fractions

@[expose] public section

/-!
# Linear equations with an input

A solution of `m' = -c * m + g` with `0 < c` stays small if the input `g` and the start are small
(`abs_le_of_filter`), and it tends to `0` if the input does (`tendsto_zero_of_filter`). The second form is for functions with
a left derivative bound (`LDini`).
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

/-- The left derivative of a function with a derivative on `[0, ∞)`. -/
theorem left_deriv {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivWithinAt f d (Ici 0) t) (ht : 0 < t) :
    HasDerivWithinAt f d (Iic t) t :=
  (h.hasDerivAt (Ici_mem_nhds ht)).hasDerivWithinAt

/-- The absolute value of a solution of `m' = -c * m + g`. -/
theorem LDini.abs_input {m : ℝ → ℝ} {c g t : ℝ} (h : HasDerivWithinAt m (-(c * m t) + g) (Iic t) t) :
    LDini (fun s => |m s|) t (-(c * |m t|) + |g|) := by
  rcases lt_trichotomy (m t) 0 with h0 | h0 | h0
  · have h1 : LDini (fun s => -m s) t (-(c * |m t|) + |g|) := by
      refine (of_deriv h.neg).mono ?_
      rw [abs_of_neg h0]; linarith [neg_abs_le g]
    exact h1.of_touch (Eventually.of_forall fun s => neg_le_abs _) (abs_of_neg h0)
  · -- compare with the slope of `|m|`
    rw [h0, mul_zero, neg_zero, zero_add] at h
    rw [h0, abs_zero, mul_zero, neg_zero, zero_add]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : 0 < t - s := sub_pos.2 hs
    simp only [h0, abs_zero, zero_sub]
    have h2 := abs_nonneg (m s)
    have h3 : 0 ≤ (t - s) * (|g| + ε) := by positivity
    linarith
  · have h1 : LDini m t (-(c * |m t|) + |g|) := by
      refine (of_deriv h).mono ?_
      rw [abs_of_pos h0]; linarith [le_abs_self g]
    exact h1.of_touch (Eventually.of_forall fun s => le_abs_self _) (abs_of_pos h0)

/-- If a function does not increase where it is positive, it stays nonpositive. -/
theorem nonpos_of_lDini {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (h0 : f a ≤ 0)
    (h : ∀ t, a < t → t ≤ b → 0 < f t → LDini f t 0) : f b ≤ 0 := by
  by_contra! hb
  let S : Set ℝ := Icc a b ∩ {s | f s ≤ 0}
  have hS : IsClosed S := isClosed_Icc.isClosed_le hf continuousOn_const
  have hbdd : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  have hm := hS.csSup_mem ⟨a, left_mem_Icc.2 hab, h0⟩ hbdd
  set m := sSup S
  have h1 : ∀ t, m < t → t ≤ b → 0 < f t := fun t ht htb => by
    by_contra! h2
    exact absurd (le_csSup hbdd ⟨⟨hm.1.1.trans ht.le, htb⟩, h2⟩) (not_le.2 ht)
  have h2 := le_of_lDini hm.1.2 (hf.mono (Icc_subset_Icc_left hm.1.1)) fun t ht htb =>
    h t (hm.1.1.trans_lt ht) htb (h1 t ht htb)
  exact absurd (h2.trans hm.2) (not_le.2 hb)

/-- **A bound for a linear equation with an input.** -/
theorem le_of_filter {f g : ℝ → ℝ} {c b T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (h0 : f 0 ≤ b) (hg : ∀ t, 0 < t → t ≤ T → g t ≤ c * b)
    (h : ∀ t, 0 < t → t ≤ T → LDini f t (-(c * f t) + g t)) : f T ≤ b := by
  refine sub_nonpos.1 (nonpos_of_lDini (f := fun t => f t - b) hT (hf.sub continuousOn_const)
    (sub_nonpos.2 h0) fun t ht htT hpos => ?_)
  have h1 := ((h t ht htT).add (LDini.const (t := t) (-b))).mono (d' := 0) (by
    have := mul_pos hc hpos
    linarith [hg t ht htT])
  exact h1.congr (Eventually.of_forall fun s => by ring) (by ring)

/-- The bound with the decay of the start: from some time on the function is below every number above `b`. -/
theorem eventually_le_of_filter {f g : ℝ → ℝ} {c b b' : ℝ} (hc : 0 < c) (hf : ContinuousOn f (Ici 0))
    (hg : ∀ᶠ t in atTop, g t ≤ c * b) (hb : b < b')
    (h : ∀ t, 0 < t → LDini f t (-(c * f t) + g t)) : ∀ᶠ t in atTop, f t < b' := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hg.and (eventually_ge_atTop 0))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  -- on `[T, ∞)` the function is below `b + (|f T - b|) * exp (-c * (t - T))`
  let φ : ℝ → ℝ := fun t => b + |f T - b| * Real.exp (-c * (t - T))
  have hφ : ∀ t, HasDerivAt φ (-c * (φ t - b)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => -c * (t - T)) (-c) t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul (-c)
    refine ((h1.exp.const_mul |f T - b|).const_add b).congr_deriv ?_
    simp only [φ]; ring
  have hle : ∀ t, T ≤ t → f t ≤ φ t := fun t ht => by
    refine sub_nonpos.1 (nonpos_of_lDini (f := fun t => f t - φ t) ht
      ((hf.mono fun s (hs : s ∈ Icc T t) => hT0.trans hs.1).sub fun s _ => (hφ s).continuousAt.continuousWithinAt) ?_
      fun s hs hst hpos => ?_)
    · simp only [φ, sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith [le_abs_self (f T - b)]
    · have h1 := (h s (hT0.trans_lt hs)).add (LDini.of_deriv (hφ s).neg.hasDerivWithinAt)
      refine (h1.mono (d' := 0) ?_).congr (Eventually.of_forall fun s => ?_) ?_
      · have h2 := (hT s hs.le).1
        have h3 := mul_pos hc hpos
        linarith
      · simp only [Pi.neg_apply]; ring
      · simp only [Pi.neg_apply]; ring
  have hlim : Tendsto φ atTop (𝓝 (b + |f T - b| * 0)) := by
    refine ((Real.tendsto_exp_atBot.comp ?_).const_mul _).const_add b
    exact (tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos hc)
  rw [mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hb, eventually_ge_atTop T] with t h1 h2
  exact (hle t h2).trans_lt h1

/-- **Convergence**: a nonnegative function tends to `0` if the input does. -/
theorem tendsto_of_filter {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : ContinuousOn f (Ici 0)) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ t, 0 < t → LDini f t (-(c * f t) + g t)) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact ha.trans_le (hf0 t ht)
  · refine eventually_le_of_filter (b := a / 2) hc hf ?_ (by linarith) h
    filter_upwards [hg.eventually_lt_const (show 0 < c * (a / 2) by positivity)] with t ht
    exact ht.le

/-- `|m| ≤ b` stays true for `m' = -c * m + g` with `|g| ≤ c * b`. -/
theorem abs_le_of_filter {m g : ℝ → ℝ} {c b T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (h0 : |m 0| ≤ b)
    (hg : ∀ t, 0 < t → t ≤ T → |g t| ≤ c * b)
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt m (-(c * m t) + g t) (Ici 0) t) : |m T| ≤ b :=
  le_of_filter (f := fun t => |m t|) (g := fun t => |g t|) hc hT
    (fun t ht => ((h t ht.1).continuousWithinAt.mono Icc_subset_Ici_self).abs) h0 hg fun t ht _ =>
      LDini.abs_input (left_deriv (h t ht.le) ht)

/-- `m → 0` for `m' = -c * m + g` with `g → 0`. -/
theorem tendsto_zero_of_filter {m g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt m (-(c * m t) + g t) (Ici 0) t) : Tendsto m atTop (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).2 (tendsto_of_filter (f := fun t => |m t|) (g := fun t => |g t|) hc
    (fun t ht => (h t ht).continuousWithinAt.abs) (fun _ _ => abs_nonneg _) (by simpa using hg.abs) fun t ht =>
      LDini.abs_input (left_deriv (h t ht.le) ht))

/-- `m → m₀` for `m' = -c * m + g` with `g → c * m₀`. -/
theorem tendsto_of_input {m g : ℝ → ℝ} {c m₀ : ℝ} (hc : 0 < c) (hg : Tendsto g atTop (𝓝 (c * m₀)))
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt m (g t - c * m t) (Ici 0) t) : Tendsto m atTop (𝓝 m₀) := by
  have h1 := tendsto_zero_of_filter (m := fun t => m t - m₀) (g := fun t => g t - c * m₀) hc
    (by simpa using hg.sub_const (c * m₀)) fun t ht => ((h t ht).sub_const m₀).congr_deriv (by ring)
  simpa using h1.add_const m₀

/-- `|m - m₀| ≤ b` stays true for `m' = -c * m + g` with `|g - c * m₀| ≤ c * b`. -/
theorem abs_sub_le_of_input {m g : ℝ → ℝ} {c m₀ b T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (h0 : |m 0 - m₀| ≤ b)
    (hg : ∀ t, 0 < t → t ≤ T → |g t - c * m₀| ≤ c * b)
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt m (g t - c * m t) (Ici 0) t) : |m T - m₀| ≤ b :=
  abs_le_of_filter (m := fun t => m t - m₀) (g := fun t => g t - c * m₀) hc hT h0 hg
    fun t ht => ((h t ht).sub_const m₀).congr_deriv (by ring)

end SIRS.FatalNetwork
