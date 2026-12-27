module

public import SIRS.AgeStructure.AEDeriv

@[expose] public section

/-!
# Two tools for the behaviour at large times

* `tendsto_of_integral_bounded`: a Lipschitz curve in a compact set, along which the integral of a loss `D ≥ 0` stays
  bounded, tends to the only point where `D` vanishes.
* `linear_lower_bound`: if `f' ≥ A - B * f` and `f a ≥ 0`, then `f` is soon close to `A / B` or above.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

open SIRS.AgeStructure

theorem tendsto_of_integral_bounded {E : Type*} [PseudoMetricSpace E] {X : ℝ → E} {K : Set E} {D : E → ℝ} {p : E}
    {a L B : ℝ} (hK : IsCompact K) (hD : ContinuousOn D K) (h0 : ∀ q ∈ K, 0 ≤ D q) (h1 : ∀ q ∈ K, D q = 0 → q = p)
    (hX : ∀ t, a ≤ t → X t ∈ K) (hL : ∀ s t, a ≤ s → s ≤ t → dist (X t) (X s) ≤ L * (t - s))
    (hB : ∀ t, a ≤ t → ∫ s in a..t, D (X s) ≤ B) : Tendsto X atTop (𝓝 p) := by
  have hL0 : 0 ≤ L := by
    have := (dist_nonneg).trans (hL a (a + 1) le_rfl (by linarith))
    linarith
  have hXc : ContinuousOn X (Ici a) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun s hs t ht => ?_).continuousOn
    rw [Real.coe_toNNReal L hL0, Real.dist_eq]
    rcases le_total s t with h | h
    · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact hL s t hs h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact hL t s ht h
  have hDc : ContinuousOn (fun s => D (X s)) (Ici a) := hD.comp hXc fun t ht => hX t ht
  have hint : ∀ s t, a ≤ s → s ≤ t → IntervalIntegrable (fun s => D (X s)) volume s t := fun s t hs hst =>
    (hDc.mono (by rw [uIcc_of_le hst]; exact fun x hx => hs.trans hx.1)).intervalIntegrable
  rw [Metric.tendsto_atTop]
  by_contra! hne
  obtain ⟨ε, hε, hfar⟩ := hne
  set K' := K ∩ {q | ε / 2 ≤ dist q p} with hK'
  have hK'c : IsCompact K' := hK.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK'n : K'.Nonempty := by
    obtain ⟨t, ht, h⟩ := hfar a
    exact ⟨X t, hX t ht, by simp only [mem_ofPred_eq]; linarith⟩
  obtain ⟨q, hq, hmin⟩ := hK'c.exists_isMinOn hK'n (hD.mono inter_subset_left)
  have hη : 0 < D q := by
    refine lt_of_le_of_ne (h0 q hq.1) fun h => ?_
    have h2 := hq.2
    rw [h1 q hq.1 h.symm] at h2
    simp only [mem_ofPred_eq, dist_self] at h2
    linarith
  set τ := ε / (2 * (L + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτL : L * τ ≤ ε / 2 := by
    rw [hτ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  -- every visit far from `p` costs at least `D q * τ`
  have hcost : ∀ t, a ≤ t → ε ≤ dist (X t) p → D q * τ ≤ ∫ s in t..t + τ, D (X s) := by
    intro t ht h
    have h2 : ∫ _ in t..t + τ, D q = D q * τ := by simp [mul_comm]
    rw [← h2]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint _ _ ht (by linarith))
      fun s hs => hmin ⟨hX s (ht.trans hs.1), ?_⟩
    have h3 := hL t s ht hs.1
    have h4 := dist_triangle_left (X t) p (X s)
    have h5 : L * (s - t) ≤ L * τ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL0
    simp only [mem_ofPred_eq]
    linarith
  have hgrow : ∀ n : ℕ, ∃ t, a ≤ t ∧ n * (D q * τ) ≤ ∫ s in a..t, D (X s) := by
    intro n
    induction n with
    | zero => exact ⟨a, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, h⟩ := ih
      obtain ⟨t', ht', h'⟩ := hfar t
      have h2 := hcost t' (ht.trans ht') h'
      refine ⟨t' + τ, by linarith, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint a t le_rfl ht) (hint t (t' + τ) ht (by linarith)),
        ← intervalIntegral.integral_add_adjacent_intervals (hint t t' ht ht')
          (hint t' (t' + τ) (ht.trans ht') (by linarith))]
      have h3 : 0 ≤ ∫ s in t..t', D (X s) :=
        intervalIntegral.integral_nonneg ht' fun s hs => h0 _ (hX s (ht.trans hs.1))
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (D q * τ))
  obtain ⟨t, ht, h⟩ := hgrow n
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith [hB t ht]

theorem linear_lower_bound {f f' : ℝ → ℝ} {a b A B : ℝ} (H : AEDeriv f f' a b) (hab : a ≤ b) (hB : 0 < B)
    (h : ∀ᵐ t, t ∈ Ioo a b → A - B * f t ≤ f' t) (ha : 0 ≤ f a) :
    A / B * (1 - Real.exp (-(B * (b - a)))) ≤ f b := by
  have h1 := (H.sub (AEDeriv.const (A / B) a b)).exp_le hab (K := B) (by
    filter_upwards [h] with t ht hm
    have := ht hm
    have e : B * (A / B) = A := by field_simp
    linarith)
  have e1 : Real.exp (B * a) = Real.exp (B * b) * Real.exp (-(B * (b - a))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1] at h1
  have h2 : (f a - A / B) * Real.exp (-(B * (b - a))) ≤ f b - A / B :=
    le_of_mul_le_mul_right (by linarith) (Real.exp_pos (B * b))
  nlinarith [mul_nonneg ha (Real.exp_pos (-(B * (b - a)))).le]

end SIRS.InfectionAge
