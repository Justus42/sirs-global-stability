module

public import SIRS.InfectionAge.Convolution

@[expose] public section

/-!
# Once present, the infection stays, and it decays at most exponentially

`A` is the force of infection by those infected after time `0`, `k` the infectivity. If the susceptible fraction is at least
`q` from time `τ` on, then `A t ≥ q * ∫ s in τ..t, k (t - s) * A s`. `spread` concludes from this inequality and from
`0 < A p` for one `p > τ` that `A` is positive from some time on, with `-log (A t)` growing at most linearly.
Infectivity need not be positive on an interval: the convolution `k ∗ k` is.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

variable {k : ℝ → ℝ}

/-- `k ∗ k` is at least a positive constant on an interval of positive times. -/
theorem exists_double (hk : Integrable k) (h0 : ∀ u < 0, k u = 0) (hk0 : ∀ u, 0 ≤ k u) {C : ℝ} (hC : ∀ u, k u ≤ C)
    (hpos : 0 < ∫ u, k u) :
    ∃ b > 0, ∃ h > 0, ∃ η > 0, ∀ x ∈ Icc b (b + h), η ≤ ∫ u, k (x - u) * k u := by
  set f : ℝ → ℝ := fun x => ∫ u, k (x - u) * k u with hf
  have hfc : Continuous f := (uniformContinuous_conv hk hk.aestronglyMeasurable (M := C) fun u => by
    rw [abs_of_nonneg (hk0 u)]; exact hC u).continuous
  have hneg : ∀ x < 0, f x = 0 := fun x hx => integral_eq_zero_of_ae (ae_of_all _ fun u => by
    rcases lt_or_ge u 0 with h | h
    · simp [h0 u h]
    · simp [h0 (x - u) (by linarith)])
  have hint : ∫ x, f x = (∫ u, k u) * ∫ u, k u := by
    have h1 := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hk hk (μ := volume) (ν := volume)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hf, convolution_def, ContinuousLinearMap.mul_apply', mul_comm]
  have hf0 : ∀ x, 0 ≤ f x := fun x => integral_nonneg fun u => mul_nonneg (hk0 _) (hk0 _)
  obtain ⟨x, hx⟩ : ∃ x, 0 < f x := by
    by_contra! h
    have : ∫ x, f x = 0 := integral_eq_zero_of_ae (ae_of_all _ fun x => le_antisymm (h x) (hf0 x))
    rw [this] at hint
    linarith [mul_pos hpos hpos]
  have hx0 : 0 < x := by
    by_contra! h
    have h2 : f 0 = 0 := by
      have h3 : Tendsto f (𝓝[<] 0) (𝓝 (f 0)) := hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy using (hneg y hy).symm
    rcases h.lt_or_eq with h | h
    · rw [hneg x h] at hx; exact hx.false
    · rw [h, h2] at hx; exact hx.false
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1
    (hfc.continuousAt.eventually (lt_mem_nhds (show f x / 2 < f x by linarith)))
  refine ⟨x, hx0, ε / 2, by positivity, f x / 2, by positivity, fun y hy => (h1 ?_).le⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
  linarith [hy.2]

/-- Two generations: if `B ≥ q * (k ∗ B)`, then `B ≥ q ^ 2 * ((k ∗ k) ∗ B)`. -/
theorem two_generations (hk : Integrable k) (h0 : ∀ u < 0, k u = 0) (hk0 : ∀ u, 0 ≤ k u) {C : ℝ}
    (hC : ∀ u, k u ≤ C) {q : ℝ} (hq : 0 ≤ q) {B : ℝ → ℝ} (hBm : Measurable B) (hB0 : ∀ s, 0 ≤ B s) {τ : ℝ}
    (hBτ : ∀ s < τ, B s = 0) (hBb : ∀ t, ∃ M, ∀ s ≤ t, B s ≤ M)
    (h : ∀ t, q * ∫ s, k (t - s) * B s ≤ B t) (t : ℝ) :
    q ^ 2 * ∫ r, (∫ u, k (t - r - u) * k u) * B r ≤ B t := by
  obtain ⟨M, hM⟩ := hBb t
  set B' := (Icc τ t).indicator B with hB'
  have hB'b : ∀ s, |B' s| ≤ max M 0 := fun s => by
    by_cases hs : s ∈ Icc τ t
    · rw [hB', indicator_of_mem hs, abs_of_nonneg (hB0 s)]; exact (hM s hs.2).trans (le_max_left _ _)
    · rw [hB', indicator_of_notMem hs, abs_zero]; exact le_max_right _ _
  have hB'm : Measurable B' := hBm.indicator measurableSet_Icc
  have hB'i : Integrable B' := by
    rw [hB', integrable_indicator_iff measurableSet_Icc]
    exact Measure.integrableOn_of_bounded (M := max M 0) (by simp) hBm.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have := hB'b s
          rwa [hB', indicator_of_mem hs] at this)
  have hB'0 : ∀ s, 0 ≤ B' s := fun s => indicator_nonneg (fun s _ => hB0 s) s
  have e : ∀ s ≤ t, ∀ r, k (s - r) * B' r = k (s - r) * B r := by
    intro s hs r
    by_cases h1 : r ∈ Icc τ t
    · rw [hB', indicator_of_mem h1]
    · rcases lt_or_ge r τ with h2 | h2
      · rw [hB', indicator_of_notMem h1, hBτ r h2]
      · rw [h0 (s - r) (by by_contra! h3; exact h1 ⟨h2, by linarith⟩)]; simp
  -- exchange of the integrals
  have H : Integrable (fun p : ℝ × ℝ => k (t - p.1) * (B' p.2 * k (p.1 - p.2))) (volume.prod volume) := by
    have h1 := hB'i.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk (μ := volume) (ν := volume)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    refine h1.bdd_mul (c := C) ?_ (ae_of_all _ fun p => ?_)
    · exact (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((quasiMeasurePreserving_sub_left_of_right_invariant volume t).comp Measure.quasiMeasurePreserving_fst))
    · rw [Real.norm_of_nonneg (hk0 _)]; exact hC _
  have hswap := integral_integral_swap (f := fun s r => k (t - s) * (B' r * k (s - r))) H
  have e1 : ∫ s, k (t - s) * ∫ r, k (s - r) * B' r = ∫ r, (∫ u, k (t - r - u) * k u) * B r := by
    calc ∫ s, k (t - s) * ∫ r, k (s - r) * B' r = ∫ s, ∫ r, k (t - s) * (B' r * k (s - r)) := by
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          simp only [← integral_const_mul, mul_comm (B' _)]
      _ = ∫ r, ∫ s, k (t - s) * (B' r * k (s - r)) := hswap
      _ = ∫ r, (∫ u, k (t - r - u) * k u) * B r := by
          refine integral_congr_ae (ae_of_all _ fun r => ?_)
          simp only []
          rw [← integral_mul_const, ← integral_sub_right_eq_self (fun u => k (t - r - u) * k u * B r) r]
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          simp only []
          rw [show t - r - (s - r) = t - s by ring]
          rcases le_or_gt s t with hs | hs
          · have := e s hs r
            linear_combination k (t - s) * this
          · rw [h0 (t - s) (by linarith)]; simp
  rw [← e1]
  have h2 : ∀ s ≤ t, q * ∫ r, k (s - r) * B' r ≤ B s := fun s hs => by
    simp only [e s hs]; exact h s
  have hi1 : Integrable fun s => k (t - s) * ∫ r, k (s - r) * B' r :=
    (hk.comp_sub_left t).mul_bdd (c := C * ∫ r, B' r)
      (uniformContinuous_conv hk hB'm.aestronglyMeasurable hB'b).continuous.aestronglyMeasurable
      (ae_of_all _ fun s => by
        rw [Real.norm_of_nonneg (integral_nonneg fun r => mul_nonneg (hk0 _) (hB'0 r)), ← integral_const_mul]
        exact integral_mono (conv_integrable hk hB'm.aestronglyMeasurable hB'b s) (hB'i.const_mul C)
          fun r => mul_le_mul_of_nonneg_right (hC _) (hB'0 r))
  have hi2 : Integrable fun s => k (t - s) * B' s := conv_integrable hk hB'm.aestronglyMeasurable hB'b t
  have h3 : q * ∫ s, k (t - s) * ∫ r, k (s - r) * B' r ≤ ∫ s, k (t - s) * B s := by
    rw [← integral_const_mul]
    simp only [← e t le_rfl]
    refine integral_mono (hi1.const_mul q) hi2 fun s => ?_
    simp only [e t le_rfl]
    rcases le_or_gt s t with hs | hs
    · have := mul_le_mul_of_nonneg_left (h2 s hs) (hk0 (t - s))
      linarith
    · rw [h0 (t - s) (by linarith)]; simp
  calc q ^ 2 * ∫ s, k (t - s) * ∫ r, k (s - r) * B' r
      = q * (q * ∫ s, k (t - s) * ∫ r, k (s - r) * B' r) := by ring
    _ ≤ q * ∫ s, k (t - s) * B s := mul_le_mul_of_nonneg_left h3 hq
    _ ≤ B t := h t

theorem spread (hk : Integrable k) (h0 : ∀ u < 0, k u = 0) (hk0 : ∀ u, 0 ≤ k u) {C : ℝ} (hC : ∀ u, k u ≤ C)
    (hpos : 0 < ∫ u, k u) {q : ℝ} (hq : 0 < q) {A : ℝ → ℝ} (hA : Continuous A) (hA0 : ∀ s, 0 ≤ A s) {M τ p : ℝ}
    (hM : ∀ s, A s ≤ M) (h : ∀ t, τ ≤ t → q * ∫ s in τ..t, k (t - s) * A s ≤ A t) (hp : τ < p) (hAp : 0 < A p) :
    ∃ t₁ ≥ τ, ∃ C₁ C₂ : ℝ, ∀ t, t₁ ≤ t → 0 < A t ∧ -Real.log (A t) ≤ C₁ + C₂ * t := by
  obtain ⟨b, hb, w, hw, η, hη, hkk⟩ := exists_double hk h0 hk0 hC hpos
  set B := (Ioi τ).indicator A with hB
  have hBm : Measurable B := hA.measurable.indicator measurableSet_Ioi
  have hB0 : ∀ s, 0 ≤ B s := fun s => indicator_nonneg (fun s _ => hA0 s) s
  have hBA : ∀ s, B s ≤ A s := fun s => indicator_le_self' (fun s _ => hA0 s) s
  have hstep : ∀ t, q * ∫ s, k (t - s) * B s ≤ B t := by
    intro t
    rcases lt_or_ge τ t with ht | ht
    · have h1 := h t ht.le
      rw [conv_eq h0 A ht.le] at h1
      rwa [hB, indicator_of_mem (show t ∈ Ioi τ from ht)]
    · have : ∫ s, k (t - s) * B s = 0 := integral_eq_zero_of_ae (ae_of_all _ fun s => by
        rcases lt_or_ge τ s with hs | hs
        · simp [h0 (t - s) (by linarith)]
        · simp [hB, indicator_of_notMem (show s ∉ Ioi τ from not_lt.2 hs)])
      rw [this, mul_zero]; exact hB0 t
  have hBM : ∀ s, |B s| ≤ M := fun s => by rw [abs_of_nonneg (hB0 s)]; exact (hBA s).trans (hM s)
  have h2 := two_generations hk h0 hk0 hC hq.le hBm hB0 (τ := τ) (fun s hs => by
    rw [hB, indicator_of_notMem (show s ∉ Ioi τ from not_lt.2 hs.le)]) (fun t => ⟨M, fun s _ =>
      (le_abs_self _).trans (hBM s)⟩) hstep
  -- an interval on which `B` is at least `α`
  obtain ⟨l, hl, α, hα, hstart⟩ : ∃ l > 0, ∃ α > 0, ∀ s ∈ Icc p (p + l), α ≤ B s := by
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1
      (hA.continuousAt.eventually (lt_mem_nhds (show A p / 2 < A p by linarith)))
    refine ⟨ε / 2, by positivity, A p / 2, by positivity, fun s hs => ?_⟩
    rw [hB, indicator_of_mem (show s ∈ Ioi τ from hp.trans_le hs.1)]
    refine (h1 ?_).le
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  set δ := min l (w / 4) with hδ
  have hδ0 : 0 < δ := lt_min hl (by positivity)
  have hδl : δ ≤ l := min_le_left _ _
  have hδw : δ ≤ w / 4 := min_le_right _ _
  set r := q ^ 2 * (η * δ) with hr
  have hr0 : 0 < r := by positivity
  -- one step: the interval moves by `b + δ` and grows by `w / 2`
  have hmove : ∀ x l' β, δ ≤ l' → 0 ≤ β → (∀ s ∈ Icc x (x + l'), β ≤ B s) →
      ∀ t ∈ Icc (x + (b + δ)) (x + (b + δ) + (l' + w / 2)), β * r ≤ B t := by
    intro x l' β hl' hβ hx t ht
    refine le_trans ?_ (h2 t)
    set x' := max x (t - (b + w)) with hx'
    have h3 : x' + δ ≤ x + l' := by
      rw [hx', ← max_add_add_right]
      exact max_le (by linarith) (by linarith [ht.2])
    have h4 : x' + δ ≤ t - b := by
      rw [hx', ← max_add_add_right]
      exact max_le (by linarith [ht.1]) (by linarith)
    have hkk0 : ∀ y, 0 ≤ ∫ u, k (y - u) * k u := fun y => integral_nonneg fun u => mul_nonneg (hk0 _) (hk0 _)
    have hkki : Integrable fun y => ∫ u, k (y - u) * k u := by
      have h5 := hk.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk (μ := volume)
      refine h5.congr (ae_of_all _ fun x => ?_)
      simp only [convolution_def, ContinuousLinearMap.mul_apply', mul_comm]
    have h6 : ∫ s, (Icc x' (x' + δ)).indicator (fun _ => η * β) s ≤ ∫ s, (∫ u, k (t - s - u) * k u) * B s := by
      refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
        (conv_integrable hkki hBm.aestronglyMeasurable hBM t) fun s => ?_
      by_cases hs : s ∈ Icc x' (x' + δ)
      · simp only [indicator_of_mem hs]
        refine mul_le_mul (hkk _ ⟨by linarith [hs.2], ?_⟩) (hx s ⟨(le_max_left _ _).trans hs.1, hs.2.trans h3⟩) hβ
          (hkk0 _)
        linarith [(le_max_right x (t - (b + w))).trans hs.1]
      · simp only [indicator_of_notMem hs]
        exact mul_nonneg (hkk0 _) (hB0 s)
    rw [integral_indicator measurableSet_Icc, setIntegral_const] at h6
    simp only [measureReal_def, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal hδ0.le, smul_eq_mul] at h6
    calc β * r = q ^ 2 * (δ * (η * β)) := by rw [hr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (sq_nonneg q)
  have hall : ∀ n : ℕ, ∀ s ∈ Icc (p + n * (b + δ)) (p + n * (b + δ) + (l + n * (w / 2))), α * r ^ n ≤ B s := by
    intro n
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      intro s hs
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 := hmove _ _ _ (hδl.trans (by nlinarith)) (by positivity) ih s (by
        push_cast at hs
        constructor <;> [linarith [hs.1]; linarith [hs.2]])
      rw [pow_succ, ← mul_assoc]; exact h3
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((b + δ) / (w / 2))
  rw [div_lt_iff₀ (by positivity)] at hn₀
  have hbδ : 0 < b + δ := by positivity
  refine ⟨p + n₀ * (b + δ), hp.le.trans (le_add_of_nonneg_right (by positivity)),
    -Real.log α + |Real.log r| * (-p / (b + δ)), |Real.log r| / (b + δ), fun t ht => ?_⟩
  have h3 : (n₀ : ℝ) ≤ (t - p) / (b + δ) := by rw [le_div_iff₀ hbδ]; linarith
  set n := ⌊(t - p) / (b + δ)⌋₊ with hn
  have h4 : (n : ℝ) ≤ (t - p) / (b + δ) := Nat.floor_le ((Nat.cast_nonneg _).trans h3)
  have h5 : (t - p) / (b + δ) < n + 1 := Nat.lt_floor_add_one _
  have h6 : (n₀ : ℝ) ≤ n := by exact_mod_cast Nat.le_floor h3
  have h7 : α * r ^ n ≤ A t := by
    refine (hall n t ⟨?_, ?_⟩).trans (hBA t)
    · rw [le_div_iff₀ hbδ] at h4; linarith
    · rw [div_lt_iff₀ hbδ] at h5
      nlinarith
  have h8 : 0 < α * r ^ n := by positivity
  refine ⟨h8.trans_le h7, ?_⟩
  have h9 := Real.log_le_log h8 h7
  rw [Real.log_mul hα.ne' (by positivity), Real.log_pow] at h9
  have h10 : -(n * Real.log r) ≤ (t - p) / (b + δ) * |Real.log r| := by
    calc -(n * Real.log r) = n * -Real.log r := by ring
      _ ≤ n * |Real.log r| := mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg n)
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  calc -Real.log (A t) ≤ -Real.log α + (t - p) / (b + δ) * |Real.log r| := by linarith
    _ = _ := by field_simp; ring

end SIRS.InfectionAge
