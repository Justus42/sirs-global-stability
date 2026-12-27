module

public import SIRS.InfectionResponse.Existence

@[expose] public section

/-!
# With responses too, the infection reaches every city, and it decays at most exponentially

As in `SIRS/InfectionNetwork/Spread.lean`, whose relation `Feeds` is used here. The forces of infection of a course are bounded, and up
to a bound every response is at least linear. So the number of infections per unit of time is still at least a positive
multiple of the force of infection.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionResponse

open SIRS.AgeStructure SIRS.InfectionAge

namespace Regular

variable {n : ℕ} {N : Net (Fin n)} {A : InfectionNetwork.Start (Fin n)} {y z F J : Fin n → ℝ → ℝ} {M C κ : ℝ}

theorem inflow_props (R : Regular N A y z F J M) (H : ∀ i j, (N.net.link i j).Decay C κ) (hA : ∀ i, (A i).Valid)
    (i : Fin n) : UniformContinuous (N.net.inflow J i) ∧ (∀ t, 0 ≤ N.net.inflow J i t) ∧ (∀ t, N.net.inflow J i t ≤ M) ∧
      (∀ t, 0 ≤ t → F i t = (A i).F₀ t + N.net.inflow J i t) ∧
      ∀ j t, 0 ≤ t → ∫ s in 0..t, (N.net.link i j).past (t - s) * J j s ≤ N.net.inflow J i t := by
  have hJ0 : ∀ j t, 0 ≤ t → 0 ≤ J j t := fun j t ht => (R.city j).J_nonneg ht
  have hM : 0 ≤ M := (R.city i).M_nonneg
  have h1 : ∀ j t, 0 ≤ t → ∫ s, (N.net.link i j).past (t - s) * (Ioi 0).indicator (J j) s =
      ∫ s in 0..t, (N.net.link i j).past (t - s) * J j s := fun j t ht => (conv_eq (H i j).neg (J j) ht).symm
  have h0 : ∀ j t, 0 ≤ ∫ s, (N.net.link i j).past (t - s) * (Ioi 0).indicator (J j) s := fun j t =>
    integral_nonneg fun s => mul_nonneg ((H i j).nonneg _) (indicator_nonneg (fun s hs => hJ0 j s (le_of_lt hs)) s)
  have h2 : ∀ t, 0 ≤ t → F i t = (A i).F₀ t + N.net.inflow J i t := fun t ht => by
    rw [R.F_eq i t ht, InfectionNetwork.Net.inflow]
    simp only [h1 _ t ht]
  refine ⟨?_, fun t => Finset.sum_nonneg fun j _ => h0 j t, fun t => ?_, h2, fun j t ht => ?_⟩
  · unfold InfectionNetwork.Net.inflow
    refine Finset.uniformContinuous_sum _ fun j _ => uniformContinuous_conv (H i j).integrable
      ((R.city j).J_meas.indicator measurableSet_Ioi).aestronglyMeasurable (M := M) fun s => ?_
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs]; exact (R.city j).J_bound s
    · rw [indicator_of_notMem hs, abs_zero]; exact hM
  · rcases le_or_gt 0 t with ht | ht
    · linarith [h2 t ht, (hA i).F₀_nonneg t ht, R.F_le i t ht]
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ => integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)) hM
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · have h3 : (0 : ℝ) < s := hs
        simp [(H i j).neg (t - s) (by linarith)]
      · simp [indicator_of_notMem hs]
  · rw [← h1 j t ht]
    exact Finset.single_le_sum (fun j _ => h0 j t) (Finset.mem_univ j)

/-- In every city the infection is present from some time on, and decays at most exponentially. -/
theorem spread (R : Regular N A y z F J M) (hN : N.Valid) (hA : ∀ i, (A i).Valid) (hK : N.net.nextGen.IsIrreducible)
    (hI : ∃ i, (A i).Infected) : ∃ t₁ > 0, ∃ C₁ C₂ : ℝ, ∀ i t, t₁ ≤ t → 0 < 1 - y i t - z i t ∧ 0 < z i t ∧
      0 < F i t ∧ -Real.log (J i t) ≤ C₁ + C₂ * t := by
  obtain ⟨C, κ, hC, hκ, H⟩ := hN.net.exists_decay
  have hV := fun i => R.inflow_props H hA i
  have hJ0 : ∀ j t, 0 ≤ t → 0 ≤ J j t := fun j t ht => (R.city j).J_nonneg ht
  have hint : ∀ i j, ∫ u, (N.net.link i j).past u = N.net.nextGen i j := fun i j => (H i j).integral_eq
  let _ := Matrix.toQuiver N.net.nextGen
  -- the infection reaches some city by an infection after time `0`
  obtain ⟨i₁, p, hp, hVp⟩ : ∃ i₁, ∃ p > 0, 0 < N.net.inflow J i₁ p := by
    obtain ⟨i₀, hi₀⟩ := hI
    have hne : ¬ ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), J i₀ t = 0 := fun hz => hi₀ (by
      filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with t ht1 ht2
      have ht0 : 0 < t := ht2
      obtain ⟨s₀, hs₀, hS⟩ := (R.city i₀).exists_S_lower (hN.net.city i₀) ht0
      have h8 : (1 - y i₀ t - z i₀ t) * ext (N.g i₀) (F i₀ t) = 0 := by rw [← (R.city i₀).J_eq t ht0.le]; exact ht1
      have h9 : F i₀ t = 0 := by
        have h10 := (mul_eq_zero.1 h8).resolve_left (hs₀.trans_le (hS t le_rfl)).ne'
        have h11 := R.F_nonneg i₀ t ht0.le
        rw [ext_eq h11] at h10
        by_contra h12
        exact ((hN.response i₀).pos (lt_of_le_of_ne h11 (Ne.symm h12))).ne' h10
      linarith [(hV i₀).2.2.2.1 t ht0.le, (hV i₀).2.1 t, (hA i₀).F₀_nonneg t ht0.le])
    obtain ⟨i₁, hi₁⟩ : ∃ i₁, 0 < N.net.nextGen i₁ i₀ := by
      obtain ⟨q, hq⟩ := hK.connected i₀ i₀
      cases q with
      | nil => exact absurd hq (lt_irrefl 0)
      | cons _ a => exact ⟨_, a.down⟩
    obtain ⟨p, hp, h1⟩ := InfectionNetwork.exists_conv_pos (H i₁ i₀).integrable (H i₁ i₀).neg (H i₁ i₀).nonneg
      (by rw [hint]; exact hi₁) (R.city i₀).J_meas (R.city i₀).J_bound (hJ0 i₀) hne
    exact ⟨i₁, p, hp, h1.trans_le ((hV i₁).2.2.2.2 i₀ p hp.le)⟩
  set τ := p / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  choose s₁ hs₁ hS₁ using fun i => (R.city i).exists_S_lower (hN.net.city i) hτ0
  -- the response to the forces of infection that occur is at least linear
  have hM : 0 ≤ M := (R.city i₁).M_nonneg
  have hM1 : 0 < M + 1 := by linarith
  have hg : ∀ i, 0 < N.g i (M + 1) / (M + 1) := fun i => div_pos ((hN.response i).pos hM1) hM1
  obtain ⟨s₀, hs₀, hs₀'⟩ := InfectionNetwork.exists_pos_le fun i => mul_pos (hs₁ i) (hg i)
  have hVF : ∀ i t, 0 ≤ t → N.net.inflow J i t ≤ F i t := fun i t ht => by
    linarith [(hV i).2.2.2.1 t ht, (hA i).F₀_nonneg t ht]
  have hJV : ∀ i t, τ ≤ t → s₀ * N.net.inflow J i t ≤ J i t := fun i t ht => by
    have ht0 : 0 ≤ t := by linarith
    have hF0 := R.F_nonneg i t ht0
    rw [(R.city i).J_eq t ht0, ext_eq hF0]
    calc s₀ * N.net.inflow J i t ≤ s₁ i * (N.g i (M + 1) / (M + 1)) * F i t :=
          mul_le_mul (hs₀' i) (hVF i t ht0) ((hV i).2.1 t) (mul_pos (hs₁ i) (hg i)).le
      _ = s₁ i * (N.g i (M + 1) / (M + 1) * F i t) := by ring
      _ ≤ _ := mul_le_mul (hS₁ i t ht) ((hN.response i).lower hF0 (by linarith [R.F_le i t ht0]) hM1)
          (mul_nonneg (hg i).le hF0) ((R.city i).S_nonneg t ht0)
  have hedge : ∀ i j, 0 < N.net.nextGen i j → InfectionNetwork.Feeds τ (N.net.inflow J j) (N.net.inflow J i) := fun i j hij => by
    refine ⟨(N.net.link i j).past, C, s₀, hs₀, (H i j).integrable, (H i j).neg, (H i j).nonneg, (H i j).le,
      by rw [hint]; exact hij, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := by linarith
    refine le_trans ?_ ((hV i).2.2.2.2 j t ht0)
    have i1 : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable (fun s => (N.net.link i j).past (t - s) * J j s) volume a b :=
      fun hab => past_mul_integrable (H i j) (R.city j).J_meas hab fun s _ => (R.city j).J_bound s
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1 hτ0.le) (i1 ht), ← intervalIntegral.integral_const_mul]
    have h1 : 0 ≤ ∫ s in 0..τ, (N.net.link i j).past (t - s) * J j s :=
      intervalIntegral.integral_nonneg hτ0.le fun s hs => mul_nonneg ((H i j).nonneg _) (hJ0 j s hs.1)
    have h2 : ∫ s in τ..t, s₀ * ((N.net.link i j).past (t - s) * N.net.inflow J j s) ≤
        ∫ s in τ..t, (N.net.link i j).past (t - s) * J j s := by
      refine intervalIntegral.integral_mono_on ht ((past_mul_integrable (H i j) (hV j).1.continuous.measurable ht
        fun s _ => by rw [abs_of_nonneg ((hV j).2.1 s)]; exact (hV j).2.2.1 s).const_mul s₀) (i1 ht) fun s hs => ?_
      have := mul_le_mul_of_nonneg_left (hJV j s hs.1) ((H i j).nonneg (t - s))
      linarith
    linarith
  have hpath : ∀ i j (q : Quiver.Path i j), 0 < q.length → InfectionNetwork.Feeds τ (N.net.inflow J j) (N.net.inflow J i) := by
    intro i j q
    induction q with
    | nil => exact fun h => absurd h (lt_irrefl 0)
    | @cons b c q a ih =>
      intro _
      rcases Nat.eq_zero_or_pos q.length with h | h
      · obtain rfl := Quiver.Path.eq_of_length_zero q h
        exact hedge _ _ a.down
      · exact (hedge _ _ a.down).trans (ih h) (hV c).1.continuous (hV c).2.1 (hV c).2.2.1 (hV b).1.continuous
          (hV b).2.1 (hV b).2.2.1
  have hall : ∀ i j, InfectionNetwork.Feeds τ (N.net.inflow J j) (N.net.inflow J i) := fun i j => by
    obtain ⟨q, hq⟩ := hK.connected i j
    exact hpath i j q hq
  have hcity : ∀ i, ∃ t₁ ≥ τ, ∃ C₁ C₂ : ℝ, ∀ t, t₁ ≤ t → 0 < N.net.inflow J i t ∧ -Real.log (N.net.inflow J i t) ≤ C₁ + C₂ * t := by
    intro i
    obtain ⟨p', hp', h1⟩ := (hall i i₁).exists_pos (hV i₁).1.continuous (hV i₁).2.1 (hV i₁).2.2.1
      (show τ < p by linarith) hVp
    obtain ⟨k, C', q, hq, hk, h0, hk0, hC', hpos, h⟩ := hall i i
    exact InfectionAge.spread hk h0 hk0 hC' hpos hq (hV i).1.continuous (hV i).2.1 (hV i).2.2.1 h hp' h1
  choose t₁ ht₁ C₁ C₂ hlog using hcity
  have hsum : ∀ i, t₁ i ≤ ∑ i, t₁ i := fun i =>
    Finset.single_le_sum (fun i _ => hτ0.le.trans (ht₁ i)) (Finset.mem_univ i)
  have hsum0 : 0 ≤ ∑ i, t₁ i := Finset.sum_nonneg fun i _ => hτ0.le.trans (ht₁ i)
  have hyp : ∀ i t, ∑ i, t₁ i < t → 0 < y i t := fun i t ht => by
    refine pos_of_source (((R.city i).dy t (by linarith)).mono hsum0 ht.le le_rfl) ht
      (add_pos_of_pos_of_nonneg (hN.net i i).c_pos (hN.net i i).m_nonneg)
      ((hV i).1.continuous.const_mul s₀).continuousOn
      (fun s hs => mul_pos hs₀ (hlog i s ((hsum i).trans hs.1)).1) (fun s hs => ?_) ((R.city i).y_nonneg _ hsum0)
    exact sub_le_sub_right (hJV i s ((ht₁ i).trans ((hsum i).trans hs.1.le))) _
  refine ⟨∑ i, t₁ i + 1, by linarith, -Real.log s₀ + ∑ i, |C₁ i|, ∑ i, |C₂ i|, fun i t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t₁ i ≤ t := by linarith [hsum i]
  have ht2 : τ ≤ t := (ht₁ i).trans ht1
  obtain ⟨h1, h2⟩ := hlog i t ht1
  refine ⟨(hs₁ i).trans_le (hS₁ i t ht2), ?_, h1.trans_le (hVF i t ht0), ?_⟩
  · have h3 : ∑ i, t₁ i < (∑ i, t₁ i + t) / 2 := by linarith
    exact pos_of_source (((R.city i).dz t ht0).mono (c := (∑ i, t₁ i + t) / 2) (by linarith) (by linarith) le_rfl)
      (by linarith) (add_pos_of_pos_of_nonneg (hN.net i i).d_pos (hN.net i i).m_nonneg)
      ((R.city i).y_cont.const_mul (N.net.c i)).continuousOn
      (fun s hs => mul_pos (hN.net i i).c_pos (hyp i s (h3.trans_le hs.1))) (fun s _ => le_rfl)
      ((R.city i).z_nonneg _ (by linarith))
  · have h3 := Real.log_le_log (mul_pos hs₀ h1) (hJV i t ht2)
    rw [Real.log_mul hs₀.ne' h1.ne'] at h3
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C₁ i)) (Finset.mem_univ i))
    have h5 := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C₂ i)) (Finset.mem_univ i))) ht0
    linarith

end Regular

end SIRS.InfectionResponse
