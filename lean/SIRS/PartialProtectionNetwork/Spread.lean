module

public import SIRS.InfectionNetwork.Spread
public import SIRS.PartialProtection.Convergence
public import SIRS.PartialProtectionNetwork.Existence

@[expose] public section

/-!
# The infection reaches every city, and it decays at most exponentially

The argument of `SIRS/InfectionNetwork/Spread.lean` with the mean susceptibility in the place of the susceptible fraction. It uses
the relation `Feeds` and the facts about it from there. In addition all three groups of people are present in every city from
some time on.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtectionNetwork

open SIRS.AgeStructure SIRS.InfectionAge SIRS.PartialProtection SIRS.InfectionNetwork

variable {n : ℕ}

/-- The force of infection in city `i` by those infected after time `0`, for all times. -/
noncomputable def Net.inflow (N : Net (Fin n)) (J : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ j, ∫ s, (N.link i j).toAge.past (t - s) * (Ioi 0).indicator (J j) s

namespace Regular

variable {N : PartialProtectionNetwork.Net (Fin n)} {A : PartialProtectionNetwork.Start (Fin n)} {p z F J : Fin n → ℝ → ℝ} {M C : ℝ}

theorem inflow_props (R : Regular N A p z F J M) (hN : N.Valid) (H : ∀ i j, (N.link i j).toAge.Decay C (N.c j)) (hA : ∀ i, (A i).Valid)
    (i : Fin n) : UniformContinuous (N.inflow J i) ∧ (∀ t, 0 ≤ N.inflow J i t) ∧ (∀ t, N.inflow J i t ≤ M) ∧
      (∀ t, 0 ≤ t → F i t = (A i).F₀ t + N.inflow J i t) ∧
      ∀ j t, 0 ≤ t → ∫ s in 0..t, (N.link i j).toAge.past (t - s) * J j s ≤ N.inflow J i t := by
  have hJ0 : ∀ j t, 0 ≤ t → 0 ≤ J j t := fun j t ht => (R.city j).J_nonneg (hN.city j) ht
  have hM : 0 ≤ M := (R.city i).M_nonneg
  have h1 : ∀ j t, 0 ≤ t → ∫ s, (N.link i j).toAge.past (t - s) * (Ioi 0).indicator (J j) s =
      ∫ s in 0..t, (N.link i j).toAge.past (t - s) * J j s := fun j t ht => (conv_eq (H i j).neg (J j) ht).symm
  have h0 : ∀ j t, 0 ≤ ∫ s, (N.link i j).toAge.past (t - s) * (Ioi 0).indicator (J j) s := fun j t =>
    integral_nonneg fun s => mul_nonneg ((H i j).nonneg _) (indicator_nonneg (fun s hs => hJ0 j s (le_of_lt hs)) s)
  have h2 : ∀ t, 0 ≤ t → F i t = (A i).F₀ t + N.inflow J i t := fun t ht => by
    rw [R.F_eq i t ht, Net.inflow]
    simp only [h1 _ t ht]
  refine ⟨?_, fun t => Finset.sum_nonneg fun j _ => h0 j t, fun t => ?_, h2, fun j t ht => ?_⟩
  · unfold Net.inflow
    refine Finset.uniformContinuous_sum _ fun j _ => uniformContinuous_conv (H i j).integrable
      ((R.city j).J_meas.indicator measurableSet_Ioi).aestronglyMeasurable (M := M) fun s => ?_
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs]; exact (R.city j).J_bound s
    · rw [indicator_of_notMem hs, abs_zero]; exact hM
  · rcases le_or_gt 0 t with ht | ht
    · linarith [h2 t ht, (hA i).F₀_nonneg t ht, (R.city i).F_le t ht]
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ => integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)) hM
      by_cases hs : s ∈ Ioi (0 : ℝ)
      · have h3 : (0 : ℝ) < s := hs
        simp [(H i j).neg (t - s) (by linarith)]
      · simp [indicator_of_notMem hs]
  · rw [← h1 j t ht]
    exact Finset.single_le_sum (fun j _ => h0 j t) (Finset.mem_univ j)

/-- In every city the infection and all three groups of people are present from some time on, and the infection decays at most
exponentially. -/
theorem spread (R : Regular N A p z F J M) (hN : N.Valid) (hA : ∀ i, (A i).Valid) (hK : N.nextGen.IsIrreducible)
    (hI : ∃ i, (A i).Infected) : ∃ t₁ > 0, ∃ C₁ C₂ : ℝ, ∀ i t, t₁ ≤ t → 0 < 1 - p i t - z i t ∧ 0 < p i t ∧
      0 < z i t ∧ 0 < F i t ∧ -Real.log (J i t) ≤ C₁ + C₂ * t := by
  obtain ⟨C, hC, H⟩ := hN.exists_decay
  have hc : ∀ i, 0 < N.c i := fun i => (hN i i).c_pos
  have hd : ∀ i, 0 < N.d i := fun i => (hN i i).d_pos
  have hσ1 : ∀ i, N.σ i < 1 := fun i => (hN i i).σ_lt_one
  have hM : ∀ _ : Fin n, 0 ≤ M := fun i => (R.city i).M_nonneg
  have hV := fun i => R.inflow_props hN H hA i
  have hJ0 : ∀ j t, 0 ≤ t → 0 ≤ J j t := fun j t ht => (R.city j).J_nonneg (hN.city j) ht
  have hint : ∀ i j, ∫ u, (N.link i j).toAge.past u = N.nextGen i j := fun i j =>
    (H i j).integral_eq.trans (N.link i j).toAge_R0
  let _ := Matrix.toQuiver N.nextGen
  -- the infection reaches some city by an infection after time `0`
  obtain ⟨i₁, b, hb, hVb⟩ : ∃ i₁, ∃ b > 0, 0 < N.inflow J i₁ b := by
    obtain ⟨i₀, hi₀⟩ := hI
    have hne : ¬ ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), J i₀ t = 0 := fun hz => hi₀ (by
      filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with t ht1 ht2
      have ht0 : 0 < t := ht2
      obtain ⟨s₀, hs₀, hS⟩ := (R.city i₀).exists_S_lower (hN.city i₀) ht0
      have h8 : (N.city i₀).susceptibility (p i₀ t) (z i₀ t) * F i₀ t = 0 := by rw [← (R.city i₀).J_eq t ht0.le]; exact ht1
      have h9 : F i₀ t = 0 := (mul_eq_zero.1 h8).resolve_left (hs₀.trans_le (hS t le_rfl)).ne'
      linarith [(hV i₀).2.2.2.1 t ht0.le, (hV i₀).2.1 t, (hA i₀).F₀_nonneg t ht0.le])
    obtain ⟨i₁, hi₁⟩ : ∃ i₁, 0 < N.nextGen i₁ i₀ := by
      obtain ⟨q, hq⟩ := hK.connected i₀ i₀
      cases q with
      | nil => exact absurd hq (lt_irrefl 0)
      | cons _ a => exact ⟨_, a.down⟩
    obtain ⟨b, hb, h1⟩ := exists_conv_pos (H i₁ i₀).integrable (H i₁ i₀).neg (H i₁ i₀).nonneg
      (by rw [hint]; exact hi₁) (R.city i₀).J_meas (R.city i₀).J_bound (hJ0 i₀) hne
    exact ⟨i₁, b, hb, h1.trans_le ((hV i₁).2.2.2.2 i₀ b hb.le)⟩
  set τ := b / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  choose s₁ hs₁ hS₁ using fun i => (R.city i).exists_S_lower (hN.city i) hτ0
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_pos_le hs₁
  have hS : ∀ i t, τ ≤ t → s₀ ≤ (N.city i).susceptibility (p i t) (z i t) := fun i t ht => (hs₀' i).trans (hS₁ i t ht)
  have hVF : ∀ i t, 0 ≤ t → N.inflow J i t ≤ F i t := fun i t ht => by
    linarith [(hV i).2.2.2.1 t ht, (hA i).F₀_nonneg t ht]
  have hJV : ∀ i t, τ ≤ t → s₀ * N.inflow J i t ≤ J i t := fun i t ht => by
    have ht0 : 0 ≤ t := by linarith
    rw [(R.city i).J_eq t ht0]
    exact mul_le_mul (hS i t ht) (hVF i t ht0) ((hV i).2.1 t) ((R.city i).S_nonneg (hN.city i) ht0)
  have hedge : ∀ i j, 0 < N.nextGen i j → Feeds τ (N.inflow J j) (N.inflow J i) := fun i j hij => by
    refine ⟨(N.link i j).toAge.past, C, s₀, hs₀, (H i j).integrable, (H i j).neg, (H i j).nonneg, (H i j).le,
      by rw [hint]; exact hij, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := by linarith
    refine le_trans ?_ ((hV i).2.2.2.2 j t ht0)
    have i1 : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable (fun s => (N.link i j).toAge.past (t - s) * J j s) volume a b :=
      fun hab => past_mul_integrable (H i j) (R.city j).J_meas hab fun s _ => (R.city j).J_bound s
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1 hτ0.le) (i1 ht), ← intervalIntegral.integral_const_mul]
    have h1 : 0 ≤ ∫ s in 0..τ, (N.link i j).toAge.past (t - s) * J j s :=
      intervalIntegral.integral_nonneg hτ0.le fun s hs => mul_nonneg ((H i j).nonneg _) (hJ0 j s hs.1)
    have h2 : ∫ s in τ..t, s₀ * ((N.link i j).toAge.past (t - s) * N.inflow J j s) ≤
        ∫ s in τ..t, (N.link i j).toAge.past (t - s) * J j s := by
      refine intervalIntegral.integral_mono_on ht ((past_mul_integrable (H i j) (hV j).1.continuous.measurable ht
        fun s _ => by rw [abs_of_nonneg ((hV j).2.1 s)]; exact (hV j).2.2.1 s).const_mul s₀) (i1 ht) fun s hs => ?_
      have := mul_le_mul_of_nonneg_left (hJV j s hs.1) ((H i j).nonneg (t - s))
      linarith
    linarith
  have hpath : ∀ i j (q : Quiver.Path i j), 0 < q.length → Feeds τ (N.inflow J j) (N.inflow J i) := by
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
  have hall : ∀ i j, Feeds τ (N.inflow J j) (N.inflow J i) := fun i j => by
    obtain ⟨q, hq⟩ := hK.connected i j
    exact hpath i j q hq
  have hcity : ∀ i, ∃ t₁ ≥ τ, ∃ C₁ C₂ : ℝ, ∀ t, t₁ ≤ t → 0 < N.inflow J i t ∧ -Real.log (N.inflow J i t) ≤ C₁ + C₂ * t := by
    intro i
    obtain ⟨p', hp', h1⟩ := (hall i i₁).exists_pos (hV i₁).1.continuous (hV i₁).2.1 (hV i₁).2.2.1
      (show τ < b by linarith) hVb
    obtain ⟨k, C', q, hq, hk, h0, hk0, hC', hpos, h⟩ := hall i i
    exact InfectionAge.spread hk h0 hk0 hC' hpos hq (hV i).1.continuous (hV i).2.1 (hV i).2.2.1 h hp' h1
  choose t₁ ht₁ C₁ C₂ hlog using hcity
  have hsum : ∀ i, t₁ i ≤ ∑ i, t₁ i := fun i =>
    Finset.single_le_sum (fun i _ => hτ0.le.trans (ht₁ i)) (Finset.mem_univ i)
  have hsum0 : 0 ≤ ∑ i, t₁ i := Finset.sum_nonneg fun i _ => hτ0.le.trans (ht₁ i)
  have hzp : ∀ i t, ∑ i, t₁ i < t → 0 < z i t := fun i t ht => by
    refine pos_of_source (((R.city i).dz t (by linarith)).mono hsum0 ht.le le_rfl) ht (hc i)
      ((hV i).1.continuous.const_mul s₀).continuousOn
      (fun s hs => mul_pos hs₀ (hlog i s ((hsum i).trans hs.1)).1) (fun s hs => ?_) ((R.city i).z_nonneg _ hsum0)
    exact sub_le_sub_right (hJV i s ((ht₁ i).trans ((hsum i).trans hs.1.le))) _
  have hpp : ∀ i t, ∑ i, t₁ i < t → 0 < p i t := fun i t ht => by
    have h1 : ∑ i, t₁ i < (∑ i, t₁ i + t) / 2 := by linarith
    refine pos_of_source (B := N.d i + M) (((R.city i).dp t (by linarith)).mono (c := (∑ i, t₁ i + t) / 2)
      (by linarith) (by linarith) le_rfl) (by linarith) (add_pos_of_pos_of_nonneg (hd i) (hM i))
      ((R.city i).z_cont.const_mul (N.c i)).continuousOn
      (fun s hs => mul_pos (hc i) (hzp i s (h1.trans_le hs.1))) (fun s hs => ?_) ((R.city i).p_nonneg _ (by linarith))
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have h2 := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left ((R.city i).F_nonneg s hs0) (hσ1 i).le).trans
      ((R.city i).F_le s hs0)) ((R.city i).p_nonneg s hs0)
    change N.c i * z i s - (N.d i + M) * p i s ≤ N.c i * z i s - N.d i * p i s - N.σ i * F i s * p i s
    linarith
  have hxx : ∀ i t, ∑ i, t₁ i < t → 0 < 1 - p i t - z i t := fun i t ht => by
    have h1 : ∑ i, t₁ i < (∑ i, t₁ i + t) / 2 := by linarith
    have hM0 : 0 < M := (hlog i _ (hsum i)).1.trans_le ((hV i).2.2.1 _)
    refine pos_of_source (f := fun t => 1 - p i t - z i t) (a := (∑ i, t₁ i + t) / 2) (b := t) (B := M)
      (((R.city i).dx (show 0 ≤ t by linarith)).mono (c := (∑ i, t₁ i + t) / 2) (by linarith) (by linarith) le_rfl)
      (by linarith) hM0 ((R.city i).p_cont.const_mul (N.d i)).continuousOn
      (fun s hs => mul_pos (hd i) (hpp i s (h1.trans_le hs.1))) (fun s hs => ?_) ((R.city i).x_nonneg _ (by linarith))
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have h2 := mul_le_mul_of_nonneg_right ((R.city i).F_le s hs0) ((R.city i).x_nonneg s hs0)
    change N.d i * p i s - M * (1 - p i s - z i s) ≤ N.d i * p i s - F i s * (1 - p i s - z i s)
    linarith
  refine ⟨∑ i, t₁ i + 1, by linarith, -Real.log s₀ + ∑ i, |C₁ i|, ∑ i, |C₂ i|, fun i t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t₁ i ≤ t := by linarith [hsum i]
  have ht2 : τ ≤ t := (ht₁ i).trans ht1
  have ht3 : ∑ i, t₁ i < t := by linarith
  obtain ⟨h1, h2⟩ := hlog i t ht1
  refine ⟨hxx i t ht3, hpp i t ht3, hzp i t ht3, h1.trans_le (hVF i t ht0), ?_⟩
  have h3 := Real.log_le_log (mul_pos hs₀ h1) (hJV i t ht2)
  rw [Real.log_mul hs₀.ne' h1.ne'] at h3
  have h4 := (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C₁ i)) (Finset.mem_univ i))
  have h5 := mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C₂ i)) (Finset.mem_univ i))) ht0
  linarith

end Regular

end SIRS.PartialProtectionNetwork
