module

public import SIRS.InfectionResponse.Core
public import SIRS.InfectionResponse.Spread
public import SIRS.Global.Weights

@[expose] public section

/-!
# With responses too, every city tends to the equilibrium with infection

`Regular.state` applies `state_tendsto` to a course. From the states only the limits of the rates `g i (F i)` follow, and where
`g i` is constant they say nothing about `F i`. So `Regular.infections` first gives the limits of the numbers of infections `J j` in
all cities, and `Regular.force` concludes from them that the forces of infection converge.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionResponse

open SIRS.AgeStructure SIRS.InfectionAge

/-- The convolution of a function that tends to `q` with an integrable function. -/
theorem conv_tendsto {k J : ℝ → ℝ} {M q : ℝ} (hk : Integrable k) (hJm : Measurable J) (hJb : ∀ t, |J t| ≤ M)
    (hJ : Tendsto J atTop (𝓝 q)) :
    Tendsto (fun t => ∫ s, k (t - s) * (Ioi 0).indicator J s) atTop (𝓝 ((∫ u, k u) * q)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hJb 0)
  have e : ∀ t, ∫ s, k (t - s) * (Ioi 0).indicator J s = ∫ u, k u * (Ioi 0).indicator J (t - u) := fun t => by
    rw [← integral_sub_left_eq_self (fun u => k u * (Ioi 0).indicator J (t - u)) volume t]
    simp only [sub_sub_cancel]
  simp only [e]
  rw [← integral_mul_const]
  have hIm : Measurable ((Ioi (0 : ℝ)).indicator J) := hJm.indicator measurableSet_Ioi
  refine tendsto_integral_filter_of_dominated_convergence (fun u => |k u| * M) (Eventually.of_forall fun t =>
    hk.aestronglyMeasurable.mul (hIm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun u => ?_) (hk.abs.mul_const M) (ae_of_all _ fun u => ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases h : t - u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h]; exact hJb _
    · rw [indicator_of_notMem h, abs_zero]; exact hM
  · refine Tendsto.const_mul _ ?_
    refine (hJ.comp (tendsto_atTop_add_const_right atTop (-u) tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop u] with t ht
    rw [indicator_of_mem (show t - u ∈ Ioi (0 : ℝ) from sub_pos.2 ht)]
    simp [sub_eq_add_neg]

namespace Regular

variable {n : ℕ} {N : Net (Fin n)} {A : InfectionNetwork.Start (Fin n)} {y z F J : Fin n → ℝ → ℝ} {M : ℝ}
  {y₁ z₁ F₁ : Fin n → ℝ}

/-- The state of every city tends to the equilibrium. -/
theorem state (R : Regular N A y z F J M) (hN : N.Valid) (hA : ∀ i, (A i).Valid) (hI : ∃ i, (A i).Infected)
    (hK : N.net.nextGen.IsIrreducible) (hE : IsEndemic N y₁ z₁ F₁)
    (hpos : ∀ i, 0 < y₁ i ∧ 0 < z₁ i ∧ 0 < 1 - y₁ i - z₁ i ∧ 0 < F₁ i) (i : Fin n) :
    Tendsto (fun t => (1 - y i t - z i t, z i t)) atTop (𝓝 (1 - y₁ i - z₁ i, z₁ i)) := by
  obtain ⟨C, κ, hC, hκ, H⟩ := hN.net.exists_decay
  have hc : ∀ i, 0 < N.net.c i := fun i => (hN.net i i).c_pos
  have hd : ∀ i, 0 < N.net.d i := fun i => (hN.net i i).d_pos
  have hm : ∀ i, 0 ≤ N.net.m i := fun i => (hN.net i i).m_nonneg
  have hM : 0 ≤ M := (R.city i).M_nonneg
  have hJ0 : ∀ j t, 0 ≤ t → 0 ≤ J j t := fun j t ht => (R.city j).J_nonneg ht
  set ρ : Fin n → ℝ := fun i => 1 - y₁ i - z₁ i with hρ
  have hρ0 : ∀ i, 0 < ρ i := fun i => (hpos i).2.2.1
  have hρ1 : ∀ i, ρ i < 1 := fun i => by simp only [hρ]; linarith [(hpos i).1, (hpos i).2.1]
  have hF₁ : ∀ i, 0 < F₁ i := fun i => (hpos i).2.2.2
  set q : Fin n → ℝ := fun i => ρ i * N.g i (F₁ i) with hq
  have hq0 : ∀ i, 0 < q i := fun i => mul_pos (hρ0 i) ((hN.response i).pos (hF₁ i))
  -- the infections per unit of time and force of infection at the equilibrium
  set σ : Fin n → ℝ := fun i => q i / F₁ i with hσ
  have hσ0 : ∀ i, 0 < σ i := fun i => div_pos (hq0 i) (hF₁ i)
  have hσF : ∀ i, σ i * F₁ i = q i := fun i => div_mul_cancel₀ _ (hF₁ i).ne'
  have hσs : ∀ i, σ i ≤ ∑ i, σ i := fun i => Finset.single_le_sum (fun i _ => (hσ0 i).le) (Finset.mem_univ i)
  have hσs0 : 0 ≤ ∑ i, σ i := Finset.sum_nonneg fun i _ => (hσ0 i).le
  have hkq : ∀ i, ∑ j, σ i * N.net.nextGen i j * q j = q i := fun i => by
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← hE.F_eq i, hσF i]
  obtain ⟨v, hv, hbal⟩ : ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ j, ∑ i, v i * (σ i * N.net.nextGen i j) = v j := by
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨v, hv, h⟩ := SIRS.exists_balancing_weights (A := Matrix.of fun i j => σ i * N.net.nextGen i j * q j) hK
      (fun i j => mul_nonneg (mul_nonneg (hσ0 i).le (hK.nonneg i j)) (hq0 j).le)
      fun i j h => mul_pos (mul_pos (hσ0 i) h) (hq0 j)
    refine ⟨v, hv, fun j => mul_right_cancel₀ (hq0 j).ne' ?_⟩
    have h1 := h j
    simp only [Matrix.of_apply] at h1
    rw [← Finset.mul_sum, hkq j] at h1
    rw [h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨a, ha0, C₁, C₂, hlog⟩ := R.spread hN hA hK hI
  have hS1 : ∀ i t, a ≤ t → 0 < 1 - y i t - z i t := fun i t ht => (hlog i t ht).1
  have hz1 : ∀ i t, a ≤ t → 0 < z i t := fun i t ht => (hlog i t ht).2.1
  have hy0 : ∀ i t, a ≤ t → 0 ≤ y i t := fun i t ht => (R.city i).y_nonneg t (by linarith)
  set k₀ := ∑ i, N.r i / σ i with hk₀
  have hrσ : ∀ i, 0 < N.r i / σ i := fun i => div_pos (hN.response i).slope_pos (hσ0 i)
  have hk₀i : ∀ i, N.r i / σ i ≤ k₀ := fun i => Finset.single_le_sum (fun i _ => (hrσ i).le) (Finset.mem_univ i)
  have hk₀0 : 0 < k₀ := (hrσ i).trans_le (hk₀i i)
  set D := (n : ℝ) * (C * M / κ) with hD
  have key := state_tendsto (c := N.net.c) (d := N.net.d) (m := N.net.m) (ρ := ρ) (q := q) (v := v) (a := a) (κ := κ) (C := (∑ i, σ i) * (C / κ))
    (C₁ := fun _ => C₁) (C₂ := fun _ => C₂) (M := M + (∑ i, σ i) * M) (K := k₀) (k := fun i j => σ i * N.net.nextGen i j)
    (G := fun i j u => σ i * (N.net.link i j).past u) (S := fun i t => 1 - y i t - z i t) (z := z) (F := fun i t => ext (N.g i) (F i t))
    (P := fun i t => σ i * F i t) (J := J)
    (E := fun i t => σ i * ((A i).F₀ t + D * Real.exp (-(κ * (t - a)))))
    hc hd hm hρ0 hρ1 (fun i => ?_) hkq hv hbal (fun i j => (H i j).integrable.const_mul _)
    (fun i j u => mul_nonneg (hσ0 i).le ((H i j).nonneg u))
    (fun i j u hu => by simp only [(H i j).neg u hu, mul_zero]) hκ (by positivity) (fun i j u hu => ?_)
    (fun i b hb => ((R.city i).dS (ha0.le.trans hb)).mono ha0.le hb le_rfl)
    (fun i b hb => ((R.city i).dz' (ha0.le.trans hb)).mono ha0.le hb le_rfl)
    (fun i t ht => ⟨hS1 i t ht, by linarith [hy0 i t ht, hz1 i t ht]⟩)
    (fun i t ht => ⟨hz1 i t ht, by linarith [hy0 i t ht, hS1 i t ht]⟩)
    (fun i t ht => ⟨by
        rw [ext_eq (hlog i t ht).2.2.1.le]; exact (hN.response i).pos (hlog i t ht).2.2.1,
      ((R.city i).F_le t (by linarith)).trans (le_add_of_nonneg_right (by positivity))⟩) hk₀0
    (fun i t ht => ⟨mul_pos (hσ0 i) (hlog i t ht).2.2.1, ?_, ?_⟩)
    (fun i t ht => by
      rw [ext_eq (hlog i t ht).2.2.1.le]
      exact (hN.response i).entropy' (hlog i t ht).2.2.1 (hF₁ i) (hq0 i) rfl (hσF i)) (fun i => (R.city i).J_meas)
    (fun i t ht => (R.city i).J_eq t (by linarith)) (fun i t ht => (hlog i t ht).2.2.2) (fun i => ?_)
    (fun i t ht => ?_) i
  · have e : N.net.c i * (1 - ρ i) / (N.net.c i + N.net.d i + N.net.m i) = z₁ i := by
      have h1 := hE.z_eq i
      have h2 : 0 < N.net.c i + N.net.d i + N.net.m i := by linarith [hc i, hd i, hm i]
      rw [div_eq_iff h2.ne']
      simp only [hρ]
      linear_combination h1
    rw [e] at key
    exact key
  · have h1 := hE.z_eq i
    have h2 : 0 < N.net.c i + N.net.d i + N.net.m i := by linarith [hc i, hd i, hm i]
    have h3 : q i = (N.net.c i + N.net.m i) * y₁ i := hE.y_eq i
    rw [h3]
    simp only [hρ]
    field_simp
    linear_combination (N.net.c i + N.net.m i) * h1
  · obtain ⟨h1, h2, h3⟩ := (H i j).tail hu
    have e : σ i * N.net.nextGen i j - ∫ x in 0..u, σ i * (N.net.link i j).past x =
        σ i * ∫ x in Ioi u, (N.net.link i j).past x := by
      rw [intervalIntegral.integral_const_mul, ← h1]
      change σ i * (N.net.link i j).R0 - _ = _
      ring
    rw [e]
    refine ⟨mul_nonneg (hσ0 i).le h2, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul (hσs i) h3 h2 hσs0
  · have h1 := mul_le_mul (hσs i) (R.F_le i t (by linarith)) (hlog i t ht).2.2.1.le hσs0
    linarith
  · -- `J ≤ r * F`
    have h1 := (hlog i t ht).2.2.1
    have h2 : J i t ≤ N.r i * F i t := by
      rw [(R.city i).J_eq t (by linarith), ext_eq h1.le]
      refine (mul_le_of_le_one_left ((hN.response i).nonneg h1.le) ?_).trans ((hN.response i).le_slope h1.le)
      linarith [hy0 i t ht, hz1 i t ht]
    refine h2.trans ?_
    calc N.r i * F i t = N.r i / σ i * (σ i * F i t) := by have := (hσ0 i).ne'; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hk₀i i) (mul_pos (hσ0 i) h1).le
  · refine Integrable.const_mul (Integrable.add ((hA i).F₀_integrable.mono_set (Ioi_subset_Ioi ha0.le)) ?_) _
    have h1 := (integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 hκ) a).const_mul (D * Real.exp (κ * a))
    refine h1.congr (ae_of_all _ fun t => ?_)
    simp only []
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have ht0 : 0 ≤ t := by linarith
    have i1 : ∀ j, IntervalIntegrable (fun s => (N.net.link i j).past (t - s) * J j s) volume 0 a := fun j =>
      past_mul_integrable (H i j) (R.city j).J_meas ha0.le fun s _ => (R.city j).J_bound s
    have i2 : ∀ j, IntervalIntegrable (fun s => (N.net.link i j).past (t - s) * J j s) volume a t := fun j =>
      past_mul_integrable (H i j) (R.city j).J_meas ht fun s _ => (R.city j).J_bound s
    have e : σ i * F i t - ∑ j, ∫ s in a..t, σ i * (N.net.link i j).past (t - s) * J j s =
        σ i * ((A i).F₀ t + ∑ j, ∫ s in 0..a, (N.net.link i j).past (t - s) * J j s) := by
      have e1 : ∑ j, ∫ s in a..t, σ i * (N.net.link i j).past (t - s) * J j s =
          σ i * ∑ j, ∫ s in a..t, (N.net.link i j).past (t - s) * J j s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => mul_assoc _ _ _
      have e2 : ∑ j, ∫ s in 0..t, (N.net.link i j).past (t - s) * J j s =
          (∑ j, ∫ s in 0..a, (N.net.link i j).past (t - s) * J j s) +
            ∑ j, ∫ s in a..t, (N.net.link i j).past (t - s) * J j s := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ =>
          (intervalIntegral.integral_add_adjacent_intervals (i1 j) (i2 j)).symm
      rw [e1, R.F_eq i t ht0, e2]
      ring
    have h1 : 0 ≤ ∑ j, ∫ s in 0..a, (N.net.link i j).past (t - s) * J j s := Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg ha0.le fun s hs => mul_nonneg ((H i j).nonneg _) (hJ0 j s hs.1)
    have h2 : ∀ j, ∫ s in 0..a, (N.net.link i j).past (t - s) * J j s ≤ C * M / κ * Real.exp (-(κ * (t - a))) := by
      intro j
      have h3 : ∫ s in 0..a, (N.net.link i j).past (t - s) * J j s ≤
          ∫ s in 0..a, Real.exp (-(κ * (t - a))) * (C * M * Real.exp (-(κ * (a - s)))) := by
        refine intervalIntegral.integral_mono_on ha0.le (i1 j) ((by fun_prop : Continuous fun s =>
          Real.exp (-(κ * (t - a))) * (C * M * Real.exp (-(κ * (a - s))))).intervalIntegrable _ _) fun s hs => ?_
        have h4 := mul_le_mul ((H i j).le_exp (t - s) (by linarith [hs.2]))
          ((le_abs_self _).trans ((R.city j).J_bound s)) (hJ0 j s hs.1) (by positivity)
        have e2 : Real.exp (-(κ * (t - s))) = Real.exp (-(κ * (t - a))) * Real.exp (-(κ * (a - s))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e2] at h4
        linarith
      rw [intervalIntegral.integral_const_mul] at h3
      have h5 := mul_le_mul_of_nonneg_left (integral_exp_le' (a := 0) (t := a) hκ (mul_nonneg hC hM))
        (Real.exp_pos (-(κ * (t - a)))).le
      linarith
    have h3 : ∑ j, ∫ s in 0..a, (N.net.link i j).past (t - s) * J j s ≤ D * Real.exp (-(κ * (t - a))) := by
      refine (Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, mul_assoc]
    rw [e]
    exact ⟨mul_nonneg (hσ0 i).le (add_nonneg ((hA i).F₀_nonneg t ht0) h1),
      mul_le_mul_of_nonneg_left (by linarith) (hσ0 i).le⟩

/-- The number of infections per unit of time in a city tends to its value at the equilibrium, if the state of the city
does. -/
theorem infections (R : Regular N A y z F J M) (hN : N.Valid) (hA : ∀ i, (A i).Valid) {i : Fin n} {ρ y₁ : ℝ}
    (hS : Tendsto (fun t => 1 - y i t - z i t) atTop (𝓝 ρ)) (hy : Tendsto (y i) atTop (𝓝 y₁)) :
    Tendsto (J i) atTop (𝓝 ((N.net.c i + N.net.m i) * y₁)) := by
  obtain ⟨C, κ, -, -, H⟩ := hN.net.exists_decay
  obtain ⟨hV1, hV2, hV3, hV4, -⟩ := R.inflow_props H hA i
  set V := N.net.inflow J i with hV
  set g := ext (N.g i)
  have hM : 0 ≤ M := (R.city i).M_nonneg
  -- without the part `F₀` of the start
  have h0 : Tendsto (fun t => g (F i t) - g (V t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hA i).F₀_tendsto.const_mul (N.r i))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 := (hN.response i).ext_lip (F i t) (V t)
    rwa [hV4 t ht, add_sub_cancel_right, abs_of_nonneg ((hA i).F₀_nonneg t ht), ← hV4 t ht] at h1
  have hgb : ∀ t, |g (V t)| ≤ N.r i * M := fun t => by
    rw [abs_of_nonneg ((hN.response i).ext_nonneg _), ext_eq (hV2 t)]
    exact ((hN.response i).le_slope (hV2 t)).trans (mul_le_mul_of_nonneg_left (hV3 t) (hN.response i).slope_pos.le)
  have h1 : Tendsto (fun t => (1 - y i t - z i t - ρ) * g (V t)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t => 1 - y i t - z i t - ρ) atTop (𝓝 0) := by simpa using hS.sub_const ρ
    refine h3.zero_mul_isBoundedUnder_le ⟨N.r i * M, eventually_map.2 (Eventually.of_forall fun t => ?_)⟩
    simp only [Function.comp, Real.norm_eq_abs]
    exact hgb t
  have h2 : Tendsto (fun t => (1 - y i t - z i t) * (g (F i t) - g (V t))) atTop (𝓝 0) := by simpa using hS.mul h0
  -- `J i` and `ρ * g (V t)` have the same limit
  have h3 : Tendsto (fun t => J i t - ρ * g (V t)) atTop (𝓝 0) := by
    have h4 := h1.add h2
    rw [add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(R.city i).J_eq t ht]
    ring
  have h5 : Tendsto (fun t => ρ * g (V t) - (N.net.c i + N.net.m i) * y₁) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv (f := y i) (R.city i).dy hy ?_ ?_
    · exact ((Real.uniformContinuous_const_mul (x := ρ)).comp
        ((hN.response i).ext_uniformContinuous.comp hV1)).sub uniformContinuous_const
    · have h6 : Tendsto (fun t => (N.net.c i + N.net.m i) * (y i t - y₁)) atTop (𝓝 0) := by
        simpa using (hy.sub_const y₁).const_mul (N.net.c i + N.net.m i)
      have h7 := h3.sub h6
      rw [sub_zero] at h7
      refine h7.congr fun t => ?_
      change _ = J i t - (N.net.c i + N.net.m i) * y i t - _
      ring
  have h8 := (h3.add h5).add_const ((N.net.c i + N.net.m i) * y₁)
  rw [add_zero, zero_add] at h8
  exact h8.congr fun t => by ring

/-- The forces of infection converge, if the numbers of infections per unit of time converge in all cities. -/
theorem force (R : Regular N A y z F J M) (hN : N.Valid) (hA : ∀ i, (A i).Valid) {q : Fin n → ℝ}
    (hJ : ∀ j, Tendsto (J j) atTop (𝓝 (q j))) (i : Fin n) :
    Tendsto (F i) atTop (𝓝 (∑ j, N.net.nextGen i j * q j)) := by
  obtain ⟨C, κ, -, -, H⟩ := hN.net.exists_decay
  obtain ⟨-, -, -, hV4, -⟩ := R.inflow_props H hA i
  have h1 : Tendsto (N.net.inflow J i) atTop (𝓝 (∑ j, N.net.nextGen i j * q j)) := by
    unfold InfectionNetwork.Net.inflow
    refine tendsto_finsetSum _ fun j _ => ?_
    have h2 := conv_tendsto (H i j).integrable (R.city j).J_meas (R.city j).J_bound (hJ j)
    rw [(H i j).integral_eq] at h2
    exact h2
  have h2 := (hA i).F₀_tendsto.add h1
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using (hV4 t ht).symm

end Regular

end SIRS.InfectionResponse
