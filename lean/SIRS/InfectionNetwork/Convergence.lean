module

public import SIRS.InfectionNetwork.Core
public import SIRS.InfectionNetwork.Spread
public import SIRS.Global.Weights

@[expose] public section

/-!
# Every city tends to the equilibrium with infection

`Regular.state` applies `state_tendsto` to a course, with weights from `SIRS/Global/Weights.lean`. `Regular.force` is the
same for the forces of infection.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionNetwork

open SIRS.AgeStructure SIRS.InfectionAge

namespace Regular

variable {n : ℕ} {N : Net (Fin n)} {A : Start (Fin n)} {y z F J : Fin n → ℝ → ℝ} {M : ℝ} {y₁ z₁ F₁ : Fin n → ℝ}

/-- The state of every city tends to the equilibrium. -/
theorem state (R : Regular N A y z F J M) (hN : N.Valid) (hA : ∀ i, (A i).Valid) (hI : ∃ i, (A i).Infected)
    (hK : N.nextGen.IsIrreducible) (hE : IsEndemic N y₁ z₁ F₁)
    (hpos : ∀ i, 0 < y₁ i ∧ 0 < z₁ i ∧ 0 < 1 - y₁ i - z₁ i ∧ 0 < F₁ i) (i : Fin n) :
    Tendsto (fun t => (1 - y i t - z i t, z i t)) atTop (𝓝 (1 - y₁ i - z₁ i, z₁ i)) := by
  obtain ⟨C, κ, hC, hκ, H⟩ := hN.exists_decay
  have hc : ∀ i, 0 < N.c i := fun i => (hN i i).c_pos
  have hd : ∀ i, 0 < N.d i := fun i => (hN i i).d_pos
  have hm : ∀ i, 0 ≤ N.m i := fun i => (hN i i).m_nonneg
  have hM : 0 ≤ M := (R.city i).M_nonneg
  have hJ0 : ∀ j t, 0 ≤ t → 0 ≤ J j t := fun j t ht => (R.city j).J_nonneg ht
  set ρ : Fin n → ℝ := fun i => 1 - y₁ i - z₁ i with hρ
  have hρ0 : ∀ i, 0 < ρ i := fun i => (hpos i).2.2.1
  have hρ1 : ∀ i, ρ i < 1 := fun i => by simp only [hρ]; linarith [(hpos i).1, (hpos i).2.1]
  set q : Fin n → ℝ := fun i => ρ i * F₁ i with hq
  have hq0 : ∀ i, 0 < q i := fun i => mul_pos (hρ0 i) (hpos i).2.2.2
  have hkq : ∀ i, ∑ j, ρ i * N.nextGen i j * q j = q i := fun i => by
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← hE.F_eq i]
  obtain ⟨v, hv, hbal⟩ : ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ j, ∑ i, v i * (ρ i * N.nextGen i j) = v j := by
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨v, hv, h⟩ := SIRS.exists_balancing_weights (A := Matrix.of fun i j => ρ i * N.nextGen i j * q j) hK
      (fun i j => mul_nonneg (mul_nonneg (hρ0 i).le (hK.nonneg i j)) (hq0 j).le)
      fun i j h => mul_pos (mul_pos (hρ0 i) h) (hq0 j)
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
  set D := (n : ℝ) * (C * M / κ) with hD
  have key := state_tendsto (c := N.c) (d := N.d) (m := N.m) (ρ := ρ) (q := q) (v := v) (a := a) (κ := κ) (C := C / κ)
    (C₁ := fun _ => C₁) (C₂ := fun _ => C₂) (M := M) (k := fun i j => ρ i * N.nextGen i j)
    (G := fun i j u => ρ i * (N.link i j).past u) (S := fun i t => 1 - y i t - z i t) (z := z) (F := F) (J := J)
    (E := fun i t => ρ i * ((A i).F₀ t + D * Real.exp (-(κ * (t - a)))))
    hc hd hm hρ0 hρ1 (fun i => ?_) hkq hv hbal (fun i j => (H i j).integrable.const_mul _)
    (fun i j u => mul_nonneg (hρ0 i).le ((H i j).nonneg u))
    (fun i j u hu => by simp only [(H i j).neg u hu, mul_zero]) hκ (by positivity) (fun i j u hu => ?_)
    (fun i b hb => ((R.city i).dS (ha0.le.trans hb)).mono ha0.le hb le_rfl)
    (fun i b hb => ((R.city i).dz' (ha0.le.trans hb)).mono ha0.le hb le_rfl)
    (fun i t ht => ⟨hS1 i t ht, by linarith [hy0 i t ht, hz1 i t ht]⟩)
    (fun i t ht => ⟨hz1 i t ht, by linarith [hy0 i t ht, hS1 i t ht]⟩)
    (fun i t ht => ⟨(hlog i t ht).2.2.1, (R.city i).F_le t (by linarith)⟩) (fun i => (R.city i).J_meas)
    (fun i t ht => (R.city i).J_eq t (by linarith)) (fun i t ht => (hlog i t ht).2.2.2) (fun i => ?_)
    (fun i t ht => ?_) i
  · have e : N.c i * (1 - ρ i) / (N.c i + N.d i + N.m i) = z₁ i := by
      have h1 := hE.z_eq i
      have h2 : 0 < N.c i + N.d i + N.m i := by linarith [hc i, hd i, hm i]
      rw [div_eq_iff h2.ne']
      simp only [hρ]
      linear_combination h1
    rw [e] at key
    exact key
  · have h1 := hE.z_eq i
    have h2 : 0 < N.c i + N.d i + N.m i := by linarith [hc i, hd i, hm i]
    have h3 : q i = (N.c i + N.m i) * y₁ i := hE.y_eq i
    rw [h3]
    simp only [hρ]
    field_simp
    linear_combination (N.c i + N.m i) * h1
  · obtain ⟨h1, h2, h3⟩ := (H i j).tail hu
    have e : ρ i * N.nextGen i j - ∫ x in 0..u, ρ i * (N.link i j).past x =
        ρ i * ∫ x in Ioi u, (N.link i j).past x := by
      rw [intervalIntegral.integral_const_mul, ← h1]
      change ρ i * (N.link i j).R0 - _ = _
      ring
    rw [e]
    exact ⟨mul_nonneg (hρ0 i).le h2, (mul_le_of_le_one_left h2 (hρ1 i).le).trans h3⟩
  · refine Integrable.const_mul (Integrable.add ((hA i).F₀_integrable.mono_set (Ioi_subset_Ioi ha0.le)) ?_) _
    have h1 := (integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 hκ) a).const_mul (D * Real.exp (κ * a))
    refine h1.congr (ae_of_all _ fun t => ?_)
    simp only []
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have ht0 : 0 ≤ t := by linarith
    have i1 : ∀ j, IntervalIntegrable (fun s => (N.link i j).past (t - s) * J j s) volume 0 a := fun j =>
      past_mul_integrable (H i j) (R.city j).J_meas ha0.le fun s _ => (R.city j).J_bound s
    have i2 : ∀ j, IntervalIntegrable (fun s => (N.link i j).past (t - s) * J j s) volume a t := fun j =>
      past_mul_integrable (H i j) (R.city j).J_meas ht fun s _ => (R.city j).J_bound s
    have e : ρ i * F i t - ∑ j, ∫ s in a..t, ρ i * (N.link i j).past (t - s) * J j s =
        ρ i * ((A i).F₀ t + ∑ j, ∫ s in 0..a, (N.link i j).past (t - s) * J j s) := by
      have e1 : ∑ j, ∫ s in a..t, ρ i * (N.link i j).past (t - s) * J j s =
          ρ i * ∑ j, ∫ s in a..t, (N.link i j).past (t - s) * J j s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => mul_assoc _ _ _
      have e2 : ∑ j, ∫ s in 0..t, (N.link i j).past (t - s) * J j s =
          (∑ j, ∫ s in 0..a, (N.link i j).past (t - s) * J j s) +
            ∑ j, ∫ s in a..t, (N.link i j).past (t - s) * J j s := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ =>
          (intervalIntegral.integral_add_adjacent_intervals (i1 j) (i2 j)).symm
      rw [e1, R.F_eq i t ht0, e2]
      ring
    have h1 : 0 ≤ ∑ j, ∫ s in 0..a, (N.link i j).past (t - s) * J j s := Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg ha0.le fun s hs => mul_nonneg ((H i j).nonneg _) (hJ0 j s hs.1)
    have h2 : ∀ j, ∫ s in 0..a, (N.link i j).past (t - s) * J j s ≤ C * M / κ * Real.exp (-(κ * (t - a))) := by
      intro j
      have h3 : ∫ s in 0..a, (N.link i j).past (t - s) * J j s ≤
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
    have h3 : ∑ j, ∫ s in 0..a, (N.link i j).past (t - s) * J j s ≤ D * Real.exp (-(κ * (t - a))) := by
      refine (Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, mul_assoc]
    rw [e]
    exact ⟨mul_nonneg (hρ0 i).le (add_nonneg ((hA i).F₀_nonneg t ht0) h1),
      mul_le_mul_of_nonneg_left (by linarith) (hρ0 i).le⟩

/-- The force of infection in a city tends to its value at the equilibrium, if the state of the city does. -/
theorem force (R : Regular N A y z F J M) (hN : N.Valid) (hA : ∀ i, (A i).Valid) {i : Fin n} {ρ y₁ : ℝ} (hρ : 0 < ρ)
    (hS : Tendsto (fun t => 1 - y i t - z i t) atTop (𝓝 ρ)) (hy : Tendsto (y i) atTop (𝓝 y₁)) :
    Tendsto (F i) atTop (𝓝 ((N.c i + N.m i) * y₁ / ρ)) := by
  obtain ⟨C, κ, -, -, H⟩ := hN.exists_decay
  obtain ⟨hV1, hV2, hV3, hV4, -⟩ := R.inflow_props H hA i
  set V := N.inflow J i with hV
  have h1 : Tendsto (fun t => ρ * V t - (N.c i + N.m i) * y₁) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv (f := y i) (R.city i).dy hy ?_ ?_
    · exact ((Real.uniformContinuous_const_mul (x := ρ)).comp hV1).sub uniformContinuous_const
    · have h2 : Tendsto (fun t => (1 - y i t - z i t - ρ) * V t) atTop (𝓝 0) := by
        have h3 : Tendsto (fun t => 1 - y i t - z i t - ρ) atTop (𝓝 0) := by simpa using hS.sub_const ρ
        refine h3.zero_mul_isBoundedUnder_le ⟨M, ?_⟩
        refine eventually_map.2 (Eventually.of_forall fun t => ?_)
        simp only [Function.comp, Real.norm_eq_abs]
        rw [abs_of_nonneg (hV2 t)]; exact hV3 t
      have h4 : Tendsto (fun t => (1 - y i t - z i t) * (A i).F₀ t) atTop (𝓝 0) := by
        simpa using hS.mul (hA i).F₀_tendsto
      have h5 : Tendsto (fun t => (N.c i + N.m i) * (y i t - y₁)) atTop (𝓝 0) := by
        simpa using (hy.sub_const y₁).const_mul (N.c i + N.m i)
      have h6 := (h2.add h4).sub h5
      rw [add_zero, sub_zero] at h6
      refine h6.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [(R.city i).J_eq t ht, hV4 t ht]
      change _ = _ - (N.c i + N.m i) * y i t - _
      ring
  have h2 : Tendsto (fun t => (A i).F₀ t + ((ρ * V t - (N.c i + N.m i) * y₁) + (N.c i + N.m i) * y₁) / ρ) atTop
      (𝓝 (0 + (0 + (N.c i + N.m i) * y₁) / ρ)) := (hA i).F₀_tendsto.add ((h1.add_const _).div_const ρ)
  rw [zero_add, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hV4 t ht]
  field_simp
  ring

end Regular

end SIRS.InfectionNetwork
