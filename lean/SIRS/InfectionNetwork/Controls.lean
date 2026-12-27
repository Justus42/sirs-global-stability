module

public import SIRS.InfectionNetwork.Main
public import SIRS.InfectionAge.Controls

@[expose] public section

/-!
# The control statements for networks

`onePopulation`, `constantCourse` and `exampleTheorem` prove the statements of the same name in `Statement.lean`. The
proofs of `onePopulation` and `exampleTheorem` were written by the session that read the statement (report in
`pruefungen/schutzverlauf-sirs-netz-lean-aussage/`), the proof of `constantCourse` by the session that wrote it.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionNetwork

/-- A single city is the model for one population. -/
theorem onePopulation : OnePopulation := by
  intro P
  have hlink : ∀ i j, (single P).link i j = P := fun _ _ => rfl
  have hK : ∀ i j, (single P).nextGen i j = P.R0 := fun _ _ => rfl
  refine ⟨⟨fun h => h 0 0, fun h _ _ => h⟩, ?_, fun h => ⟨fun _ _ => h.le, fun i j => ?_⟩, fun A y z F => ⟨fun h => ?_, fun h => ?_⟩,
    fun hP hR => ?_⟩
  · have hM : (single P).nextGen.map (algebraMap ℝ ℂ) = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (P.R0 : ℂ) := by
      ext i j
      rw [Subsingleton.elim i j]
      simp [hK, Matrix.algebraMap_matrix_apply]
    rw [Net.R0, hM, spectralRadius_eq_of_unital, spectrum.scalar_eq]
    simp [← ofReal_norm]
  · let _ := Matrix.toQuiver (single P).nextGen
    rw [Subsingleton.elim j i]
    exact ⟨(Quiver.Path.nil : Quiver.Path i i).cons ⟨h⟩, Nat.succ_pos _⟩
  · exact ⟨h.y_continuous 0, h.z_continuous 0, h.F_measurable 0, h.F_bounded 0, h.y_eq 0, h.z_eq 0,
      fun t ht => by simpa [hlink] using h.F_eq 0 t ht⟩
  · exact ⟨fun _ => h.y_continuous, fun _ => h.z_continuous, fun _ => h.F_measurable, fun _ => h.F_bounded,
      fun _ => h.y_eq, fun _ => h.z_eq, fun _ t ht => by simpa [hlink] using h.F_eq t ht⟩
  · obtain ⟨⟨h1, h2, h3⟩, hy, hz, hF, hS, -⟩ := InfectionAge.endemicLevel P hP hR
    refine ⟨fun _ => hy.le, fun _ => hz.le, fun _ => ?_, fun _ => h1, fun _ => h2, fun _ => ?_, fun h0 => hF.ne' (congrFun h0 0)⟩
    · have : 0 < 1 / P.R0 := by have := one_pos.trans hR; positivity
      linarith
    · simpa [hK] using h3

/-- If the past was at the equilibrium as well, the course is constant. -/
theorem constantCourse : ConstantCourse := by
  intro n N hN y z F hE A
  obtain ⟨C, κ, hC, hκ, H⟩ := hN.exists_decay
  set r : Fin n → ℝ := fun j => (1 - y j - z j) * F j with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => by
    have h1 : r j = (N.c j + N.m j) * y j := hE.y_eq j
    rw [h1]
    exact mul_nonneg (cm_pos hN j).le (hE.y_nonneg j)
  have htail : ∀ i j t, 0 ≤ t → ∫ a in Ioi t, (N.link i j).kernel a = ∫ a in Ioi t, (N.link i j).past a :=
    fun i j t ht => setIntegral_congr_fun measurableSet_Ioi fun a ha =>
      ((N.link i j).past_of_nonneg (ht.trans (le_of_lt ha))).symm
  have hF₀ : ∀ i t, 0 ≤ t → (A i).F₀ t = ∑ j, r j * ∫ a in Ioi t, (N.link i j).past a := fun i t ht => by
    change ∑ j, r j * ∫ a in Ioi t, (N.link i j).kernel a = _
    simp only [htail i _ t ht]
  have hterm : ∀ i j t, 0 ≤ t → 0 ≤ r j * ∫ a in Ioi t, (N.link i j).past a := fun i j t ht =>
    mul_nonneg (hr0 j) ((H i j).tail ht).2.1
  have hnn : ∀ i t, 0 ≤ t → 0 ≤ (A i).F₀ t := fun i t ht => by
    rw [hF₀ i t ht]; exact Finset.sum_nonneg fun j _ => hterm i j t ht
  set B := (∑ j, r j) * (C / κ) with hB
  have hB0 : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun j _ => hr0 j) (by positivity)
  have hle : ∀ i t, 0 ≤ t → (A i).F₀ t ≤ B * Real.exp (-(κ * t)) := fun i t ht => by
    rw [hF₀ i t ht, hB, mul_assoc, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((H i j).tail ht).2.2 (hr0 j)
  have hmeas : ∀ i, Measurable (A i).F₀ := fun i => by
    suffices h : ∀ j, Measurable fun t => ∫ a in Ioi t, (N.link i j).kernel a by
      change Measurable fun t => ∑ j, r j * ∫ a in Ioi t, (N.link i j).kernel a
      exact Finset.measurable_fun_sum _ fun j _ => (h j).const_mul (r j)
    intro j
    have hk : Measurable (N.link i j).kernel := by
      have := (hN i j).lam_measurable
      unfold InfectionAge.Params.kernel
      fun_prop
    have h1 : Measurable fun x : ℝ × ℝ => {x : ℝ × ℝ | x.1 < x.2}.indicator (fun x => (N.link i j).kernel x.2) x :=
      (hk.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have e : (fun t => ∫ a in Ioi t, (N.link i j).kernel a) =
        fun t => ∫ a, {x : ℝ × ℝ | x.1 < x.2}.indicator (fun x => (N.link i j).kernel x.2) (t, a) := by
      funext t
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [e]
    exact h2
  refine ⟨fun i => ⟨hE.y_nonneg i, hE.z_nonneg i, hE.sum_le_one i, hmeas i, hnn i, ⟨B, fun t ht => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · refine (hle i t ht).trans (mul_le_of_le_one_right hB0 (Real.exp_le_one_iff.2 ?_))
    have := mul_nonneg hκ.le ht
    linarith
  · have h1 := (integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 hκ) 0).const_mul B
    simp only [neg_mul] at h1
    refine Integrable.mono' h1 (hmeas i).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hnn i t (le_of_lt ht))]
    exact hle i t (le_of_lt ht)
  · have h1 : Tendsto (fun t => B * Real.exp (-(κ * t))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun a => κ * a) atTop atTop := tendsto_id.const_mul_atTop hκ
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul B
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with t ht using hnn i t ht
    · filter_upwards [eventually_ge_atTop 0] with t ht using hle i t ht
  · -- some city `j` infects some city `i`, and shortly after time `0` its infected still do
    obtain ⟨i, hi⟩ : ∃ i, F i ≠ 0 := by
      by_contra! h
      exact hE.F_ne_zero (funext h)
    rw [hE.F_eq i] at hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hrj : r j ≠ 0 := right_ne_zero_of_mul hj
    have hKj : 0 < N.nextGen i j := lt_of_le_of_ne (nextGen_nonneg hN i j) (left_ne_zero_of_mul hj).symm
    refine ⟨i, fun h0 => ?_⟩
    set ε := N.nextGen i j / (C + 1) with hε
    have hε0 : 0 < ε := by positivity
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo 0 ε), (A i).F₀ t = 0 :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h0
    have hne : (ae (volume.restrict (Ioo 0 ε))).NeBot := ae_neBot.2 (by simp [hε0])
    obtain ⟨t, ht0, ht⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    rw [hF₀ i t ht.1.le, Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm i j t ht.1.le] at ht0
    have h2 := (mul_eq_zero.1 (ht0 j (Finset.mem_univ j))).resolve_left hrj
    have h3 := ((H i j).tail ht.1.le).1
    change N.nextGen i j - _ = _ at h3
    have h4 : ∫ v in 0..t, (N.link i j).past v ≤ ∫ _ in 0..t, C :=
      intervalIntegral.integral_mono_on ht.1.le (H i j).integrable.intervalIntegrable intervalIntegrable_const
        fun v _ => (H i j).le v
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h4
    have h5 : t * (C + 1) < N.nextGen i j := (lt_div_iff₀ (by positivity)).1 ht.2
    linarith [ht.1]
  · refine ⟨fun i => continuousOn_const, fun i => continuousOn_const, fun i => measurable_const,
      fun i T => ⟨|F i|, fun _ _ => le_rfl⟩, fun i t _ => ?_, fun i t _ => ?_, fun i t ht => ?_⟩
    · rw [hE.y_eq i, sub_self]; simp [A]
    · rw [hE.z_eq i, sub_self]; simp [A]
    · rw [hF₀ i t ht, ← Finset.sum_add_distrib]
      refine (hE.F_eq i).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [(H i j).past_integral _ ht, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun v => (N.link i j).past v) t, sub_self, sub_zero]
      have h3 := ((H i j).tail ht).1
      change N.nextGen i j - _ = _ at h3
      rw [← h3]
      change _ * r j = _ + _ * r j
      ring

/-- `ExampleTheorem` holds: scale the example for one population. -/
theorem exampleTheorem : ExampleTheorem := by
  intro n c d m hc hd hm K hK τ hτ
  choose P hP h1 h2 h3 h4 h5 _ using fun i j : Fin n =>
    InfectionAge.exampleTheorem (c j) (hc j) (d j) (hd j) (m j) (hm j) 2 one_lt_two (τ i j) (hτ i j)
  refine ⟨⟨⟨c, d, m, fun i j a => K i j / 2 * (P i j).lam a⟩, fun i j => ?_, rfl, rfl, rfl, ?_, fun i j a ha => ?_⟩, fun hn => ?_⟩
  · obtain ⟨C, hC⟩ := (hP i j).lam_le
    have hk : 0 ≤ K i j / 2 := by have := hK i j; positivity
    refine ⟨hc j, hd j, hm j, (hP i j).lam_measurable.const_mul _, fun a ha => mul_nonneg hk ((hP i j).lam_nonneg a ha),
      K i j / 2 * C, fun a ha => ?_⟩
    have h6 := mul_le_mul_of_nonneg_left (hC a ha) hk
    rw [← mul_assoc] at h6
    have h7 : (P i j).stillProtected a = InfectionAge.Params.stillProtected ⟨c j, d j, m j, fun a => K i j / 2 * (P i j).lam a⟩ a := by
      simp only [InfectionAge.Params.stillProtected, h1, h2]
    rwa [h7] at h6
  · ext i j
    show ∫ a in Ioi 0, Real.exp (-m j * a) * (K i j / 2 * (P i j).lam a) = K i j
    have h6 : ∫ a in Ioi 0, Real.exp (-m j * a) * (P i j).lam a = 2 := by rw [← h3 i j]; exact h4 i j
    calc _ = ∫ a in Ioi 0, K i j / 2 * (Real.exp (-m j * a) * (P i j).lam a) := by congr 1; ext a; ring
      _ = K i j := by rw [integral_const_mul, h6]; ring
  · show K i j / 2 * (P i j).lam a = 0
    rw [h5 i j a ha, mul_zero]
  · obtain ⟨-, -, -, -, -, -, -, A, hA, hI, hy, hz⟩ :=
      InfectionAge.exampleTheorem 1 one_pos 1 one_pos 0 le_rfl 2 one_lt_two 0 le_rfl
    exact ⟨fun _ => A, fun _ => ⟨hA, hy, hz⟩, ⟨0, hn⟩, hI⟩

end SIRS.InfectionNetwork
