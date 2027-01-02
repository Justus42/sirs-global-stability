module

public import SIRS.PartialProtection.Controls
public import SIRS.PartialProtectionNetwork.Main

@[expose] public section

/-!
# The control statements for networks

`onePopulation`, `constantCourse` and `exampleTheorem` prove the statements of the same name in `Statement.lean`. The
proofs of `onePopulation` and `exampleTheorem` were written by the session that read the statement (report in
`pruefungen/schutzverlauf-zwei-schritte-netz-lean-aussage/`), the proof of `constantCourse` by the session that wrote it.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtectionNetwork

/-- So the same holds with `0 < F i` for some city and `0 ≤ F i` for all. -/
theorem IsEndemic.exists_pos {n : ℕ} {N : Net (Fin n)} (hN : N.Valid) {p z F : Fin n → ℝ} (h : IsEndemic N p z F) :
    ∃ i, 0 < F i := by
  by_contra! h0
  exact h.F_ne_zero (funext fun i => le_antisymm (h0 i) (h.F_nonneg hN i))

/-- The last part of `OnePopulation`, and it holds for every `R0`: the assumption `1 < P.R0` is not needed. -/
theorem single_endemic_iff (P : PartialProtection.Params) (hP : P.Valid) (p z F : ℝ) :
    IsEndemic (single P) (fun _ => p) (fun _ => z) (fun _ => F) ↔ PartialProtection.IsEquilibrium P p z F ∧ 0 < F := by
  have hN : (single P).Valid := fun _ _ => hP
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_pos hN
    exact ⟨⟨h.p_eq 0, h.z_eq 0, (h.F_eq 0).trans (Fin.sum_univ_one _)⟩, hi⟩
  · rintro ⟨⟨h1, h2, h3⟩, hF⟩
    have hc := hP.c_pos; have hd := hP.d_pos; have hσ := hP.σ_pos
    have hS : P.R0 * P.susceptibility p z = 1 := mul_right_cancel₀ hF.ne' (by linarith)
    have hR : 0 ≤ P.R0 := setIntegral_nonneg measurableSet_Ioi fun a ha => hP.lam_nonneg a (le_of_lt ha)
    have hS0 : 0 < P.susceptibility p z := by
      by_contra! h; nlinarith [mul_nonneg hR (neg_nonneg.2 h)]
    have hz : 0 < z := pos_of_mul_pos_right (by rw [← h2]; exact mul_pos hS0 hF) hc.le
    have hp : 0 < p := by
      refine pos_of_mul_pos_right (a := P.d + P.σ * F) ?_ (by positivity)
      have := mul_pos hc hz; linarith
    have hx : 0 < 1 - p - z := by
      refine pos_of_mul_pos_left (b := F) ?_ hF.le
      have e : (1 - p - z) * F = P.d * p := by
        unfold PartialProtection.Params.susceptibility at h2; linear_combination h2 + h1
      rw [e]; exact mul_pos hd hp
    exact ⟨fun _ => hp.le, fun _ => hz.le, fun _ => by linarith, fun _ => h1, fun _ => h2, fun _ => h3.trans (Fin.sum_univ_one (fun _ : Fin 1 => P.R0 * (P.susceptibility p z * F))).symm,
      fun h0 => hF.ne' (congrFun h0 0)⟩

/-- The statement `OnePopulation` is true. -/
theorem onePopulation : OnePopulation := by
  intro P
  have hK : ∀ i j, (single P).nextGen i j = P.R0 := fun _ _ => rfl
  refine ⟨⟨fun h => h 0 0, fun h _ _ => h⟩, ?_, fun h => ⟨fun _ _ => h.le, fun i j => ?_⟩, fun A p z F => ⟨fun h => ?_, fun h => ?_⟩,
    fun hP _ p z F => single_endemic_iff P hP p z F⟩
  · have hM : (single P).nextGen.map (algebraMap ℝ ℂ) = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (P.R0 : ℂ) := by
      ext i j
      rw [Subsingleton.elim i j]
      simp [hK, Matrix.algebraMap_matrix_apply]
    rw [Net.R0, hM, spectralRadius_eq_of_unital, spectrum.scalar_eq]
    simp [← ofReal_norm]
  · let _ := Matrix.toQuiver (single P).nextGen
    rw [Subsingleton.elim j i]
    exact ⟨(Quiver.Path.nil : Quiver.Path i i).cons ⟨h⟩, Nat.succ_pos _⟩
  · exact ⟨h.p_continuous 0, h.z_continuous 0, h.F_measurable 0, h.F_bounded 0, h.p_eq 0, h.z_eq 0,
      fun t ht => (h.F_eq 0 t ht).trans (congrArg (A.F₀ t + ·) (Fin.sum_univ_one _))⟩
  · exact ⟨fun _ => h.p_continuous, fun _ => h.z_continuous, fun _ => h.F_measurable, fun _ => h.F_bounded,
      fun _ => h.p_eq, fun _ => h.z_eq, fun _ t ht => (h.F_eq t ht).trans (congrArg (A.F₀ t + ·)
        (Fin.sum_univ_one (fun _ : Fin 1 => ∫ s in 0..t, P.lam (t - s) * (P.susceptibility (p s) (z s) * F s))).symm)⟩

/-- If the past was at the equilibrium as well, the course is constant. -/
theorem constantCourse : ConstantCourse := by
  intro n N hN p z F hE A
  obtain ⟨C, hC, H₀⟩ := hN.exists_decay
  obtain ⟨κ, hκ, hκc⟩ := InfectionNetwork.exists_pos_le fun i => (hN i i).c_pos
  have H : ∀ i j, (N.link i j).toAge.Decay C κ := fun i j => (H₀ i j).mono le_rfl hκ (hκc j)
  set r : Fin n → ℝ := fun j => N.susceptibility j (p j) (z j) * F j with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => by
    have h1 : r j = N.c j * z j := hE.z_eq j
    rw [h1]
    exact mul_nonneg (hN j j).c_pos.le (hE.z_nonneg j)
  have htail : ∀ i j t, 0 ≤ t → ∫ a in Ioi t, N.lam i j a = ∫ a in Ioi t, (N.link i j).toAge.past a :=
    fun i j t ht => setIntegral_congr_fun measurableSet_Ioi fun a ha =>
      (by rw [(N.link i j).toAge.past_of_nonneg (ht.trans (le_of_lt ha)), PartialProtection.Params.toAge_kernel]; rfl)
  have hF₀ : ∀ i t, 0 ≤ t → (A i).F₀ t = ∑ j, r j * ∫ a in Ioi t, (N.link i j).toAge.past a := fun i t ht => by
    change ∑ j, r j * ∫ a in Ioi t, N.lam i j a = _
    simp only [htail i _ t ht]
  have hterm : ∀ i j t, 0 ≤ t → 0 ≤ r j * ∫ a in Ioi t, (N.link i j).toAge.past a := fun i j t ht =>
    mul_nonneg (hr0 j) ((H i j).tail ht).2.1
  have hnn : ∀ i t, 0 ≤ t → 0 ≤ (A i).F₀ t := fun i t ht => by
    rw [hF₀ i t ht]; exact Finset.sum_nonneg fun j _ => hterm i j t ht
  set B := (∑ j, r j) * (C / κ) with hB
  have hB0 : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun j _ => hr0 j) (by positivity)
  have hle : ∀ i t, 0 ≤ t → (A i).F₀ t ≤ B * Real.exp (-(κ * t)) := fun i t ht => by
    rw [hF₀ i t ht, hB, mul_assoc, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((H i j).tail ht).2.2 (hr0 j)
  have hmeas : ∀ i, Measurable (A i).F₀ := fun i => by
    suffices h : ∀ j, Measurable fun t => ∫ a in Ioi t, N.lam i j a by
      change Measurable fun t => ∑ j, r j * ∫ a in Ioi t, N.lam i j a
      exact Finset.measurable_fun_sum _ fun j _ => (h j).const_mul (r j)
    intro j
    have hk : Measurable (N.lam i j) := (hN i j).lam_measurable
    have h1 : Measurable fun x : ℝ × ℝ => {x : ℝ × ℝ | x.1 < x.2}.indicator (fun x => N.lam i j x.2) x :=
      (hk.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have e : (fun t => ∫ a in Ioi t, N.lam i j a) =
        fun t => ∫ a, {x : ℝ × ℝ | x.1 < x.2}.indicator (fun x => N.lam i j x.2) (t, a) := by
      funext t
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [e]
    exact h2
  refine ⟨fun i => ⟨hE.p_nonneg i, hE.z_nonneg i, hE.sum_le_one i, hmeas i, hnn i, ⟨B, fun t ht => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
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
    rw [PartialProtection.Params.toAge_R0] at h3
    change N.nextGen i j - _ = _ at h3
    have h4 : ∫ v in 0..t, (N.link i j).toAge.past v ≤ ∫ _ in 0..t, C :=
      intervalIntegral.integral_mono_on ht.1.le (H i j).integrable.intervalIntegrable intervalIntegrable_const
        fun v _ => (H i j).le v
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h4
    have h5 : t * (C + 1) < N.nextGen i j := (lt_div_iff₀ (by positivity)).1 ht.2
    linarith [ht.1]
  · refine ⟨fun i => continuousOn_const, fun i => continuousOn_const, fun i => measurable_const,
      fun i T => ⟨|F i|, fun _ _ => le_rfl⟩, fun i t _ => ?_, fun i t _ => ?_, fun i t ht => ?_⟩
    · have e : N.c i * z i - N.d i * p i - N.σ i * F i * p i = 0 := by linarith [hE.p_eq i]
      simp only [e, intervalIntegral.integral_zero, add_zero]
      rfl
    · simp only [hE.z_eq i, sub_self, intervalIntegral.integral_zero, add_zero]
      rfl
    · rw [hF₀ i t ht, ← Finset.sum_add_distrib]
      refine (hE.F_eq i).trans (Finset.sum_congr rfl fun j _ => ?_)
      have h1 := (H i j).past_integral (fun _ => r j) ht
      simp only [PartialProtection.Params.toAge_kernel] at h1
      change ∫ s in 0..t, N.lam i j (t - s) * r j = _ at h1
      have h3 := ((H i j).tail ht).1
      rw [PartialProtection.Params.toAge_R0] at h3
      change N.nextGen i j - _ = _ at h3
      change N.nextGen i j * r j = _ + ∫ s in 0..t, N.lam i j (t - s) * r j
      rw [h1, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun v => (N.link i j).toAge.past v) t, sub_self, sub_zero, ← h3]
      ring

/-- The statement `ExampleTheorem` is true: scale the example for one population. -/
theorem exampleTheorem : ExampleTheorem := by
  intro n c d σ hc hd hσ K hK τ hτ
  choose P hP h1 h2 h3 h4 h5 _ using fun i j : Fin n =>
    PartialProtection.exampleTheorem (c j) (hc j) (d j) (hd j) (σ j) (hσ j).1 (hσ j).2 2 one_lt_two (τ i j) (hτ i j)
  refine ⟨⟨⟨c, d, σ, fun i j a => K i j / 2 * (P i j).lam a⟩, fun i j => ?_, rfl, rfl, rfl, ?_, fun i j a ha => ?_⟩, fun hn => ?_⟩
  · obtain ⟨C, hC⟩ := (hP i j).lam_le
    have hk : 0 ≤ K i j / 2 := by have := hK i j; positivity
    refine ⟨hc j, hd j, (hσ j).1, (hσ j).2, (hP i j).lam_measurable.const_mul _,
      fun a ha => mul_nonneg hk ((hP i j).lam_nonneg a ha), K i j / 2 * C, fun a ha => ?_⟩
    have h6 := mul_le_mul_of_nonneg_left (hC a ha) hk
    rw [← mul_assoc, h1] at h6
    exact h6
  · ext i j
    show ∫ a in Ioi 0, K i j / 2 * (P i j).lam a = K i j
    have h6 : ∫ a in Ioi 0, (P i j).lam a = 2 := h4 i j
    rw [integral_const_mul, h6]; ring
  · show K i j / 2 * (P i j).lam a = 0
    rw [h5 i j a ha, mul_zero]
  · obtain ⟨-, -, -, -, -, -, -, A, hA, hI, hp, hz, hs⟩ :=
      PartialProtection.exampleTheorem 1 one_pos 1 one_pos (1 / 2) (by norm_num) (by norm_num) 2 one_lt_two 0 le_rfl
    exact ⟨fun _ => A, fun _ => ⟨hA, hp, hz, hs⟩, ⟨0, hn⟩, hI⟩

end SIRS.PartialProtectionNetwork
