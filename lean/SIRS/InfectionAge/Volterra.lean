module

public import SIRS.AgeStructure.AEDeriv

@[expose] public section

/-!
# Integral equations with memory

* `exists_volterra`: an equation `J t = Ψ J t`, in which `Ψ J t` depends on `J` up to time `t` in a Lipschitz way, has a
  solution for all times.
* `eq_zero_of_le_integral`: Gronwall's inequality, for uniqueness.
* `relax α y₀ J`: the solution of `y' = J - α * y`, `y 0 = y₀`, for a bounded measurable `J`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

open SIRS.AgeStructure

theorem intervalIntegrable_of_bounded {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : ℝ → E} (hf : Measurable f) {M : ℝ} {a b : ℝ} (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hM t (Ioc_subset_Icc_self ht)

theorem exists_volterra {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {Ψ : (ℝ → E) → ℝ → E} {L M : ℝ} (hL : 0 ≤ L)
    (hm : ∀ J, Measurable J → (∀ t, ‖J t‖ ≤ M) → Measurable (Ψ J))
    (hb : ∀ J, Measurable J → (∀ t, ‖J t‖ ≤ M) → ∀ t, ‖Ψ J t‖ ≤ M)
    (hl : ∀ J J', Measurable J → Measurable J' → (∀ t, ‖J t‖ ≤ M) → (∀ t, ‖J' t‖ ≤ M) → ∀ t, 0 ≤ t →
      ‖Ψ J t - Ψ J' t‖ ≤ L * ∫ s in 0..t, ‖J s - J' s‖) (hM : 0 ≤ M) :
    ∃ J, Measurable J ∧ (∀ t, ‖J t‖ ≤ M) ∧ ∀ t, 0 ≤ t → J t = Ψ J t := by
  set K : ℝ := 2 * (L + 1) with hK
  have hK0 : 0 < K := by positivity
  have contr : ∀ {J J' : ℝ → E} {D : ℝ}, Measurable J → Measurable J' → (∀ t, ‖J t‖ ≤ M) → (∀ t, ‖J' t‖ ≤ M) →
      0 ≤ D → (∀ t, 0 ≤ t → ‖J t - J' t‖ ≤ D * Real.exp (K * t)) → ∀ t, 0 ≤ t →
        ‖Ψ J t - Ψ J' t‖ ≤ D / 2 * Real.exp (K * t) := by
    intro J J' D hJ hJ' h1 h2 hD h t ht
    refine (hl J J' hJ hJ' h1 h2 t ht).trans ?_
    have h3 : ∫ s in 0..t, ‖J s - J' s‖ ≤ ∫ s in 0..t, D * Real.exp (K * s) := by
      have hc : Continuous fun s => D * Real.exp (K * s) := by fun_prop
      refine intervalIntegral.integral_mono_on ht ?_ (hc.intervalIntegrable _ _) (fun s hs => h s hs.1)
      exact (intervalIntegrable_of_bounded (hJ.sub hJ') ht (M := M + M) fun s _ =>
        (norm_sub_le _ _).trans (add_le_add (h1 s) (h2 s))).norm
    have h4 : ∫ s in 0..t, D * Real.exp (K * s) = D * ((Real.exp (K * t) - 1) / K) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hK0.ne',
        integral_exp]
      simp [div_eq_inv_mul]
    rw [h4] at h3
    calc L * ∫ s in 0..t, ‖J s - J' s‖ ≤ L * (D * ((Real.exp (K * t) - 1) / K)) := mul_le_mul_of_nonneg_left h3 hL
      _ = D * (L / K) * (Real.exp (K * t) - 1) := by ring
      _ ≤ D * (1 / 2) * Real.exp (K * t) := by
          have h5 : L / K ≤ 1 / 2 := by rw [div_le_div_iff₀ hK0 two_pos]; linarith
          have h6 : 0 ≤ Real.exp (K * t) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
          exact mul_le_mul (mul_le_mul_of_nonneg_left h5 hD) (by linarith) h6 (by positivity)
      _ = _ := by ring
  let U : ℕ → ℝ → E := fun n => Ψ^[n] fun _ => 0
  have hU : ∀ n, U (n + 1) = Ψ (U n) := fun n => Function.iterate_succ_apply' _ _ _
  have hUb : ∀ n, Measurable (U n) ∧ ∀ t, ‖U n t‖ ≤ M := by
    intro n
    induction n with
    | zero => exact ⟨measurable_const, fun t => by simpa [U] using hM⟩
    | succ n ih => rw [hU]; exact ⟨hm _ ih.1 ih.2, hb _ ih.1 ih.2⟩
  have hstep : ∀ n, ∀ t, 0 ≤ t → ‖U (n + 1) t - U n t‖ ≤ M / 2 ^ n * Real.exp (K * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h1 : U 0 t = 0 := rfl
      rw [h1, sub_zero, pow_zero, div_one]
      exact ((hUb 1).2 t).trans (le_mul_of_one_le_right hM (Real.one_le_exp (by positivity)))
    | succ n ih =>
      intro t ht
      have h1 := contr (hUb (n + 1)).1 (hUb n).1 (hUb (n + 1)).2 (hUb n).2 (by positivity) ih t ht
      rw [← hU, ← hU] at h1
      rwa [pow_succ, ← div_div]
  let V : ℝ → E := fun t => limUnder atTop fun n => U n t
  have hVm : Measurable V :=
    (StronglyMeasurable.limUnder (l := atTop) (f := U) fun n => (hUb n).1.stronglyMeasurable).measurable
  let J : ℝ → E := (Ici 0).indicator V
  have hJm : Measurable J := hVm.indicator measurableSet_Ici
  have hgeo : ∀ t, 0 ≤ t → ∀ n, dist (U n t) (U (n + 1) t) ≤ 2 * (M * Real.exp (K * t)) / 2 / 2 ^ n :=
    fun t ht n => by
      rw [dist_comm, dist_eq_norm]
      exact (hstep n t ht).trans (le_of_eq (by ring))
  have hlim : ∀ t, 0 ≤ t → Tendsto (fun n => U n t) atTop (𝓝 (J t)) := fun t ht => by
    simp only [J, indicator_of_mem (show t ∈ Ici 0 from ht)]
    exact (cauchySeq_of_le_geometric_two (hgeo t ht)).tendsto_limUnder
  have hJb : ∀ t, ‖J t‖ ≤ M := fun t => by
    rcases le_or_gt 0 t with ht | ht
    · exact le_of_tendsto (hlim t ht).norm (Eventually.of_forall fun n => (hUb n).2 t)
    · simpa [J, ht] using hM
  have hdist : ∀ n, ∀ t, 0 ≤ t → ‖U n t - J t‖ ≤ 2 * M / 2 ^ n * Real.exp (K * t) := fun n t ht => by
    rw [← dist_eq_norm]
    exact (dist_le_of_le_geometric_two_of_tendsto (hgeo t ht) (hlim t ht) n).trans (le_of_eq (by ring))
  refine ⟨J, hJm, hJb, fun t ht => ?_⟩
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim t ht)) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => 2 * M / 2 ^ n / 2 * Real.exp (K * t)) (fun _ => norm_nonneg _) (fun n => by
    rw [hU]; exact contr (hUb n).1 hJm (hUb n).2 hJb (by positivity) (hdist n) t ht) ?_
  have := (tendsto_const_nhds (x := 2 * M)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simpa using (this.div_const 2).mul_const (Real.exp (K * t))

theorem eq_zero_of_le_integral {w : ℝ → ℝ} {T L : ℝ} (hw : IntervalIntegrable w volume 0 T)
    (h0 : ∀ t ∈ Icc 0 T, 0 ≤ w t) (h : ∀ t ∈ Icc 0 T, w t ≤ L * ∫ s in 0..t, w s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t = 0 := by
  have hw' : IntervalIntegrable w volume 0 t := hw.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2)
  have h1 := ((AEDeriv.integral hw' ht.1).const_mul (-1)).exp_le ht.1 (K := -L) (ae_of_all _ fun s hs => by
    have := h s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    linarith)
  simp only [intervalIntegral.integral_same, mul_zero, zero_mul] at h1
  have h2 : ∫ s in 0..t, w s ≤ 0 := by
    by_contra! h3
    nlinarith [mul_pos h3 (Real.exp_pos (-L * t))]
  have h3 : 0 ≤ ∫ s in 0..t, w s := intervalIntegral.integral_nonneg ht.1 fun s hs => h0 s ⟨hs.1, hs.2.trans ht.2⟩
  have h4 := h t ht
  rw [le_antisymm h2 h3, mul_zero] at h4
  exact le_antisymm h4 (h0 t ht)

/-- The solution of `y' = J - α * y` with `y 0 = y₀`. -/
noncomputable def relax (α y₀ : ℝ) (J : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-α * t) * (y₀ + ∫ s in 0..t, Real.exp (α * s) * J s)

section relax

variable {α y₀ T : ℝ} {J J' y : ℝ → ℝ}

theorem exp_mul_integrable (hJ : IntervalIntegrable J volume 0 T) :
    IntervalIntegrable (fun s => Real.exp (α * s) * J s) volume 0 T :=
  hJ.continuousOn_mul (by fun_prop : Continuous fun s => Real.exp (α * s)).continuousOn

theorem relax_zero : relax α y₀ J 0 = y₀ := by simp [relax]

theorem relax_deriv (hT : 0 ≤ T) (hJ : IntervalIntegrable J volume 0 T) :
    AEDeriv (relax α y₀ J) (fun t => J t - α * relax α y₀ J t) 0 T := by
  have h1 := (((AEDeriv.id_mul (-α) 0 T).exp hT).mul
    ((AEDeriv.const y₀ 0 T).add (AEDeriv.integral (exp_mul_integrable (α := α) hJ) hT)))
  refine AEDeriv.congr_deriv h1 fun t => ?_
  have e : Real.exp (-α * t) * Real.exp (α * t) = 1 := by rw [← Real.exp_add]; simp
  simp only [relax]
  linear_combination J t * e

/-- Every solution is this one. -/
theorem eq_relax (hT : 0 ≤ T) (hJ : IntervalIntegrable J volume 0 T)
    (hy : AEDeriv y (fun t => J t - α * y t) 0 T) (h0 : y 0 = y₀) : y T = relax α y₀ J T := by
  have h1 := hy.sub (relax_deriv (α := α) (y₀ := y₀) hT hJ)
  have h2 := h1.exp_le hT (K := α) (ae_of_all _ fun t _ => by linarith)
  have h3 := (h1.const_mul (-1)).exp_le hT (K := α) (ae_of_all _ fun t _ => by linarith)
  simp only [h0, relax_zero, sub_self, mul_zero, zero_mul] at h2 h3
  have h4 := Real.exp_pos (α * T)
  have h5 := nonneg_of_mul_nonneg_left h2 h4
  have h6 := nonneg_of_mul_nonneg_left h3 h4
  linarith

theorem relax_nonneg (hT : 0 ≤ T) (h0 : 0 ≤ y₀) (hJ : ∀ t ∈ Icc 0 T, 0 ≤ J t) : 0 ≤ relax α y₀ J T :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg h0
    (intervalIntegral.integral_nonneg hT fun s hs => mul_nonneg (Real.exp_pos _).le (hJ s hs)))

theorem relax_sub_le (hT : 0 ≤ T) (hα : 0 ≤ α) (hJ : IntervalIntegrable J volume 0 T)
    (hJ' : IntervalIntegrable J' volume 0 T) :
    |relax α y₀ J T - relax α y₀ J' T| ≤ ∫ s in 0..T, |J s - J' s| := by
  have e : relax α y₀ J T - relax α y₀ J' T =
      ∫ s in 0..T, Real.exp (-α * T) * (Real.exp (α * s) * J s - Real.exp (α * s) * J' s) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (exp_mul_integrable hJ)
      (exp_mul_integrable hJ'), relax, relax]
    ring
  rw [e]
  refine intervalIntegral.norm_integral_le_of_norm_le (f := fun s => Real.exp (-α * T) *
    (Real.exp (α * s) * J s - Real.exp (α * s) * J' s)) hT (ae_of_all _ fun s hs => ?_) (hJ.sub hJ').abs
  rw [← mul_sub, ← mul_assoc, ← Real.exp_add, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
  nlinarith [hs.2]

theorem relax_continuous (hJ : ∀ a b, IntervalIntegrable J volume a b) : Continuous (relax α y₀ J) := by
  have h1 : Continuous fun t => ∫ s in 0..t, Real.exp (α * s) * J s :=
    intervalIntegral.continuous_primitive (fun a b => (hJ a b).continuousOn_mul
      (by fun_prop : Continuous fun s => Real.exp (α * s)).continuousOn) 0
  unfold relax
  fun_prop

end relax

end SIRS.InfectionAge
