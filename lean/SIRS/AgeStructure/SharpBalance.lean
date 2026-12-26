module

public import SIRS.AgeStructure.Equilibrium

@[expose] public section

/-!
# Three pressures that reproduce themselves

In the setting of `Balance`, `Setting.exists_three` says: if the infected under the pressure `1` exert less than
the pressure `1`, and those under the pressure `2` more than the pressure `2`, the threshold is above `1`, and
there are three pressures that reproduce themselves. The proof extends that of `Setting.exists_balance`.

`Params.IsEndemicAE.pointwise` leads from the equations at almost every age to the equations at every age at
which the rates are continuous.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

namespace Setting

variable {C T ℓ : ℝ} {g w b H : ℝ → ℝ}

theorem exists_three (S : Setting C T ℓ g w b H) {A y : ℝ → ℝ} (hA : First g w b T A y)
    {i₁ r₁ i₂ r₂ : ℝ → ℝ} (h1 : Cohort g w (fun t => 1 * b t) T i₁ r₁)
    (h2 : Cohort g w (fun t => 2 * b t) T i₂ r₂) (e1 : ∫ t in 0..T, H t * i₁ t < 1)
    (e2 : 2 < ∫ t in 0..T, H t * i₂ t) :
    1 < ∫ t in 0..T, H t * A t ∧ ∃ J₁ J₂ J₃ : ℝ, 0 < J₁ ∧ J₁ < J₂ ∧ J₂ < J₃ ∧
      ∀ J, J = J₁ ∨ J = J₂ ∨ J = J₃ →
        ∃ i r, Cohort g w (fun t => J * b t) T i r ∧ ∫ t in 0..T, H t * i t = J := by
  have hT := S.T_pos.le
  have hC := S.C_nonneg
  have hR : 1 < ∫ t in 0..T, H t * A t := by
    have h3 := S.integral_mono (h2.dx.continuousOn hT) ((hA.dx.continuousOn hT).const_mul 2)
      fun t ht => S.le_first hA zero_le_two h2 (Ioo_subset_Icc_self ht)
    have e : ∫ t in 0..T, H t * (2 * A t) = 2 * ∫ t in 0..T, H t * A t := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
    linarith
  refine ⟨hR, ?_⟩
  set N := ∫ t in 0..T, H t * 1 with hN
  have hN0 : 0 ≤ N := by
    have := S.integral_mono (f₁ := fun _ => 0) (f₂ := fun _ => 1) continuousOn_const continuousOn_const
      fun _ _ => zero_le_one
    simpa only [mul_zero, intervalIntegral.integral_zero] using this
  set M := N + 2 with hM
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hg := S.up S.hg hM1
  have hw := S.up S.hw hM1
  have hl : ∀ J ∈ Icc 0 M, Rate (C * M) (fun t => J * b t) := fun J hJ => S.rate hJ.1 hJ.2 hM1
  have hex : ∀ J, ∃ i r, J ∈ Icc 0 M → Cohort g w (fun t => J * b t) T i r := fun J => by
    by_cases hJ : J ∈ Icc 0 M
    · obtain ⟨i, r, h1⟩ := exists_cohort hT hg hw (hl J hJ); exact ⟨i, r, fun _ => h1⟩
    · exact ⟨0, 0, fun h => absurd h hJ⟩
  choose I R hI using hex
  have hIc : ∀ J ∈ Icc 0 M, ContinuousOn (I J) (Icc 0 T) := fun J hJ => (hI J hJ).dx.continuousOn hT
  set K := sysBound (C * M) T with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  -- the shares are Lipschitz in `J`
  have hclose : ∀ J ∈ Icc 0 M, ∀ J' ∈ Icc 0 M, ∀ t ∈ Icc 0 T,
      |I J' t - I J t| ≤ K * (C * |J' - J|) ∧ |R J' t - R J t| ≤ K * (C * |J' - J|) := by
    intro J hJ J' hJ' t ht
    refine (hI J hJ).close (hI J' hJ') hg hw (hl J hJ) (hl J' hJ') (by positivity) (ae_of_all _ fun t _ => ?_) ht
    rw [← sub_mul, abs_mul, abs_of_nonneg (S.hb.nonneg t), mul_comm]
    exact mul_le_mul_of_nonneg_right (S.hb.le t) (abs_nonneg _)
  set F : ℝ → ℝ := fun J => ∫ t in 0..T, H t * I J t with hF
  have hFc : ContinuousOn F (Icc 0 M) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K * C * N, by positivity⟩) fun J' hJ' J hJ => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, hF]
    change _ ≤ K * C * N * |J' - J|
    simp only
    rw [← intervalIntegral.integral_sub (S.int_mul (hIc J' hJ')) (S.int_mul (hIc J hJ))]
    have e : K * C * N * |J' - J| = ∫ t in 0..T, H t * (K * (C * |J' - J|)) := by
      rw [intervalIntegral.integral_mul_const, hN, intervalIntegral.integral_mul_const]; ring
    rw [e, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).1
      (S.H_int.mul_const (K * (C * |J' - J|)))) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (S.H_nonneg t ht), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hclose J hJ J' hJ' t (Ioo_subset_Icc_self ht)).1 (S.H_nonneg t ht)
  -- too little at the right end
  have hright : F M ≤ N := by
    have hMm : M ∈ Icc 0 M := ⟨hM0, le_rfl⟩
    refine S.integral_mono (hIc M hMm) continuousOn_const fun t ht => ?_
    obtain ⟨-, n2, n3⟩ := (hI M hMm).shares_nonneg hg hw (hl M hMm) (Ioo_subset_Icc_self ht)
    linarith
  -- enough for small `J`
  set R₀ := ∫ t in 0..T, H t * A t
  set D := 2 * (K * C) with hD
  have hD0 : 0 ≤ D := by positivity
  set ε := min 1 ((R₀ - 1) / (2 * (D + 1) * R₀)) with hε
  have hRp : 0 < R₀ := by linarith
  have hε0 : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεM : ε ∈ Icc 0 M := ⟨hε0.le, hε1.trans hM1⟩
  have h0M : (0 : ℝ) ∈ Icc 0 M := ⟨le_rfl, hM0⟩
  have hzero : ∀ t ∈ Icc 0 T, I 0 t = 0 ∧ R 0 t = 0 := by
    have h1 : Cohort g w (fun t => 0 * b t) T (fun _ => 0) (fun _ => 0) :=
      ⟨rfl, rfl, (AEDeriv.const 0 0 T).congr_deriv fun t => by ring,
        (AEDeriv.const 0 0 T).congr_deriv fun t => by ring⟩
    exact fun t ht => h1.unique (hI 0 h0M) hg hw (hl 0 h0M) (hl 0 h0M) (ae_of_all _ fun _ _ => rfl) ht
  have hsus : ∀ t ∈ Icc 0 T, 1 - D * ε ≤ 1 - I ε t - R ε t := fun t ht => by
    obtain ⟨c1, c2⟩ := hclose 0 h0M ε hεM t ht
    rw [(hzero t ht).1, sub_zero, sub_zero, abs_of_pos hε0] at c1
    rw [(hzero t ht).2, sub_zero, sub_zero, abs_of_pos hε0] at c2
    rw [hD]; linarith [le_abs_self (I ε t), le_abs_self (R ε t)]
  have hleft : ε ≤ F ε := by
    have h1 := S.integral_mono ((hA.dx.continuousOn hT).const_mul ((1 - D * ε) * ε)) (hIc ε hεM)
      fun t ht => S.first_le hA hε0.le (hI ε hεM) hsus (Ioo_subset_Icc_self ht)
    have e2 : ∫ t in 0..T, H t * ((1 - D * ε) * ε * A t) = (1 - D * ε) * ε * R₀ := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
    rw [e2] at h1
    refine le_trans ?_ h1
    have h2 : ε * (2 * (D + 1) * R₀) ≤ R₀ - 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h3 : 1 ≤ (1 - D * ε) * R₀ := by
      nlinarith [mul_nonneg hε0.le hRp.le, mul_nonneg hD0 (mul_nonneg hε0.le hRp.le)]
    nlinarith
  -- the given cohorts
  have same : ∀ {J : ℝ} {i r : ℝ → ℝ}, J ∈ Icc 0 M → Cohort g w (fun t => J * b t) T i r →
      F J = ∫ t in 0..T, H t * i t := fun {J i r} hJ h => by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    simp only [(h.unique (hI J hJ) hg hw (hl J hJ) (hl J hJ) (ae_of_all _ fun _ _ => rfl) ht).1]
  have hone : F 1 < 1 := by rwa [same ⟨zero_le_one, hM1⟩ h1]
  have htwo : 2 < F 2 := by rwa [same ⟨zero_le_two, by linarith⟩ h2]
  have hcont : ContinuousOn (fun J => F J - J) (Icc 0 M) := hFc.sub continuousOn_id
  obtain ⟨J₁, m1, z1⟩ := intermediate_value_Icc' hε1 (hcont.mono (Icc_subset_Icc hε0.le hM1))
    (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨J₂, m2, z2⟩ := intermediate_value_Icc one_le_two (hcont.mono (Icc_subset_Icc zero_le_one (by linarith)))
    (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨J₃, m3, z3⟩ := intermediate_value_Icc' (show 2 ≤ M by linarith)
    (hcont.mono (Icc_subset_Icc zero_le_two le_rfl)) (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
  simp only at z1 z2 z3
  have n1 : J₁ ≠ 1 := by rintro rfl; linarith
  have n2 : J₂ ≠ 2 := by rintro rfl; linarith
  refine ⟨J₁, J₂, J₃, hε0.trans_le m1.1, (lt_of_le_of_ne m1.2 n1).trans_le m2.1,
    (lt_of_le_of_ne m2.2 n2).trans_le m3.1, fun J hJ => ?_⟩
  have hJM : J ∈ Icc 0 M := by
    rcases hJ with rfl | rfl | rfl
    · exact ⟨hε0.le.trans m1.1, m1.2.trans hM1⟩
    · exact ⟨zero_le_one.trans m2.1, m2.2.trans (by linarith)⟩
    · exact ⟨zero_le_two.trans m3.1, m3.2⟩
  refine ⟨I J, R J, hI J hJM, ?_⟩
  rcases hJ with rfl | rfl | rfl
  · exact sub_eq_zero.1 z1
  · exact sub_eq_zero.1 z2
  · exact sub_eq_zero.1 z3

end Setting

/-! ### From almost every age to every age at which the rates are continuous -/

theorem AEDeriv.hasDerivAt {f f' : ℝ → ℝ} {a b t : ℝ} (H : AEDeriv f f' a b) (ht : t ∈ Ioo a b)
    (hc : ContinuousAt f' t) : HasDerivAt f (f' t) t := by
  have hab : a ≤ b := ht.1.le.trans ht.2.le
  have hi := H.intervalIntegrable hab
  have hm : StronglyMeasurableAtFilter f' (𝓝 t) volume :=
    ⟨Ioc a b, Ioc_mem_nhds ht.1 ht.2, hi.1.aestronglyMeasurable⟩
  have h1 := (intervalIntegral.integral_hasDerivAt_right (hi.mono_set (by
    rw [uIcc_of_le ht.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2.le)) hm hc).const_add (f a)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
  rw [(H.mono le_rfl hx.1 hx.2).integral_eq hx.1]; ring

theorem Params.IsEndemicAE.pointwise {P : Params} {S I R : ℝ → ℝ} (h : P.IsEndemicAE S I R) {F : Set ℝ}
    (hF : F.Finite) (hc : ∀ a ∈ Ioo 0 P.ω, a ∉ F → ContinuousAt P.μ a ∧ ContinuousAt P.γ a ∧
      ContinuousAt P.δ a ∧ ContinuousAt (P.force I) a) : P.IsEndemic S I R := by
  obtain ⟨E, hI⟩ := h
  refine ⟨⟨E.continuous, E.nonneg, E.total, E.births, E.newborn, F, hF, fun a ha haF => ?_⟩, hI⟩
  obtain ⟨c1, c2, c3, c4⟩ := hc a ha haF
  obtain ⟨x, hax, hx⟩ := exists_between ha.2
  have hn : Icc 0 P.ω ∈ 𝓝 a := Icc_mem_nhds ha.1 ha.2
  have cS := E.continuous.1.continuousAt hn
  have cI := E.continuous.2.1.continuousAt hn
  have cR := E.continuous.2.2.continuousAt hn
  obtain ⟨a1, a2, a3⟩ := E.absolutelyContinuous x ⟨ha.1.trans hax, hx⟩
  have heq := (ae_restrict_iff' measurableSet_Ioo).1 E.equations
  have hs : ∀ {t}, t ∈ Ioo 0 x → t ∈ Ioo 0 P.ω := fun ht => ⟨ht.1, ht.2.trans hx⟩
  exact ⟨AEDeriv.hasDerivAt (f' := fun a => -(P.μ a + P.force I a) * S a + P.δ a * R a)
      ⟨a1, heq.mono fun t h ht => (h (hs ht)).1⟩ ⟨ha.1, hax⟩ (((c1.add c4).neg.mul cS).add (c3.mul cR)),
    AEDeriv.hasDerivAt (f' := fun a => P.force I a * S a - (P.μ a + P.γ a) * I a)
      ⟨a2, heq.mono fun t h ht => (h (hs ht)).2.1⟩ ⟨ha.1, hax⟩ ((c4.mul cS).sub ((c1.add c2).mul cI)),
    AEDeriv.hasDerivAt (f' := fun a => P.γ a * I a - (P.μ a + P.δ a) * R a)
      ⟨a3, heq.mono fun t h ht => (h (hs ht)).2.2⟩ ⟨ha.1, hax⟩ ((c2.mul cI).sub ((c1.add c3).mul cR))⟩

end SIRS.AgeStructure
