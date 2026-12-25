module

public import SIRS.AgeStructure.Main
public import SIRS.AgeStructure.Equilibrium

@[expose] public section

/-!
# SIRS with age structure: exactly one equilibrium with infection

`unique_equilibrium` proves `UniqueTheorem`: if at almost every age the recovery rate is at most twice the
rate at which immunity is lost, there is exactly one equilibrium with infection for `1 < R0`, and none for
`R0 ≤ 1`. `uniquenessClaimSlow` carries this over to the equilibria of `Statement`, and `example_unique` gives
rates that satisfy the assumptions.
-/

open Set MeasureTheory
open scoped Interval

namespace SIRS.AgeStructure

theorem unique_equilibrium : UniqueTheorem := by
  intro P hV hS hL
  obtain ⟨C, ℓ, b, h, M⟩ := exists_mix hV hS
  have hT := hV.ω_pos.le
  have hslow := M.slow hL
  have hC := M.setting.C_nonneg
  obtain ⟨A, y, hA⟩ : ∃ A y, Setting.First (cut P P.γ) (cut P P.δ) b P.ω A y :=
    exists_sys hT hC M.setting.hg M.setting.hw ⟨measurable_const, fun _ => le_rfl, fun _ => hC⟩
      M.setting.hb.measurable (D := C) fun t => by
        rw [abs_of_nonneg (M.setting.hb.nonneg t)]; exact M.setting.hb.le t
  refine ⟨_, M.hasR0 hA, fun hr S I R E => ?_, fun hr => ?_⟩
  · obtain ⟨J, i, r, hJ, H, e, -⟩ := M.balance E
    exact absurd (M.setting.one_lt hslow hA hJ H e) (not_lt.2 hr)
  · obtain ⟨J, i, r, hJ, H, e⟩ := M.setting.exists_balance hA hr
    refine ⟨_, _, _, M.isEndemicAE hJ H e, fun S' I' R' E' => ?_⟩
    obtain ⟨J', i', r', hJ', H', e', hE⟩ := M.balance E'
    have hJJ : J' = J := M.setting.unique hslow hJ' hJ H' H e' e
    subst hJJ
    obtain ⟨hg, hw, hl⟩ := M.rates hJ'.le
    have hu := fun a (ha : a ∈ Icc 0 P.ω) => H.unique H' hg hw hl hl (ae_of_all _ fun _ _ => rfl) ha
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · simp only [(hE a ha).1, (hu a ha).1, (hu a ha).2]
    · simp only [(hE a ha).2.1, (hu a ha).1]
    · simp only [(hE a ha).2.2, (hu a ha).2]

/-- A function whose derivative is bounded by `μ * M + D` outside finitely many points is absolutely
continuous. -/
theorem ac_of_deriv {f g μ : ℝ → ℝ} {a M D : ℝ} (ha : 0 < a) (hf : ContinuousOn f (Icc 0 a))
    {F : Set ℝ} (hF : F.Finite) (hd : ∀ x ∈ Ioo 0 a, x ∉ F → HasDerivAt f (g x) x)
    (hμ : IntervalIntegrable μ volume 0 a) (hb : ∀ x ∈ Ioo 0 a, |g x| ≤ μ x * M + D) :
    AbsolutelyContinuousOnInterval f 0 a := by
  have hae : ∀ᵐ x ∂volume.restrict (Ι (0:ℝ) a), x ∈ Ioo 0 a ∧ x ∉ F := by
    rw [uIoc_of_le ha.le, ← restrict_Ioo_eq_restrict_Ioc]
    have h2 : ∀ᵐ x ∂volume.restrict (Ioo 0 a), x ∉ F :=
      ae_restrict_of_ae (hF.countable.ae_notMem volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h2] with x h h' using ⟨h, h'⟩
  have hi : IntervalIntegrable (deriv f) volume 0 a := by
    refine IntervalIntegrable.mono_fun' (g := fun x => μ x * M + D)
      ((hμ.mul_const M).add intervalIntegrable_const) (measurable_deriv f).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [(hd x hx.1 hx.2).deriv]
    exact hb x hx.1
  have key : ∀ x ∈ Icc 0 a, ∫ t in (0:ℝ)..x, deriv f t = f x - f 0 := by
    intro x hx
    refine integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hx.1 hF.countable
      (hf.mono (Icc_subset_Icc_right hx.2)) (fun y hy => ?_)
      (hi.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le ha.le]; exact Icc_subset_Icc_right hx.2))
    have h := hd y ⟨hy.1.1, hy.1.2.trans_le hx.2⟩ hy.2
    rwa [h.deriv]
  have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 a :=
    (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (h1.add h2).congr fun x hx => ?_
  rw [uIcc_of_le ha.le] at hx
  simp [key x hx]

/-- Every equilibrium of `Statement` is one of `UniqueStatement`. -/
theorem Params.IsEquilibrium.ae {P : Params} {S I R : ℝ → ℝ} (h : P.IsEquilibrium S I R) (hP : P.Valid) :
    P.IsEquilibriumAE S I R := by
  obtain ⟨F, hF, heq⟩ := h.equations
  obtain ⟨C, hC⟩ := hP.bounded
  have hω := hP.ω_pos
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ Icc 0 P.ω, |S x| ≤ M ∧ |I x| ≤ M ∧ |R x| ≤ M := by
    obtain ⟨M1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous.1
    obtain ⟨M2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous.2.1
    obtain ⟨M3, h3⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous.2.2
    refine ⟨max M1 (max M2 M3), fun x hx => ⟨?_, ?_, ?_⟩⟩
    · exact (h1 x hx).trans (le_max_left _ _)
    · exact (h2 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h3 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hω.le⟩).1
  have hC0 : 0 ≤ C := by
    have := (hC (P.ω / 2) ⟨by linarith, by linarith⟩).1
    exact this.1.trans this.2
  have hforce : ∀ a ∈ Ioo 0 P.ω, |P.force I a| ≤ C * M * P.ω := by
    intro a ha
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := P.ω) (C := C * M)
      (f := fun σ => P.β a σ * I σ) (by
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) P.ω)] with σ hσ hσ'
        rw [uIoc_of_le hω.le] at hσ'
        have h2 : σ ∈ Ioo 0 P.ω := ⟨hσ'.1, lt_of_le_of_ne hσ'.2 hσ⟩
        have h3 := (hC a ha).2.2.2 σ h2
        rw [norm_mul]
        exact mul_le_mul (by rw [Real.norm_of_nonneg h3.1]; exact h3.2)
          (hM σ (Ioo_subset_Icc_self h2)).2.1 (norm_nonneg _) hC0)
    rwa [sub_zero, abs_of_pos hω] at this
  refine ⟨h.continuous, fun a ha => ?_, h.nonneg, h.total, h.births, h.newborn, ?_⟩
  · have hsub : ∀ x ∈ Ioo 0 a, x ∈ Ioo 0 P.ω := fun x hx => ⟨hx.1, hx.2.trans ha.2⟩
    have hc : Icc 0 a ⊆ Icc 0 P.ω := Icc_subset_Icc_right ha.2.le
    have bnd : ∀ u v x : ℝ, |u| ≤ v → |x| ≤ M → |u * x| ≤ v * M := fun u v x h1 h2 => by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have B : ∀ x ∈ Ioo 0 a, |P.μ x * S x| ≤ P.μ x * M ∧ |P.μ x * I x| ≤ P.μ x * M ∧
        |P.μ x * R x| ≤ P.μ x * M ∧ |P.force I x * S x| ≤ C * M * P.ω * M ∧
        |P.δ x * R x| ≤ C * M ∧ |P.γ x * I x| ≤ C * M := by
      intro x hx
      have hx' := hsub x hx
      obtain ⟨m1, m2, m3⟩ := hM x (Ioo_subset_Icc_self hx')
      have hμ := (abs_of_nonneg (hP.μ_nonneg x hx')).le
      have hγ := (hC x hx').2.1
      have hδ := (hC x hx').2.2.1
      exact ⟨bnd _ _ _ hμ m1, bnd _ _ _ hμ m2, bnd _ _ _ hμ m3, bnd _ _ _ (hforce x hx') m1,
        bnd _ _ _ (by rw [abs_of_nonneg hδ.1]; exact hδ.2) m3,
        bnd _ _ _ (by rw [abs_of_nonneg hγ.1]; exact hγ.2) m2⟩
    have hμi := hP.μ_integrable a ha
    refine ⟨ac_of_deriv ha.1 (h.continuous.1.mono hc) hF (M := M) (D := C * M * P.ω * M + C * M)
        (fun x hx hxF => (heq x (hsub x hx) hxF).1) hμi fun x hx => ?_,
      ac_of_deriv ha.1 (h.continuous.2.1.mono hc) hF (M := M) (D := C * M * P.ω * M + C * M)
        (fun x hx hxF => (heq x (hsub x hx) hxF).2.1) hμi fun x hx => ?_,
      ac_of_deriv ha.1 (h.continuous.2.2.mono hc) hF (M := M) (D := C * M + C * M)
        (fun x hx hxF => (heq x (hsub x hx) hxF).2.2) hμi fun x hx => ?_⟩ <;>
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := B x hx
      simp only [abs_le] at *
      constructor <;> nlinarith
  · have h2 : ∀ᵐ x ∂volume.restrict (Ioo 0 P.ω), x ∉ F :=
      ae_restrict_of_ae (hF.countable.ae_notMem volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h2] with x h h' using heq x h h'

/-- The second claim follows from the first. -/
theorem uniquenessClaimSlow : UniquenessClaimSlow := by
  intro P hV hS hL ⟨r, hr, h1⟩ S I R S' I' R' h h'
  obtain ⟨r', hr', -, hu⟩ := unique_equilibrium P hV hS hL
  obtain ⟨S₀, I₀, R₀, -, u⟩ := hu (hr.unique hr' ▸ h1)
  obtain ⟨a1, a2, a3⟩ := u S I R ⟨h.1.ae hV, h.2⟩
  obtain ⟨b1, b2, b3⟩ := u S' I' R' ⟨h'.1.ae hV, h'.2⟩
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

/-- The assumptions can be satisfied together. -/
theorem example_unique : ExampleTheorem := by
  intro B hB
  have v := valid hB
  refine ⟨⟨v.ω_pos, v.B_pos, v.m_measurable, v.μ_measurable, v.γ_measurable, measurable_const,
    v.β_measurable, ?_, v.μ_nonneg, v.μ_integrable, v.μ_infinite, v.net_reproduction, v.oldest_infect,
    v.continuous_in_mean⟩, separable hB, ?_, r0, hasR0 hB, lt_r0, r0_lt⟩
  · obtain ⟨C, hC⟩ := v.bounded
    refine ⟨C + 5, fun a ha => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hC a ha
    refine ⟨⟨h1.1, h1.2.trans (by linarith)⟩, ⟨h2.1, h2.2.trans (by linarith)⟩,
      ⟨by norm_num [slowRates], by simp only [slowRates]; linarith [h3.1, h3.2]⟩, fun σ hσ => ?_⟩
    exact ⟨(h4 σ hσ).1, (h4 σ hσ).2.trans (by linarith)⟩
  · refine ae_of_all _ fun a => ?_
    simp only [slowRates, rates]
    split_ifs <;> norm_num

end SIRS.AgeStructure
