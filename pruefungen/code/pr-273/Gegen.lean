module

public import SIRS.AgeStructure.ConvergenceMain

/-! Counterchecks on pull request 273: what is false, and that no case of the theorem is empty. -/

@[expose] public section

open Set Filter Topology MeasureTheory SIRS.AgeStructure

namespace Pruefer

/-- `UniqueTheorem` without the condition on the rates is false. -/
theorem without_slow : ¬ ∀ P : Params, P.Valid → P.Separable →
    ∃ r, P.HasR0 r ∧ (r ≤ 1 → ∀ S I R : ℝ → ℝ, ¬ P.IsEndemicAE S I R) ∧
      (1 < r → ∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R ∧ ∀ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' →
        EqOn S' S (Icc 0 P.ω) ∧ EqOn I' I (Icc 0 P.ω) ∧ EqOn R' R (Icc 0 P.ω)) := by
  intro h
  obtain ⟨hV, hS, ⟨r, hr, h10, -⟩, S₁, I₁, R₁, S₂, I₂, R₂, S₃, I₃, R₃, e1, e2, -, hf⟩ :=
    counterexample 1 one_pos
  obtain ⟨r', hr', -, hu⟩ := h _ hV hS
  obtain ⟨S, I, R, -, u⟩ := hu (by rw [← hr.unique hr']; linarith)
  have a1 := (u S₁ I₁ R₁ ⟨e1.1.ae hV, e1.2⟩).2.1
  have a2 := (u S₂ I₂ R₂ ⟨e2.1.ae hV, e2.2⟩).2.1
  have hω := hV.ω_pos
  have := (hf 0 ⟨le_rfl, hω⟩).2.1
  refine this.ne ?_
  rw [Params.force, Params.force]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le hω.le] at hσ
  simp only [a1 hσ, a2 hσ]

/-- Under the assumptions there is an equilibrium with infection if and only if `1 < R0`. -/
theorem endemic_iff {P : Params} (hV : P.Valid) (hS : P.Separable) (hL : P.SlowRecovery) {r : ℝ}
    (hr : P.HasR0 r) : (∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R) ↔ 1 < r := by
  obtain ⟨r', hr', h1, h2⟩ := unique_equilibrium P hV hS hL
  rw [hr.unique hr']
  refine ⟨fun ⟨S, I, R, h⟩ => not_le.1 fun hle => h1 hle S I R h, fun h => ?_⟩
  obtain ⟨S, I, R, h, -⟩ := h2 h
  exact ⟨S, I, R, h⟩

/-- The example with the transmission rate multiplied by `c`. -/
noncomputable def scaled (c : ℝ) : Params := { slowRates 1 with β := fun a σ => c * (slowRates 1).β a σ }

theorem scaled_all {c : ℝ} (hc : 0 < c) : (scaled c).Valid ∧ (scaled c).Separable ∧
    (scaled c).SlowRecovery ∧ ∃ r, (scaled c).HasR0 r ∧ 10 * c < r ∧ r < 10.001 * c := by
  obtain ⟨v, ⟨β₁, β₂, m1, m2, ⟨C, hC⟩, hβ⟩, hL, r, ⟨hr0, K, hK, hKr⟩, h1, h2⟩ := example_unique 1 one_pos
  refine ⟨⟨v.ω_pos, v.B_pos, v.m_measurable, v.μ_measurable, v.γ_measurable, v.δ_measurable,
    v.β_measurable.const_mul c, ?_, v.μ_nonneg, v.μ_integrable, v.μ_infinite, v.net_reproduction, ?_, ?_⟩,
    ⟨fun a => c * β₁ a, β₂, m1.const_mul c, m2, ⟨max (c * C) C, fun a ha => ?_⟩, fun a ha σ hσ => ?_⟩, hL,
    c * r, ⟨by positivity, (c : ℂ) • K, fun φ => ?_, ?_⟩, by nlinarith, by nlinarith⟩
  · obtain ⟨D, hD⟩ := v.bounded
    refine ⟨max D (c * D), fun a ha => ?_⟩
    obtain ⟨d1, d2, d3, d4⟩ := hD a ha
    exact ⟨⟨d1.1, d1.2.trans (le_max_left _ _)⟩, ⟨d2.1, d2.2.trans (le_max_left _ _)⟩,
      ⟨d3.1, d3.2.trans (le_max_left _ _)⟩, fun σ hσ => ⟨mul_nonneg hc.le (d4 σ hσ).1,
        (mul_le_mul_of_nonneg_left (d4 σ hσ).2 hc.le).trans (le_max_right _ _)⟩⟩
  · obtain ⟨d, hd, k, hk, h⟩ := v.oldest_infect
    exact ⟨d, hd, c * k, mul_pos hc hk, fun a ha σ hσ => mul_le_mul_of_nonneg_left (h a ha σ hσ) hc.le⟩
  · intro ε hε
    obtain ⟨h₀, hh, H⟩ := v.continuous_in_mean (ε / c) (by positivity)
    refine ⟨h₀, hh, fun h hh' σ => ?_⟩
    have e : ∀ a, (scaled c).βext a σ = c * (slowRates 1).βext a σ := fun a => by
      
      change (if a ∈ Ioo 0 (slowRates 1).ω ∧ σ ∈ Ioo 0 (slowRates 1).ω then c * (slowRates 1).β a σ else 0)
        = c * (if a ∈ Ioo 0 (slowRates 1).ω ∧ σ ∈ Ioo 0 (slowRates 1).ω then (slowRates 1).β a σ else 0)
      rw [mul_ite, mul_zero]
    have := mul_le_mul_of_nonneg_left (H h hh' σ) hc.le
    rw [mul_div_cancel₀ _ hc.ne', ← intervalIntegral.integral_const_mul] at this
    simp only [e, ← mul_sub, abs_mul, abs_of_pos hc]
    exact this
  · obtain ⟨c1, c2⟩ := hC a ha
    exact ⟨⟨mul_nonneg hc.le c1.1, (mul_le_mul_of_nonneg_left c1.2 hc.le).trans (le_max_left _ _)⟩,
      c2.1, c2.2.trans (le_max_right _ _)⟩
  · change c * (slowRates 1).β a σ = c * β₁ a * β₂ σ
    rw [hβ a ha σ hσ]; ring
  · have e : ∀ a, (scaled c).nextGen φ a = (c : ℂ) * (slowRates 1).nextGen φ a := fun a => by
      rw [Params.nextGen, Params.nextGen, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ => ?_
      change ((c * (slowRates 1).β a σ * (slowRates 1).pop σ : ℝ) : ℂ) * _ = _
      push_cast; simp only [mul_assoc]; rfl
    filter_upwards [hK φ, Lp.coeFn_smul (c : ℂ) (K φ)] with a h3 h4
    refine h4.trans ?_
    change (c : ℂ) * K φ a = _
    rw [h3]; exact (e a).symm
  · have h3 := spectralRadius_smul (c : ℂ) K
    refine h3.trans ?_
    rw [hKr, ENNReal.ofReal_mul hc.le]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le]

/-- The case `R0 ≤ 1` is not empty: rates with `0.5 < R0 < 0.6`, and no equilibrium with infection. -/
theorem below_one : (scaled (1 / 20)).Valid ∧ (scaled (1 / 20)).Separable ∧ (scaled (1 / 20)).SlowRecovery ∧
    (∃ r, (scaled (1 / 20)).HasR0 r ∧ 0.5 < r ∧ r < 0.6) ∧
    ∀ S I R : ℝ → ℝ, ¬ (scaled (1 / 20)).IsEndemicAE S I R := by
  obtain ⟨a, b, c, r, h, h1, h2⟩ := scaled_all (c := 1 / 20) (by norm_num)
  refine ⟨a, b, c, ⟨r, h, by linarith, by linarith⟩, fun S I R E => ?_⟩
  have := (endemic_iff a b c h).1 ⟨S, I, R, E⟩
  linarith

/-- The case `1 < R0` is not empty: rates for which the equilibrium with infection exists. -/
theorem above_one : ∃ S I R : ℝ → ℝ, (slowRates 1).IsEndemicAE S I R := by
  obtain ⟨a, b, c, r, h, h1, -⟩ := example_unique 1 one_pos
  exact (endemic_iff a b c h).2 (by linarith)

/-! ### Solutions that depend on time -/

/-- What `ConvergenceTheorem` claims for the rates `P`. `inf` is the condition that somebody is infected. -/
def Settles (P : Params) (inf : (ℝ → ℝ → ℝ) → Prop) : Prop :=
  ∃ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' ∧ ∀ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R → inf I →
    TendstoUniformlyOn S S' atTop (Icc 0 P.ω) ∧ TendstoUniformlyOn I I' atTop (Icc 0 P.ω) ∧
      TendstoUniformlyOn R R' atTop (Icc 0 P.ω)

/-- Somebody is infected at some time. -/
def Infected (P : Params) (I : ℝ → ℝ → ℝ) : Prop := ∃ t > 0, 0 < ∫ a in 0..P.ω, I t a

theorem settles : ConvergenceTheorem ↔ ∀ P : Params, P.Valid → P.Separable → P.SlowRecovery →
    (∃ r, P.HasR0 r ∧ 1 < r) → Settles P (Infected P) := Iff.rfl

/-- In an equilibrium with infection somebody is infected. -/
theorem infected_const {P : Params} (hω : 0 < P.ω) {S I R : ℝ → ℝ} (E : P.IsEndemicAE S I R) :
    Infected P fun _ => I := by
  obtain ⟨a, ha, hp⟩ := E.2
  refine ⟨1, one_pos, intervalIntegral.integral_pos hω E.1.continuous.2.1
    (fun x hx => (E.1.nonneg x (Ioc_subset_Icc_self hx)).2.1) ⟨a, Ioo_subset_Icc_self ha, hp⟩⟩

/-- Every equilibrium with infection is the limit. -/
theorem Settles.eq {P : Params} (hω : 0 < P.ω) (h : Settles P (Infected P)) :
    ∃ I' : ℝ → ℝ, ∀ S I R : ℝ → ℝ, P.IsEndemicAE S I R → EqOn I I' (Icc 0 P.ω) := by
  obtain ⟨S', I', R', -, c⟩ := h
  refine ⟨I', fun S I R E a ha => ?_⟩
  have := (c _ _ _ ((P.isEquilibriumAE_iff S I R).1 E.1) (infected_const hω E)).2.1.tendsto_at ha
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- `ConvergenceTheorem` without the condition on the rates is false. -/
theorem convergence_without_slow : ¬ ∀ P : Params, P.Valid → P.Separable → (∃ r, P.HasR0 r ∧ 1 < r) →
    Settles P (Infected P) := by
  intro h
  obtain ⟨hV, hS, ⟨r, hr, h10, -⟩, S₁, I₁, R₁, S₂, I₂, R₂, S₃, I₃, R₃, e1, e2, -, hf⟩ :=
    counterexample 1 one_pos
  have hω := hV.ω_pos
  obtain ⟨I', u⟩ := (h _ hV hS ⟨r, hr, by linarith⟩).eq hω
  have a1 := u S₁ I₁ R₁ ⟨e1.1.ae hV, e1.2⟩
  have a2 := u S₂ I₂ R₂ ⟨e2.1.ae hV, e2.2⟩
  refine (hf 0 ⟨le_rfl, hω⟩).2.1.ne ?_
  rw [Params.force, Params.force]
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le hω.le] at hσ
  simp only [a1 hσ, a2 hσ]

/-- `ConvergenceTheorem` without the condition `1 < R0` is false. -/
theorem convergence_without_R0 : ¬ ∀ P : Params, P.Valid → P.Separable → P.SlowRecovery →
    Settles P (Infected P) := by
  intro h
  obtain ⟨a, b, c, -, no⟩ := below_one
  obtain ⟨S, I, R, E, -⟩ := h _ a b c
  exact no S I R E

/-- Nobody infected is an equilibrium. -/
theorem free {P : Params} (hV : P.Valid) : P.IsEquilibriumAE P.pop (fun _ => 0) (fun _ => 0) := by
  have hω := hV.ω_pos
  have z : ∀ a, AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : ℝ)) 0 a := fun a => (AEDeriv.const 0 0 a).1
  refine ⟨⟨pop_continuousOn hV, continuousOn_const, continuousOn_const⟩,
    fun a ha => ⟨(pop_deriv hV ha).1, z a, z a⟩, fun a _ => ⟨pop_nonneg hV a, le_rfl, le_rfl⟩,
    fun a _ => by ring, ?_, ⟨rfl, rfl⟩, ?_⟩
  · have e : ∫ a in 0..P.ω, P.m a * (P.pop a + 0 + 0) = P.B * ∫ a in 0..P.ω, P.m a * P.survival a := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun a _ => ?_
      simp only [Params.pop]; ring
    rw [e, hV.net_reproduction, mul_one, pop_zero hV]
  · have hq : ∀ q : ℚ, ∀ᵐ t, (q : ℝ) < P.ω → t ∈ Ioo 0 (q : ℝ) → HasDerivAt P.pop (-P.μ t * P.pop t) t := by
      intro q
      by_cases h : (q : ℝ) ∈ Ioo 0 P.ω
      · filter_upwards [(pop_deriv hV h).2] with t e _ ht using e ht
      · exact ae_of_all _ fun t h1 h2 => absurd ⟨h2.1.trans h2.2, h1⟩ h
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_all_iff.2 hq] with t h1 ht
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn ht.2
    have f0 : P.force (fun _ => 0) t = 0 := by simp [Params.force]
    rw [f0]
    exact ⟨(h1 q q2 ⟨ht.1, q1⟩).congr_deriv (by ring), (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring),
      (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)⟩

/-- `ConvergenceTheorem` without somebody infected is false. -/
theorem convergence_without_infection : ¬ ∀ P : Params, P.Valid → P.Separable → P.SlowRecovery →
    (∃ r, P.HasR0 r ∧ 1 < r) → Settles P fun _ => True := by
  intro h
  obtain ⟨a, b, c, r, hr, h1, -⟩ := example_unique 1 one_pos
  obtain ⟨S', I', R', E, conv⟩ := h _ a b c ⟨r, hr, by linarith⟩
  obtain ⟨x, hx, hp⟩ := E.2
  have := (conv _ _ _ ((Params.isEquilibriumAE_iff _ _ _ _).1 (free a)) trivial).2.1.tendsto_at
    (Ioo_subset_Icc_self hx)
  exact hp.ne (tendsto_nhds_unique tendsto_const_nhds this)

end Pruefer

#print axioms Pruefer.without_slow
#print axioms Pruefer.endemic_iff
#print axioms Pruefer.below_one
#print axioms Pruefer.above_one
#print axioms unique_equilibrium
#print axioms uniquenessClaimSlow
#print axioms example_unique
#print axioms Params.IsEquilibrium.ae
#print axioms exists_sys
#print axioms Sys.bound
#print axioms Sys.unique
#print axioms convergence
#print axioms Pruefer.convergence_without_slow
#print axioms Pruefer.convergence_without_R0
#print axioms Pruefer.convergence_without_infection
