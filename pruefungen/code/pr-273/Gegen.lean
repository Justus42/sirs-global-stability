module

public import SIRS.AgeStructure.UniqueMain

/-! Counterchecks on pull request 273: what is false, and that no case of the theorem is empty. -/

@[expose] public section

open Set MeasureTheory SIRS.AgeStructure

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
