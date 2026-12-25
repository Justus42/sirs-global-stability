module
public import SIRS.AgeStructure.LevelsStatement
import all SIRS.AgeStructure.LevelsStatement
open Set Filter Topology MeasureTheory
namespace SIRS.AgeStructure
open Params

/-- `TendsTo` is literally the conclusion of `ConvergenceTheorem`. -/
example : ConvergenceTheorem ↔ ∀ P : Params, P.Valid → P.Separable → P.SlowRecovery →
    (∃ r, P.HasR0 r ∧ 1 < r) → ∃ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' ∧
      ∀ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R → (∃ t > 0, 0 < ∫ a in 0..P.ω, I t a) →
        P.TendsTo S I R S' I' R' := Iff.rfl

theorem pop_nonneg' {B : ℝ} (hB : 0 < B) (a : ℝ) : 0 ≤ (levelRates B).pop a := by
  unfold Params.pop Params.survival
  refine mul_nonneg hB.le ?_
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The regions are not empty: the equilibrium itself lies in them. -/
theorem near_self {B ε : ℝ} (hB : 0 < B) (hε : 0 ≤ ε) (S I R : ℝ → ℝ) :
    (levelRates B).Near ε S I R S I R := by
  intro a _
  have := mul_nonneg hε (pop_nonneg' hB a)
  simpa using this

theorem level_congr {B : ℝ} {I I' : ℝ → ℝ} (h : EqOn I I' (Icc 0 70)) : level B I = level B I' := by
  unfold level
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le (by norm_num)] at ha
  simp only [h ha]

/-- No solution tends to both equilibria: so no solution is in a region of the low one and in a region of
the high one. -/
theorem not_both {B : ℝ} {S I R : ℝ → ℝ → ℝ} {S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ}
    (h₁ : level B I₁ ∈ Ioo (1 / 50) (1 / 20)) (h₂ : level B I₂ ∈ Ioo 3 5)
    (t₁ : (levelRates B).TendsTo S I R S₁ I₁ R₁) (t₂ : (levelRates B).TendsTo S I R S₂ I₂ R₂) : False := by
  have : EqOn I₁ I₂ (Icc 0 70) := fun a ha =>
    tendsto_nhds_unique (t₁.2.1.tendsto_at ha) (t₂.2.1.tendsto_at ha)
  have h := level_congr (B := B) this
  have a := h₁.2; have b := h₂.1
  rw [h] at a
  linarith

/-- What `TwoLevelsTheorem` says in plain form. -/
theorem regions (H : TwoLevelsTheorem) {B : ℝ} (hB : 0 < B) :
    ∃ S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ, (levelRates B).IsEndemicAE S₁ I₁ R₁ ∧ (levelRates B).IsEndemicAE S₂ I₂ R₂ ∧
      ¬ EqOn I₁ I₂ (Icc 0 70) ∧
      ∀ S I R, (levelRates B).IsSolutionAE S I R →
        ¬ ((∃ t > 0, (levelRates B).Near (1 / 1100) (S t) (I t) (R t) S₁ I₁ R₁) ∧
           ∃ t > 0, (levelRates B).Near (1 / 7) (S t) (I t) (R t) S₂ I₂ R₂) := by
  obtain ⟨-, -, -, S₁, I₁, R₁, S₂, I₂, R₂, ⟨e₁, l₁, -, a₁, -⟩, e₂, l₂, -, a₂, -⟩ := H B hB
  refine ⟨S₁, I₁, R₁, S₂, I₂, R₂, e₁, e₂, fun h => ?_, fun S I R hs ⟨n₁, n₂⟩ =>
    not_both l₁ l₂ (a₁ S I R hs n₁) (a₂ S I R hs n₂)⟩
  have := level_congr (B := B) h
  have a := l₁.2; have b := l₂.1
  rw [this] at a; linarith

/-- The condition of `ConvergenceTheorem` fails here, so the two theorems do not contradict each other. -/
theorem not_slow (B : ℝ) : ¬ (levelRates B).SlowRecovery := by
  intro h
  have h' : ∀ᵐ a ∂volume.restrict (Ioo (20 : ℝ) 21), False := by
    have hs : Ioo (20 : ℝ) 21 ⊆ Ioo 0 (levelRates B).ω := Ioo_subset_Ioo (by norm_num) (by norm_num [levelRates])
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs h, ae_restrict_mem measurableSet_Ioo] with a h1 h2
    have g : (levelRates B).γ a = 8 := by simp [levelRates, h2.1.le, h2.2]
    have d : (levelRates B).δ a = 0 := by
      simp only [levelRates]; rw [ite_eq_right]; rintro ⟨h3, -⟩; linarith [h2.2]
    rw [g, d] at h1; norm_num at h1
  rw [ae_iff] at h'
  simp at h'
  norm_num at h'

/-- Assumption 3.3.1 and the birth rate, checked on the literal definitions. -/
example (a : ℝ) : 1 / 10 ^ 8 ≤ levelSuscept a := by unfold levelSuscept; split_ifs <;> norm_num
example (B σ : ℝ) (h : 44 ≤ σ) : levelInfect B σ = 4 / (13 * B) := by
  unfold levelInfect; rw [ite_eq_right (by rintro ⟨-, h'⟩; linarith), ite_eq_left h]

#print axioms regions
#print axioms not_slow
#print axioms force_levelRates
end SIRS.AgeStructure
