module

public import SIRS.VaccinatedNetwork.Assembly
public import SIRS.VaccinatedNetwork.EarlyCert
public import SIRS.VaccinatedNetwork.LateCert
public import SIRS.VaccinatedNetwork.PermanentCert
public import SIRS.VaccinatedNetwork.Threshold

@[expose] public section

/-!
# The network theorem with simpler and weaker conditions: the proof

Every city gets its own function: `exists_permanentCert` for `δ i = 0`, otherwise `exists_lateCert` for
`κ i ≤ γ i` and `exists_earlyCert` for `Params.CondA`. `globallyStable_of_cert` puts them together.
`SIRS/VaccinatedNetwork/PermanentMain.lean` uses the case `δ i = 0`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

variable {ι : Type*} {P : Params ι}

/-- `δ i + ν i ≤ γ i` is enough for a city whose first stage recovers faster. -/
theorem Params.Basic.condA_of_le (hP : P.Basic) {i : ι} (h : P.γ i < P.κ i) (hδ : P.δ i + P.ν i ≤ P.γ i) :
    P.CondA i := by
  have h1 := hP.δ_nonneg i
  have h2 := hP.α_pos i
  have h3 : 0 ≤ P.κ i - P.ν i := by linarith
  refine ⟨h, Or.inr ⟨by linarith, ?_⟩⟩
  have h4 := mul_le_mul_of_nonneg_right (by linarith : P.δ i ≤ P.γ i - P.ν i) h3
  have h5 : 0 ≤ (P.γ i - P.ν i) * P.α i := mul_nonneg (by linarith) h2.le
  linarith

variable [Fintype ι]

/-- **The equilibrium with infection is globally stable** if every city satisfies `κ i ≤ γ i` or
`Params.CondA`. -/
theorem globallyStable_of_covered (hP : P.Basic) {e : State ι} (he : P.IsEndemic e)
    (hC : ∀ i, P.κ i ≤ P.γ i ∨ P.CondA i) : P.GloballyStable e := by
  obtain ⟨c, hc0, hc⟩ := exists_weights hP he
  -- the data of every city
  have key : ∀ i, ∃ p₁ p₂ σ ρ : ℝ, 0 < p₁ ∧ p₁ < p₂ ∧ 0 ≤ σ ∧ σ ≤ 1 ∧ 1 < ρ ∧
      (P.x₀ i < ρ * e.x i ∨ P.x₀ i = 1 ∧ 1 ≤ ρ * e.x i) ∧
      ∀ K : Clock ι, K.Valid → K.p₁ i = p₁ → K.p₂ i = p₂ → K.σ i = σ → K.ρ i = ρ → ∀ ξ > 0,
        ∃ E D, Cert K P c e ξ i E D := fun i => by
    rcases (hP.δ_nonneg i).eq_or_lt with hδ | hδ
    · obtain ⟨ρ, h1, h2, h3⟩ := exists_permanentCert hP he hc0 hδ.symm
      exact ⟨1, 2, 0, ρ, one_pos, one_lt_two, le_rfl, zero_le_one, h1, Or.inl h2,
        fun K hK _ _ hσ hρ => h3 K hK hσ hρ⟩
    rcases hC i with h | h
    · obtain ⟨ρ, h1, h2, h3⟩ := exists_lateCert hP he hc0 hδ h
      exact ⟨1, 2, 0, ρ, one_pos, one_lt_two, le_rfl, zero_le_one, h1, Or.inl h2,
        fun K hK _ _ hσ hρ => h3 K hK hσ hρ⟩
    · obtain ⟨L, hL, h2, h3⟩ := exists_earlyCert hP he hc0 hδ h
      exact ⟨L.p₁, L.p₂, 1, L.ρ, hL.p₁_pos, hL.p_lt, zero_le_one, le_rfl, hL.ρ_gt, h2,
        fun K _ h₁ h₂ hσ hρ => h3 K h₁ h₂ hσ hρ⟩
  choose p₁ p₂ σ ρ k1 k2 k3 k4 k5 k6 k7 using key
  exact globallyStable_of_cert (K := ⟨p₁, p₂, σ, ρ⟩) hP he hc0 hc ⟨k1, k2, k3, k4, k5⟩ k6
    fun ξ hξ i => k7 i _ ⟨k1, k2, k3, k4, k5⟩ rfl rfl rfl rfl ξ hξ

/-- **The theorem**, exactly as stated in `SIRS/VaccinatedNetwork/CoveredStatement.lean`. -/
theorem coveredTheorem : CoveredTheorem := fun _ _ hP _ he hC =>
  globallyStable_of_covered hP.toBasic he hC

/-- **The whole threshold behaviour.** -/
theorem coveredThresholdTheorem : CoveredThresholdTheorem := fun _ _ hP hC =>
  hP.thresholdLaw fun _ he => globallyStable_of_covered hP.toBasic he hC

/-- **The whole threshold behaviour, in its simplest form.** -/
theorem simpleThresholdTheorem : SimpleThresholdTheorem := fun n P hP hC =>
  coveredThresholdTheorem n P hP fun i => (le_or_gt (P.κ i) (P.γ i)).imp id fun h =>
    hP.condA_of_le h ((hC i).resolve_left (not_le.2 h))

end SIRS.VaccinatedNetwork
