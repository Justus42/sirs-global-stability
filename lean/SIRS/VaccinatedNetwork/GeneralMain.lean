module

public import SIRS.VaccinatedNetwork.Assembly
public import SIRS.VaccinatedNetwork.EarlyCert
public import SIRS.VaccinatedNetwork.GeneralStatement
public import SIRS.VaccinatedNetwork.LateCert
public import SIRS.VaccinatedNetwork.PermanentCert
public import SIRS.VaccinatedNetwork.RestCert
public import SIRS.VaccinatedNetwork.Threshold

@[expose] public section

/-!
# The network theorem without conditions on the rates: the proof

Every city gets its own function: `exists_permanentCert` for `δ i = 0`, otherwise `exists_lateCert` for
`κ i ≤ γ i`, `exists_earlyCert` for `Params.CondA`, and `exists_restCert` for all that is left.
`globallyStable_of_cert` puts them together.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

/-- **The equilibrium with infection is globally stable**, for all rates. -/
theorem Params.Basic.globallyStable {ι : Type*} [Fintype ι] {P : Params ι} (hP : P.Basic) {e : State ι}
    (he : P.IsEndemic e) : P.GloballyStable e := by
  obtain ⟨c, hc0, hc⟩ := exists_weights hP he
  -- the data of every city
  have key : ∀ i, ∃ p₁ p₂ σ ρ : ℝ, 0 < p₁ ∧ p₁ < p₂ ∧ 0 ≤ σ ∧ σ ≤ 1 ∧ 1 < ρ ∧
      (P.x₀ i < ρ * e.x i ∨ P.x₀ i = 1 ∧ 1 ≤ ρ * e.x i) ∧
      ∀ K : Clock ι, K.Valid → K.p₁ i = p₁ → K.p₂ i = p₂ → K.σ i = σ → K.ρ i = ρ → ∀ ξ > 0,
        ∃ E D, Cert K P c e ξ i E D := fun i => by
    -- the cases in which the two additional variables are not needed
    have plain : (∃ ρ : ℝ, 1 < ρ ∧ P.x₀ i < ρ * e.x i ∧
        ∀ K : Clock ι, K.Valid → K.σ i = 0 → K.ρ i = ρ → ∀ ξ > 0, ∃ E D, Cert K P c e ξ i E D) →
        ∃ p₁ p₂ σ ρ : ℝ, 0 < p₁ ∧ p₁ < p₂ ∧ 0 ≤ σ ∧ σ ≤ 1 ∧ 1 < ρ ∧
          (P.x₀ i < ρ * e.x i ∨ P.x₀ i = 1 ∧ 1 ≤ ρ * e.x i) ∧
          ∀ K : Clock ι, K.Valid → K.p₁ i = p₁ → K.p₂ i = p₂ → K.σ i = σ → K.ρ i = ρ → ∀ ξ > 0,
            ∃ E D, Cert K P c e ξ i E D := fun ⟨ρ, h1, h2, h3⟩ =>
      ⟨1, 2, 0, ρ, one_pos, one_lt_two, le_rfl, zero_le_one, h1, Or.inl h2,
        fun K hK _ _ hσ hρ => h3 K hK hσ hρ⟩
    rcases (hP.δ_nonneg i).eq_or_lt with hδ | hδ
    · exact plain (exists_permanentCert hP he hc0 hδ.symm)
    rcases le_or_gt (P.κ i) (P.γ i) with h | h
    · exact plain (exists_lateCert hP he hc0 hδ h)
    by_cases hA : P.CondA i
    · obtain ⟨L, hL, h2, h3⟩ := exists_earlyCert hP he hc0 hδ hA
      exact ⟨L.p₁, L.p₂, 1, L.ρ, hL.p₁_pos, hL.p_lt, zero_le_one, le_rfl, hL.ρ_gt, h2,
        fun K _ h₁ h₂ hσ hρ => h3 K h₁ h₂ hσ hρ⟩
    · exact plain (exists_restCert hP he hc0 hδ h hA)
  choose p₁ p₂ σ ρ k1 k2 k3 k4 k5 k6 k7 using key
  exact globallyStable_of_cert (K := ⟨p₁, p₂, σ, ρ⟩) hP he hc0 hc ⟨k1, k2, k3, k4, k5⟩ k6
    fun ξ hξ i => k7 i _ ⟨k1, k2, k3, k4, k5⟩ rfl rfl rfl rfl ξ hξ

/-- **The theorem**, exactly as stated in `SIRS/VaccinatedNetwork/GeneralStatement.lean`. -/
theorem everyNetworkTheorem : EveryNetworkTheorem := fun _ _ hP =>
  hP.thresholdLaw fun _ he => hP.globallyStable he

end SIRS.VaccinatedNetwork
