module

public import SIRS.VaccinatedNetwork.City
public import SIRS.VaccinatedNetwork.Statement

@[expose] public section

/-!
# The conditions of the target statement and the units of the inequality

`Params.units` rescales the rates of one city such that the mean duration of an infection is `1`. If
`κ ≤ γ` and vaccination is not faster than recovery, the result satisfies `Units.Valid`
(`Params.Valid.units_valid`), and condition (e) of `SIRS/VaccinatedNetwork/Statement.lean` is condition
(e) of `SIRS/VaccinatedNetwork/City.lean` (`Params.Valid.condE_iff`). So `Params.Valid.loss_pos` gives the
inequality for one city in terms of the target statement.

`Params.Valid.condE_of_condD` and `Params.Valid.condE_of_condE'`: for vaccination that is not faster than
recovery, (d) and (e') are special cases of (e).
-/

namespace SIRS.VaccinatedNetwork

open Real

/-! ### Simpler conditions that imply (e) -/

namespace Units.Valid

variable {U : Units} (h : U.Valid)

include h

theorem P_div_R : U.P / U.R = 1 - 1 / U.R := by
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h.R_pos.ne']; unfold R; ring

theorem Ξ_le (hΛ : U.Λ ≤ 1 + U.δ) : U.Ξ ≤ U.P / U.R := by
  have hδ := h.δ_pos
  have hP := h.P_pos
  have hR := h.R_pos
  have h1 := pow_le_pow_left₀ h.Λ_nonneg hΛ 2
  have h2 : U.Ξ = U.Λ ^ 2 / (1 + U.δ) ^ 2 * (U.P / U.R) := by
    have : 1 + U.δ ≠ 0 := by linarith
    unfold Ξ; field_simp
  rw [h2]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 h1)

/-- **Condition (d) for `ν ≤ 1`.** -/
theorem condE_of_Λ_le (hΛ : U.Λ ≤ 1) : U.CondE := by
  have hδ := h.δ_pos
  have hR := h.R_pos
  have hA := h.A_pos
  have hn := h.n_nonneg
  have h1 := h.Ξ_le (by linarith)
  have h2 := h.P_div_R
  have hi : 0 < 1 / U.R := by positivity
  have hi1 : 1 / U.R ≤ 1 := by
    rw [div_le_one hR]; unfold R; linarith [h.P_pos]
  refine ⟨by linarith [h.B_le], ?_⟩
  have h3 : U.Λ * U.δ / ((U.ν + U.δ) * U.R) ≤ 1 / U.R := by
    rw [div_le_div_iff₀ (by positivity) hR]
    have k1 := mul_le_mul_of_nonneg_right hΛ hδ.le
    have k2 := mul_le_mul_of_nonneg_right (k1.trans (by linarith [h.ν_nonneg] :
      1 * U.δ ≤ U.ν + U.δ)) hR.le
    linarith
  have h4 : 1 / U.R ≤ √((1 + 2 * U.n) * (1 - U.Ξ / 2)) := by
    refine le_sqrt_of_sq_le ?_
    have k1 : (1 / U.R) ^ 2 ≤ 1 / U.R := by nlinarith
    have k2 : 1 / U.R ≤ 1 - U.Ξ / 2 := by linarith
    have k3 := mul_nonneg hn (by linarith : 0 ≤ 1 - U.Ξ / 2)
    linarith
  linarith [mul_pos hδ h.B_pos]

/-- **Condition (e')** in these units. -/
theorem condE_of_rates (hΛ : U.Λ ≤ 1 + U.δ)
    (h1 : U.δ ^ 2 * (1 + U.δ) ≤ 4 * U.ν * (U.ν + U.δ)) : U.CondE := by
  have hδ := h.δ_pos
  have hP := h.P_pos
  have hR := h.R_pos
  have hA := h.A_pos
  have hn := h.n_nonneg
  have hΞ := h.Ξ_le hΛ
  have hPR := h.P_div_R
  have hi : 0 < 1 / U.R := by positivity
  refine ⟨by linarith [h.B_le], ?_⟩
  have h2 : U.Λ * U.δ / ((U.ν + U.δ) * U.R) ≤ √((1 + 2 * U.n) * (1 - U.Ξ / 2)) := by
    refine le_sqrt_of_sq_le (le_trans ?_ (by nlinarith : U.n ≤ _))
    have k1 : (U.Λ * U.δ / ((U.ν + U.δ) * U.R)) ^ 2
        ≤ ((1 + U.δ) * U.δ / ((U.ν + U.δ) * U.R)) ^ 2 := by
      refine pow_le_pow_left₀ (div_nonneg (mul_nonneg h.Λ_nonneg hδ.le) (by positivity)) ?_ 2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ hδ.le) (by positivity)
    refine k1.trans ?_
    have k2 : 4 * U.P ≤ U.R ^ 2 := by unfold R; nlinarith [sq_nonneg (U.P - 1)]
    unfold n ℓ
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have k3 := mul_le_mul_of_nonneg_right h1 hP.le
    have k4 := mul_le_mul_of_nonneg_left k2 (mul_nonneg h.ν_nonneg hA.le)
    have k5 := mul_le_mul_of_nonneg_left (k3.trans (by linarith :
      4 * U.ν * (U.ν + U.δ) * U.P ≤ U.ν * (U.ν + U.δ) * U.R ^ 2))
      (by positivity : 0 ≤ (1 + U.δ) * (U.ν + U.δ))
    linarith
  linarith [mul_pos hδ h.B_pos]

end Units.Valid

/-! ### The rates of the network -/

namespace Params

variable {ι : Type*}

/-- City `i` in the units of `SIRS/VaccinatedNetwork/City.lean`, where `ξ = x* / x₀`. -/
noncomputable def units (P : Params ι) (i : ι) (ξ : ℝ) : Units where
  δ := P.δ i / P.Γ i
  ν := (P.ν i + P.μ i) / P.Γ i
  κ := (P.κ i + P.μ i) / P.Γ i
  γ := (P.γ i + P.μ i) / P.Γ i
  a := (P.γ i + P.μ i) / (P.α i + P.γ i + P.μ i)
  y := P.α i / (P.α i + P.γ i + P.μ i)
  P := (1 - ξ) / ξ
  θ := min 1 ((P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i))

namespace Basic

variable {P : Params ι} (hP : P.Basic) (i : ι)

include hP

theorem r_pos : 0 < P.α i + P.κ i + P.μ i := by
  linarith [hP.α_pos i, hP.κ_nonneg i, hP.μ_nonneg i]

theorem m_pos : 0 < P.α i + P.γ i + P.μ i := by linarith [hP.α_pos i, hP.γμ_pos i]

theorem Γ_pos : 0 < P.Γ i :=
  div_pos (mul_pos (hP.γμ_pos i) (hP.r_pos i)) (hP.m_pos i)

end Basic

namespace Valid

variable {P : Params ι} (hP : P.Valid) (i : ι)

include hP

theorem units_valid (hκ : P.κ i ≤ P.γ i) (hν : P.ν i + P.μ i ≤ P.Γ i) {ξ : ℝ} (h0 : 0 < ξ)
    (h1 : ξ < 1) : (P.units i ξ).Valid := by
  have hg := hP.γμ_pos i
  have hr := hP.r_pos i
  have hm := hP.m_pos i
  have hΓ := hP.Γ_pos i
  have hα := hP.α_pos i
  have hμ := hP.μ_nonneg i
  refine ⟨div_pos (hP.δ_pos i) hΓ, div_nonneg (add_nonneg (hP.ν_nonneg i) hμ) hΓ.le,
    (div_le_one hΓ).2 hν, div_nonneg (add_nonneg (hP.κ_nonneg i) hμ) hΓ.le, (div_le_one hΓ).2 ?_,
    div_pos hg hm, div_pos hα hm, div_pos (by linarith) h0, ?_, ?_, ?_, min_le_left _ _⟩
  · -- `κ + μ ≤ Γ`
    unfold Γ
    rw [le_div_iff₀ hm]
    have := mul_nonneg hα.le (sub_nonneg.2 hκ)
    linarith
  · simp only [units]; field_simp; ring
  · simp only [units, Γ]; field_simp; ring
  · refine le_min ((div_le_one hm).2 (by linarith)) ?_
    exact div_le_div_of_nonneg_left hg.le hr (by linarith)

theorem units_Λ (ξ : ℝ) : (P.units i ξ).Λ = P.Λ i := by
  have hg := hP.γμ_pos i
  have hr := hP.r_pos i
  have hm := hP.m_pos i
  have hmin : 0 < min (P.α i + P.κ i + P.μ i) (P.γ i + P.μ i) := lt_min hr hg
  have h1 : min 1 ((P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i))
      = min (P.α i + P.κ i + P.μ i) (P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i) := by
    rw [← min_div_div_right hr.le, div_self hr.ne']
  have h2 : (P.γ i + P.μ i) / P.Γ i - 1 = (P.γ i - P.κ i) / (P.α i + P.κ i + P.μ i) := by
    unfold Γ; field_simp; ring
  have hΓ := hP.Γ_pos i
  unfold Units.Λ Params.Λ
  simp only [units]
  rw [h1, h2]
  field_simp

omit hP in
theorem units_R {ξ : ℝ} (h0 : 0 < ξ) : (P.units i ξ).R = 1 / ξ := by
  unfold Units.R; simp only [units]; field_simp; ring

theorem units_n {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) : (P.units i ξ).n = P.nE i ξ := by
  have hΓ := hP.Γ_pos i
  have hA : 0 < P.ν i + P.μ i + P.δ i := by
    linarith [hP.ν_nonneg i, hP.μ_nonneg i, hP.δ_pos i]
  have : 0 < 1 - ξ := by linarith
  unfold Units.n Units.ℓ nE
  simp only [units]
  field_simp

theorem units_Ξ {ξ : ℝ} (h0 : 0 < ξ) : (P.units i ξ).Ξ = P.ΞE i ξ := by
  have hΓ := hP.Γ_pos i
  have hδ := hP.δ_pos i
  unfold Units.Ξ ΞE
  rw [hP.units_Λ, units_R i h0]
  simp only [units]
  field_simp

/-- The two forms of condition (e) agree. -/
theorem condE_iff {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) : P.CondE i ξ ↔
    P.κ i ≤ P.γ i ∧ P.ν i + P.μ i ≤ P.Γ i ∧ (P.units i ξ).CondE := by
  have hΓ := hP.Γ_pos i
  have hA : 0 < P.ν i + P.μ i + P.δ i := by
    linarith [hP.ν_nonneg i, hP.μ_nonneg i, hP.δ_pos i]
  have hB : (P.units i ξ).B = (1 + P.nE i ξ) * (1 - ξ) := by
    unfold Units.B
    rw [hP.units_n i h0 h1, units_R i h0]
    simp only [units]
    field_simp
  have hL : (P.units i ξ).Λ * (P.units i ξ).δ
      / (((P.units i ξ).ν + (P.units i ξ).δ) * (P.units i ξ).R)
      = P.Λ i * P.δ i * ξ / (P.ν i + P.μ i + P.δ i) := by
    rw [hP.units_Λ, units_R i h0]
    simp only [units]
    field_simp
  unfold CondE Units.CondE
  rw [hL, hB, hP.units_n i h0 h1, hP.units_Ξ i h0]
  rfl

/-- For vaccination that is not faster than recovery, (d) is a special case of (e). -/
theorem condE_of_condD {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) (hν : P.ν i + P.μ i ≤ P.Γ i)
    (hD : P.CondD i) : P.CondE i ξ := by
  obtain ⟨hκ, h2, -⟩ := hD
  have hmin : 0 < min (P.α i + P.κ i + P.μ i) (P.γ i + P.μ i) := lt_min (hP.r_pos i) (hP.γμ_pos i)
  refine (hP.condE_iff i h0 h1).2 ⟨hκ, hν, (hP.units_valid i hκ hν h0 h1).condE_of_Λ_le ?_⟩
  rw [hP.units_Λ]
  exact (div_le_one (mul_pos (hP.Γ_pos i) hmin)).2 h2

/-- (e') is a special case of (e). -/
theorem condE_of_condE' {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) (h : P.CondE' i) : P.CondE i ξ := by
  obtain ⟨hκ, hν, hΛ, h2⟩ := h
  have hΓ := hP.Γ_pos i
  refine (hP.condE_iff i h0 h1).2 ⟨hκ, hν,
    (hP.units_valid i hκ hν h0 h1).condE_of_rates ?_ ?_⟩
  · rw [hP.units_Λ]; exact hΛ
  · have e1 : (P.units i ξ).δ ^ 2 * (1 + (P.units i ξ).δ)
        = P.δ i ^ 2 * (P.Γ i + P.δ i) / P.Γ i ^ 3 := by simp only [units]; field_simp
    have e2 : 4 * (P.units i ξ).ν * ((P.units i ξ).ν + (P.units i ξ).δ)
        = 4 * P.Γ i * (P.ν i + P.μ i) * (P.ν i + P.μ i + P.δ i) / P.Γ i ^ 3 := by
      simp only [units]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h2 (by positivity)

/-- **The inequality for one city, in terms of the target statement**: for slow vaccination, (d) or (e)
makes the loss positive except at the equilibrium. -/
theorem loss_pos {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) (hν : P.ν i + P.μ i ≤ P.Γ i)
    (hC : P.CondD i ∨ P.CondE i ξ) {s e v z : ℝ} (hs : 0 < s) (he : 0 < e) (hv : 0 < v) (hz : 0 < z)
    (hN : (P.units i ξ).a * e + (P.units i ξ).y * v
      = 1 - (P.units i ξ).ℓ * (s - 1) - (z - (P.units i ξ).zs))
    (hne : ¬(s = 1 ∧ e = 1 ∧ v = 1 ∧ z = (P.units i ξ).zs)) : 0 < (P.units i ξ).loss s e v z := by
  obtain ⟨hκ, -, hE⟩ := (hP.condE_iff i h0 h1).1
    (hC.elim (hP.condE_of_condD i h0 h1 hν) id)
  exact (hP.units_valid i hκ hν h0 h1).loss_pos hE hs he hv hz hN hne

end Valid

end Params

end SIRS.VaccinatedNetwork
