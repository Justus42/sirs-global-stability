module

public import SIRS.VaccinatedNetwork.Equilibrium
public import SIRS.VaccinatedNetwork.Fast
public import SIRS.VaccinatedNetwork.Mix
public import SIRS.TwoStage.LyapunovV

@[expose] public section

/-!
# Cities with two infectious stages and vaccination: the function `V`

With `G r = r - r* - r* * log (r / r*)` and `M i = a* i + y* i`,

  `V = ∑ i, [ c i * (G (x i) + G (a i)) + q i / (α i * a* i) * G (y i)
              + c i * a* i * mix (θ i) (y i / y* i) (a i / a* i)
              + c i * M i * storage i ((z i + μ i / δ i) / M i) ]`.

The numbers `c i > 0` balance the matrix `c i * x* i * (WA i j * a* j + WI i j * y* j)`, and `q i` is what
the second stage of city `i` contributes to its column sums (`TwoStage.secondStage`). `mix` is defined in
`SIRS/VaccinatedNetwork/Mix.lean`, `storage` in `SIRS/VaccinatedNetwork/Storage.lean`.

`Vdot_le`: the derivative of `V` is at most `-∑ i, c i * B i * lossW i`, where `B i` are the new infections
in city `i` at the equilibrium and `lossW i` is the loss of `SIRS/VaccinatedNetwork/City.lean` and
`SIRS/VaccinatedNetwork/Fast.lean`, which depends on city `i` alone.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

variable {ι : Type*}

namespace Params

/-! ### The units of a city at the equilibrium -/

/-- City `i` in the units of `SIRS/VaccinatedNetwork/City.lean`, at the equilibrium `e`. -/
noncomputable def unitsAt (P : Params ι) (e : State ι) (i : ι) : Units :=
  P.units i (e.x i / P.x₀ i)

/-- The infected fraction of city `i`. -/
def size (e : State ι) (i : ι) : ℝ := e.a i + e.y i

/-- The immune fraction in the units of the city. -/
noncomputable def zt (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  (s.z i + P.μ i / P.δ i) / size e i

variable [Fintype ι] {P : Params ι} {e s : State ι}

section AtEquilibrium

variable (hP : P.Basic) (he : P.IsEndemic e) {i : ι}

include hP he

theorem size_pos (i : ι) : 0 < size e i :=
  add_pos (hP.endemic_mem_domain he i).2.1 (hP.endemic_mem_domain he i).2.2.1

theorem a_units (i : ι) : (P.unitsAt e i).a * size e i = e.a i := by
  have h2 := (Basic.field_eq_zero_iff.1 he.2.2 i).2.1
  have := (hP.m_pos i).ne'
  simp only [unitsAt, units, size]
  field_simp
  linear_combination -h2

theorem y_units (i : ι) : (P.unitsAt e i).y * size e i = e.y i := by
  have h2 := (Basic.field_eq_zero_iff.1 he.2.2 i).2.1
  have := (hP.m_pos i).ne'
  simp only [unitsAt, units, size]
  field_simp
  linear_combination h2

/-- The new infections at the equilibrium. -/
theorem flow_units (i : ι) : P.Γ i * size e i = (P.α i + P.κ i + P.μ i) * e.a i := by
  have h2 := (Basic.field_eq_zero_iff.1 he.2.2 i).2.1
  have := (hP.m_pos i).ne'
  simp only [Γ, size]
  field_simp
  linear_combination -(P.α i + P.κ i + P.μ i) * h2

theorem ℓ_units (i : ι) : (P.unitsAt e i).ℓ * size e i = e.x i := by
  have h1 := Basic.balance he.2.2 i
  have h2 := hP.x₀_eq i
  have h3 := flow_units hP he i
  have hx := hP.x_lt_x₀ he i
  have hx0 := (hP.endemic_mem_domain he i).1
  have hA : 0 < P.ν i + P.μ i + P.δ i := by linarith [hP.A_pos i]
  have hΓ := hP.Γ_pos i
  have hx₀ := hP.x₀_pos i
  have h4 : (P.Γ i + P.δ i) * size e i = (P.ν i + P.μ i + P.δ i) * (P.x₀ i - e.x i) := by
    simp only [size] at h3 ⊢
    linear_combination h3 - h1 - h2
  have h5 : 0 < P.x₀ i - e.x i := sub_pos.2 hx
  have h6 : (P.unitsAt e i).ℓ = (P.Γ i + P.δ i) * e.x i
      / ((P.ν i + P.μ i + P.δ i) * (P.x₀ i - e.x i)) := by
    simp only [unitsAt, Units.ℓ, units]
    field_simp
  rw [h6, div_mul_eq_mul_div, div_eq_iff (mul_pos hA h5).ne']
  linear_combination e.x i * h4

theorem zs_units (hδ : 0 < P.δ i) : (P.unitsAt e i).zs = P.zt e e i := by
  have hS := size_pos hP he i
  have hΓ := hP.Γ_pos i
  have h1 := Basic.balance he.2.2 i
  have h3 := flow_units hP he i
  have h4 := ℓ_units hP he i
  have h5 := e.sum_eq_one i
  have h6 : (P.unitsAt e i).zs = (P.Γ i + (P.ν i + P.μ i) * (P.unitsAt e i).ℓ) / P.δ i := by
    simp only [Units.zs, Units.n]
    simp only [unitsAt, units]
    field_simp
  rw [h6, zt, eq_div_iff hS.ne']
  have h7 : (P.Γ i + (P.ν i + P.μ i) * (P.unitsAt e i).ℓ) / P.δ i * size e i
      = (P.Γ i * size e i + (P.ν i + P.μ i) * ((P.unitsAt e i).ℓ * size e i)) / P.δ i := by ring
  rw [h7, h3, h4]
  field_simp
  linear_combination -h1 - P.δ i * h5

theorem drift_units (hδ : 0 < P.δ i) (s : State ι) : P.Γ i * size e i * (P.unitsAt e i).drift (s.x i / e.x i) (P.zt e s i)
    = (P.ν i + P.μ i) * (s.x i - e.x i) - P.δ i * (s.z i - e.z i) := by
  have hS := (size_pos hP he i).ne'
  have hΓ := (hP.Γ_pos i).ne'
  have hx := (hP.endemic_mem_domain he i).1.ne'
  have h4 := ℓ_units hP he i
  have h5 : P.Γ i * (P.unitsAt e i).n = (P.ν i + P.μ i) * (P.unitsAt e i).ℓ := by
    simp only [Units.n]
    simp only [unitsAt, units]
    field_simp
  have h6 : P.Γ i * (P.unitsAt e i).δ = P.δ i := by simp only [unitsAt, units]; field_simp
  have h7 : size e i * (P.zt e s i - P.zt e e i) = s.z i - e.z i := by
    simp only [zt]; field_simp; ring
  have h8 : e.x i * (s.x i / e.x i - 1) = s.x i - e.x i := by field_simp
  rw [Units.drift, zs_units hP he hδ]
  linear_combination size e i * (s.x i / e.x i - 1) * h5 + (P.ν i + P.μ i) * (s.x i / e.x i - 1) * h4
    + (P.ν i + P.μ i) * h8 - size e i * (P.zt e s i - P.zt e e i) * h6 - P.δ i * h7

theorem dz_units (hδ : 0 < P.δ i) (s : State ι) : P.Γ i * size e i
    * (P.unitsAt e i).dz (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i) (P.zt e s i) = P.dz s i := by
  obtain ⟨-, a0, y0, -⟩ := hP.endemic_mem_domain he i
  have hΓ := (hP.Γ_pos i).ne'
  have h1 := drift_units hP he hδ s
  have h2 := a_units hP he i
  have h3 := y_units hP he i
  have h4 : P.Γ i * (P.unitsAt e i).κ = P.κ i + P.μ i := by simp only [unitsAt, units]; field_simp
  have h5 : P.Γ i * (P.unitsAt e i).γ = P.γ i + P.μ i := by simp only [unitsAt, units]; field_simp
  have h6 : e.a i * (s.a i / e.a i) = s.a i := mul_div_cancel₀ _ a0.ne'
  have h7 : e.y i * (s.y i / e.y i) = s.y i := mul_div_cancel₀ _ y0.ne'
  have h8 := Basic.balance he.2.2 i
  have h9 := flow_units hP he i
  have h10 := e.sum_eq_one i
  have h11 := s.sum_eq_one i
  have h12 : P.Γ i * size e i * ((P.unitsAt e i).κ * (P.unitsAt e i).a * (s.a i / e.a i))
      = (P.κ i + P.μ i) * s.a i := by
    linear_combination size e i * (P.unitsAt e i).a * (s.a i / e.a i) * h4
      + (P.κ i + P.μ i) * (s.a i / e.a i) * h2 + (P.κ i + P.μ i) * h6
  have h13 : P.Γ i * size e i * ((P.unitsAt e i).γ * (P.unitsAt e i).y * (s.y i / e.y i))
      = (P.γ i + P.μ i) * s.y i := by
    linear_combination size e i * (P.unitsAt e i).y * (s.y i / e.y i) * h5
      + (P.γ i + P.μ i) * (s.y i / e.y i) * h3 + (P.γ i + P.μ i) * h7
  simp only [Units.dz, Params.dz]
  linear_combination h12 + h13 + h1 - h9 + h8 + P.δ i * h10 + P.μ i * h11

theorem sum_units (hδ : 0 < P.δ i) (s : State ι) : (P.unitsAt e i).a * (s.a i / e.a i)
      + (P.unitsAt e i).y * (s.y i / e.y i)
    = 1 - (P.unitsAt e i).ℓ * (s.x i / e.x i - 1) - (P.zt e s i - (P.unitsAt e i).zs) := by
  obtain ⟨x0, a0, y0, -⟩ := hP.endemic_mem_domain he i
  have hS := (size_pos hP he i).ne'
  have h2 := a_units hP he i
  have h3 := y_units hP he i
  have h4 := ℓ_units hP he i
  have h6 : e.a i * (s.a i / e.a i) = s.a i := mul_div_cancel₀ _ a0.ne'
  have h7 : e.y i * (s.y i / e.y i) = s.y i := mul_div_cancel₀ _ y0.ne'
  have h8 : e.x i * (s.x i / e.x i - 1) = s.x i - e.x i := by field_simp
  have h9 : size e i * (P.zt e s i - P.zt e e i) = s.z i - e.z i := by
    simp only [zt]; field_simp; ring
  have h10 := e.sum_eq_one i
  have h11 := s.sum_eq_one i
  have h12 : size e i = e.a i + e.y i := rfl
  rw [zs_units hP he hδ]
  refine mul_left_cancel₀ hS ?_
  linear_combination (s.a i / e.a i) * h2 + h6 + (s.y i / e.y i) * h3 + h7
    + (s.x i / e.x i - 1) * h4 + h8 + h9 - h12 + h11 - h10

end AtEquilibrium

end Params

/-! ### The function `V` and its derivative -/

/-- The weights of the storage functions of all cities. -/
structure Stores (ι : Type*) where
  w₀ : ι → ℝ
  w₁ : ι → ℝ
  ρ : ι → ℝ
  m₁ : ι → ℝ

variable [Fintype ι]

/-- The slope of the storage function of city `i`. -/
noncomputable def Stores.slopeAt (S : Stores ι) (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  slope (S.w₀ i) (S.w₁ i) (S.ρ i) (P.unitsAt e i).zs (S.m₁ i) (P.zt e s i)

/-- What the choice of the storage functions has to achieve; compare `Units.HasStore`. -/
def Stores.Good (S : Stores ι) (P : Params ι) (e : State ι) : Prop :=
  ∀ i, 0 < S.w₀ i ∧ 0 ≤ S.w₁ i ∧ 0 < S.ρ i ∧ 0 < S.m₁ i ∧ S.m₁ i ≤ (P.unitsAt e i).zs ∧
    ∀ s e' v z : ℝ, 0 < s → 0 < e' → 0 < v → 0 < z → s ≤ 2 * (P.unitsAt e i).R - 1 →
      (P.unitsAt e i).a * e' + (P.unitsAt e i).y * v
        = 1 - (P.unitsAt e i).ℓ * (s - 1) - (z - (P.unitsAt e i).zs) →
      ¬(s = 1 ∧ e' = 1 ∧ v = 1 ∧ z = (P.unitsAt e i).zs) →
      0 < (P.unitsAt e i).lossW
        (slope (S.w₀ i) (S.w₁ i) (S.ρ i) (P.unitsAt e i).zs (S.m₁ i) z) s e' v z

omit [Fintype ι] in
theorem exists_stores {P : Params ι} {e : State ι} (h : ∀ i, (P.unitsAt e i).HasStore) :
    ∃ S : Stores ι, S.Good P e := by
  choose w₀ w₁ ρ m₁ h using h
  exact ⟨⟨w₀, w₁, ρ, m₁⟩, h⟩

/-- The function `V`. -/
noncomputable def V (P : Params ι) (S : Stores ι) (c : ι → ℝ) (e s : State ι) : ℝ :=
  ∑ i, (c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
        + (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)))
      + TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
        * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
      + c i * e.a i * mix (P.unitsAt e i).θ (s.y i / e.y i) (s.a i / e.a i)
      + c i * Params.size e i
        * storage (S.w₀ i) (S.w₁ i) (S.ρ i) (P.unitsAt e i).zs (S.m₁ i) (P.zt e s i))

/-- The contribution of city `i` to the derivative of `V`. -/
noncomputable def cityDot (P : Params ι) (S : Stores ι) (c : ι → ℝ) (e s : State ι) (i : ι) : ℝ :=
  c i * ((1 - e.x i / s.x i) * -(P.toParams.da s i + P.toParams.dy s i + P.dz s i)
      + (1 - e.a i / s.a i) * P.toParams.da s i)
    + TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
      * ((1 - e.y i / s.y i) * P.toParams.dy s i)
    + c i * e.a i * ((1 - 1 / (1 + (P.unitsAt e i).θ * (s.a i / e.a i / (s.y i / e.y i) - 1)))
      * (P.toParams.da s i / e.a i / (s.a i / e.a i) - P.toParams.dy s i / e.y i / (s.y i / e.y i)))
    + c i * (S.slopeAt P e s i * P.dz s i)

/-- The derivative of `V` along the model. -/
noncomputable def Vdot (P : Params ι) (S : Stores ι) (c : ι → ℝ) (e s : State ι) : ℝ :=
  ∑ i, cityDot P S c e s i

variable {P : Params ι} {S : Stores ι} {c : ι → ℝ} {e s : State ι}

/-- The infection terms of one city, together with the logarithmic term. `B` are the new infections at the
equilibrium. -/
theorem infection_le (hP : P.Valid) (he : e ∈ P.domain) (hs : s ∈ P.domain) (i : ι)
    {B σ ε v θ m : ℝ} (hB : B = e.x i * P.toParams.force e i)
    (hBa : B = (P.α i + P.κ i + P.μ i) * e.a i) (hσ : σ = s.x i / e.x i) (σ0 : 0 < σ)
    (ε0 : 0 < ε) (v0 : 0 < v) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hθr : θ * (P.α i + P.κ i + P.μ i) ≤ P.γ i + P.μ i) (hm : m = 1 + θ * (ε / v - 1)) :
    (1 - 1 / σ) * (B - s.x i * P.toParams.force s i) + (1 - 1 / ε) * (s.x i * P.toParams.force s i - B * ε)
        + (1 - 1 / m) * (e.x i * P.toParams.force s i * (σ / ε) - B
          - (P.γ i + P.μ i) * e.a i * (ε / v - 1))
      ≤ ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j)))
        - B * (ε - Real.log ε) - B * (hfun (1 / σ) + hfun m) := by
  obtain ⟨X0, A0, Y0, -⟩ := he i
  obtain ⟨x0, -, -, -⟩ := hs i
  have hr := hP.r_pos i
  have hB0 : 0 < B := hBa ▸ mul_pos hr A0
  have hρ : 0 < ε / v := div_pos ε0 v0
  have hm0 : 0 < m := by
    rw [hm]
    have := mul_pos hθ hρ
    linarith
  have hx : s.x i = e.x i * σ := by rw [hσ, mul_div_cancel₀ _ X0.ne']
  -- the sum over the infecting cities
  have h1 : e.x i * P.toParams.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
        + (1 - 1 / m) * (e.x i * P.toParams.force s i * (σ / ε) - B)
      ≤ ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j)))
        - B * (1 - 1 / m - Real.log m) := by
    have h0 : e.x i * P.toParams.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
        + (1 - 1 / m) * (e.x i * P.toParams.force s i * (σ / ε) - B) + B * (1 - 1 / m - Real.log m)
        = P.toParams.force s i * (e.x i * ((1 - σ / ε) + (1 - 1 / m) * (σ / ε)))
          + P.toParams.force e i * (e.x i * ((1 + Real.log σ - Real.log ε) - (1 - 1 / m)
            + (1 - 1 / m - Real.log m))) := by
      rw [hB]; ring
    rw [le_sub_iff_add_le, h0, TwoStage.Params.force, TwoStage.Params.force, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨-, Aj, Yj, -⟩ := he j
    obtain ⟨-, aj, yj, -⟩ := hs j
    have k1 := TwoStage.infection_term (m := m) σ0 (div_pos aj Aj) ε0
    have k2 := TwoStage.infection_term (m := m) σ0 (div_pos yj Yj) ε0
    have k3 : s.a j = e.a j * (s.a j / e.a j) := (mul_div_cancel₀ _ Aj.ne').symm
    have k4 : s.y j = e.y j * (s.y j / e.y j) := (mul_div_cancel₀ _ Yj.ne').symm
    have k5 := TwoStage.kernel_ge hm0 (div_pos (mul_pos σ0 (div_pos aj Aj)) ε0)
    have k6 := TwoStage.kernel_ge hm0 (div_pos (mul_pos σ0 (div_pos yj Yj)) ε0)
    generalize s.a j / e.a j = ra at k1 k3 k5 ⊢
    generalize s.y j / e.y j = ry at k2 k4 k6 ⊢
    rw [k3, k4]
    have k7 := mul_le_mul_of_nonneg_left k5 (mul_nonneg (mul_nonneg X0.le (hP.WA_nonneg i j)) Aj.le)
    have k8 := mul_le_mul_of_nonneg_left k6 (mul_nonneg (mul_nonneg X0.le (hP.WI_nonneg i j)) Yj.le)
    linear_combination k7 + k8 - e.x i * P.WA i j * e.a j * k1 - e.x i * P.WI i j * e.y j * k2
  -- the logarithmic term
  have h2 : B * ((m - 1) ^ 2 / m) ≤ (P.γ i + P.μ i) * e.a i * ((1 - 1 / m) * (ε / v - 1)) := by
    have k1 : (1 - 1 / m) * (ε / v - 1) = θ * (ε / v - 1) ^ 2 / m := by
      have : m - 1 = θ * (ε / v - 1) := by rw [hm]; ring
      have k0 : 1 - 1 / m = (m - 1) / m := by field_simp
      rw [k0, this]; ring
    have k2 := mul_le_mul_of_nonneg_right hθr
      (mul_nonneg A0.le (div_nonneg (mul_nonneg hθ.le (sq_nonneg (ε / v - 1))) hm0.le))
    have k3 : m - 1 = θ * (ε / v - 1) := by rw [hm]; ring
    rw [k1, k3, hBa]
    refine le_trans (le_of_eq ?_) (k2.trans (le_of_eq ?_)) <;> ring
  have h3 : B * (1 - 1 / m - Real.log m) + B * ((m - 1) ^ 2 / m) = B * hfun m := by
    unfold hfun; field_simp; ring
  have h4 : (1 - 1 / σ) * (B - s.x i * P.toParams.force s i)
        + (1 - 1 / ε) * (s.x i * P.toParams.force s i - B * ε)
      = e.x i * P.toParams.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
        - B * (ε - Real.log ε) - B * hfun (1 / σ) := by
    rw [hx]
    unfold hfun
    rw [one_div σ, Real.log_inv]
    field_simp
    ring
  linarith

/-- **One city.** The first three lines cancel when all cities are added. -/
theorem cityDot_le (hP : P.Valid) (he : P.IsEndemic e) (hc : ∀ i, 0 < c i) (hs : s ∈ P.domain)
    (i : ι) : cityDot P S c e s i
      ≤ c i * ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j)))
        - c i * (e.x i * P.toParams.force e i * (s.a i / e.a i - Real.log (s.a i / e.a i)))
        + TwoStage.secondStage P.toParams c e i * ((s.a i / e.a i - Real.log (s.a i / e.a i))
          - (s.y i / e.y i - Real.log (s.y i / e.y i)))
        - c i * (P.Γ i * Params.size e i * (P.unitsAt e i).lossW (S.slopeAt P e s i)
          (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i) (P.zt e s i)) := by
  have hd := hP.endemic_mem_domain he
  obtain ⟨X0, A0, Y0, -⟩ := hd i
  obtain ⟨x0, a0, y0, -⟩ := hs i
  obtain ⟨hda, hdy, -⟩ := Params.Basic.field_eq_zero_iff.1 he.2.2 i
  have hflow := Params.flow_units hP.toBasic he i
  have hdrift := Params.drift_units hP.toBasic he (hP.δ_pos i) s
  have hdz := Params.dz_units hP.toBasic he (hP.δ_pos i) s
  have hr := hP.r_pos i
  have hg := hP.γμ_pos i
  have hα := hP.α_pos i
  have hq : 0 ≤ TwoStage.secondStage P.toParams c e i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le
      (mul_nonneg (mul_nonneg (hd j).1.le (hP.WI_nonneg j i)) Y0.le)
  have hθ : (P.unitsAt e i).θ = min 1 ((P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i)) := rfl
  have hθ0 : 0 < (P.unitsAt e i).θ := by rw [hθ]; exact lt_min one_pos (div_pos hg hr)
  have hθ1 : (P.unitsAt e i).θ ≤ 1 := by rw [hθ]; exact min_le_left _ _
  have hθr : (P.unitsAt e i).θ * (P.α i + P.κ i + P.μ i) ≤ P.γ i + P.μ i := by
    rw [hθ, ← le_div_iff₀ hr]; exact min_le_right _ _
  unfold cityDot Units.lossW
  rw [← hdz]
  generalize (P.unitsAt e i).dz (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i) (P.zt e s i) = Z
    at hdz ⊢
  generalize S.slopeAt P e s i = g
  generalize (P.unitsAt e i).drift (s.x i / e.x i) (P.zt e s i) = D at hdrift ⊢
  obtain ⟨B, hB⟩ : ∃ B, B = P.Γ i * Params.size e i := ⟨_, rfl⟩
  have hBa : B = (P.α i + P.κ i + P.μ i) * e.a i := hB.trans hflow
  have hBf : B = e.x i * P.toParams.force e i := hBa.trans hda.symm
  rw [← hB] at hdrift hdz ⊢
  rw [← hBf]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s.x i / e.x i := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = s.a i / e.a i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.y i / e.y i := ⟨_, rfl⟩
  have σ0 : 0 < σ := hσ ▸ div_pos x0 X0
  have ε0 : 0 < ε := hε ▸ div_pos a0 A0
  have v0 : 0 < v := hv ▸ div_pos y0 Y0
  have hx : s.x i = e.x i * σ := by rw [hσ, mul_div_cancel₀ _ X0.ne']
  have ha : s.a i = e.a i * ε := by rw [hε, mul_div_cancel₀ _ A0.ne']
  have hy : s.y i = e.y i * v := by rw [hv, mul_div_cancel₀ _ Y0.ne']
  have hxi : e.x i / s.x i = 1 / σ := by rw [hx]; field_simp
  have hai : e.a i / s.a i = 1 / ε := by rw [ha]; field_simp
  have hyi : e.y i / s.y i = 1 / v := by rw [hy]; field_simp
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + (P.unitsAt e i).θ * (ε / v - 1) := ⟨_, rfl⟩
  have key := infection_le hP hd hs i hBf hBa hσ σ0 ε0 v0 hθ0 hθ1 hθr hm
  rw [← hσ, ← hε, ← hv, hxi, hai, hyi, ← hm]
  generalize ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j))) = Φ at key ⊢
  -- the equations
  have h1 : -(P.toParams.da s i + P.toParams.dy s i + B * Z)
      = B - s.x i * P.toParams.force s i - B * D := by
    rw [hdz, P.dx_eq, hdrift, hBa]
    have k1 := Params.Basic.balance he.2.2 i
    have k2 := e.sum_eq_one i
    linear_combination k1 + P.δ i * k2
  have h2 : P.toParams.da s i = s.x i * P.toParams.force s i - B * ε := by
    simp only [TwoStage.Params.da]; rw [hBa, ha]; ring
  have h3 : P.toParams.dy s i = P.α i * e.a i * (ε - v) := by
    simp only [TwoStage.Params.dy]; rw [ha, hy]; linear_combination v * hdy
  have h4 : e.a i * (P.toParams.da s i / e.a i / ε - P.toParams.dy s i / e.y i / v)
      = e.x i * P.toParams.force s i * (σ / ε) - B - (P.γ i + P.μ i) * e.a i * (ε / v - 1) := by
    rw [h2, h3, hdy, hx]; field_simp
  have h5 : TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
        * ((1 - 1 / v) * P.toParams.dy s i)
      ≤ TwoStage.secondStage P.toParams c e i * ((ε - Real.log ε) - (v - Real.log v)) := by
    have k1 : TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
        * ((1 - 1 / v) * P.toParams.dy s i)
        = TwoStage.secondStage P.toParams c e i * ((1 - 1 / v) * (ε - v)) := by
      rw [h3]; field_simp
    have k2 : (1 - 1 / v) * (ε - v) = (ε - Real.log ε) - (v - Real.log v) - hfun (ε / v) := by
      unfold hfun
      rw [Real.log_div ε0.ne' v0.ne']
      field_simp
      ring
    rw [k1, k2]
    exact mul_le_mul_of_nonneg_left (by linarith [hfun_nonneg (div_pos ε0 v0)]) hq
  have h6 : c i * e.a i * ((1 - 1 / m) * (P.toParams.da s i / e.a i / ε - P.toParams.dy s i / e.y i / v))
      = c i * ((1 - 1 / m) * (e.x i * P.toParams.force s i * (σ / ε) - B
        - (P.γ i + P.μ i) * e.a i * (ε / v - 1))) := by rw [← h4]; ring
  have h7 : (σ - 1) / σ = 1 - 1 / σ := by field_simp
  rw [h1, h6, h2, h7]
  have h8 := mul_le_mul_of_nonneg_left key (hc i).le
  linarith

/-- **The derivative of `V`.** -/
theorem Vdot_le (hP : P.Valid) (he : P.IsEndemic e) (hc0 : ∀ i, 0 < c i)
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
      = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)))
    (hs : s ∈ P.domain) : Vdot P S c e s
      ≤ -∑ i, c i * (P.Γ i * Params.size e i * (P.unitsAt e i).lossW (S.slopeAt P e s i)
          (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i) (P.zt e s i)) := by
  -- the terms that cancel when all cities are added
  have h0 : ∑ i, (c i * ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j)))
        - c i * (e.x i * P.toParams.force e i * (s.a i / e.a i - Real.log (s.a i / e.a i)))
        + TwoStage.secondStage P.toParams c e i * ((s.a i / e.a i - Real.log (s.a i / e.a i))
          - (s.y i / e.y i - Real.log (s.y i / e.y i)))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : c i * (e.x i * P.toParams.force e i)
        = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)) := by
      rw [← hc i, TwoStage.Params.force, Finset.mul_sum, Finset.mul_sum]
    have h2 : c i * (e.x i * P.toParams.force e i * (s.a i / e.a i - Real.log (s.a i / e.a i)))
        = c i * (e.x i * P.toParams.force e i) * (s.a i / e.a i - Real.log (s.a i / e.a i)) := by ring
    rw [h2, h1, TwoStage.secondStage, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    ring
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    cityDot_le (S := S) hP he hc0 hs i
  rw [Finset.sum_sub_distrib, h0, zero_sub] at h1
  exact h1

end SIRS.VaccinatedNetwork
