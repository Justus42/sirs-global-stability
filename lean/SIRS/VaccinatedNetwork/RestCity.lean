module

public import SIRS.VaccinatedNetwork.City
public import SIRS.VaccinatedNetwork.Kernel

@[expose] public section

/-!
# One city whose first stage recovers faster, with short immunity

The remaining case of `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md`. The storage function has two terms,
one in `ζ = z / z*` and one in `M = d - c₀ * (y / y* - 1) + c₁ * (ζ - 1)`. `Units.Rest.exists_store` gives
the constants and the inequality. It is a weighted mean of the two kernel inequalities of
`SIRS/VaccinatedNetwork/Kernel.lean`.
-/

open Set

namespace SIRS.VaccinatedNetwork.Units

open Kernel

/-- What holds in these units in the remaining case: `ν < κ`, `γ < κ` and
`(γ - ν) * (α + κ - ν) < δ * (κ - ν)`, where `1 / a` is `α + κ`. -/
structure Rest (U : Units) : Prop where
  δ_pos : 0 < U.δ
  ν_nonneg : 0 ≤ U.ν
  ν_lt : U.ν < U.κ
  one_lt_κ : 1 < U.κ
  γ_pos : 0 < U.γ
  a_pos : 0 < U.a
  y_pos : 0 < U.y
  P_pos : 0 < U.P
  sum : U.a + U.y = 1
  flow : U.κ * U.a + U.γ * U.y = 1
  short : (U.γ - U.ν) * (1 / U.a - U.ν) < U.δ * (U.κ - U.ν)

namespace Rest

variable {U : Units} (h : U.Rest)

include h

theorem ℓ_pos : 0 < U.ℓ := by
  have h1 : 0 < U.ν + U.δ := add_pos_of_nonneg_of_pos h.ν_nonneg h.δ_pos
  have := h.P_pos; have := h.δ_pos
  unfold ℓ; positivity

theorem n_nonneg : 0 ≤ U.n := mul_nonneg h.ν_nonneg h.ℓ_pos.le

theorem zs_pos : 0 < U.zs := div_pos (by linarith [h.n_nonneg]) h.δ_pos

/-- The choice of the constant `η`. Here `b = 1 + n`, `Δ = κ - ν`, `m = γ / a`. -/
theorem exists_eta {b Δ m : ℝ} (hb : b = 1 + U.n) (hΔ : Δ = U.κ - U.ν) (hm : m = U.γ / U.a) :
    ∃ η β E L : ℝ, 0 < η ∧ 0 < β ∧ 0 < E ∧
      U.δ * Δ * U.ℓ * β = b * (U.κ + U.δ + (U.κ - 1) * U.δ * η) ∧
      E = U.ν + U.δ + (U.ν - 1) * η * U.δ ∧
      L = max β ((b + U.n * β) / (b + U.n)) ∧
      U.ℓ * U.δ * Δ * (m - η * U.δ * Δ) * L = m * b * E := by
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have hδ := h.δ_pos
  have ha := h.a_pos
  have hκ := h.one_lt_κ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith [h.ν_lt]
  have hb0 : 0 < b := by rw [hb]; linarith
  have hm0 : 0 < m := by rw [hm]; exact div_pos h.γ_pos ha
  have hD : 0 < U.δ * Δ * U.ℓ := by positivity
  let β : ℝ → ℝ := fun η => b * (U.κ + U.δ + (U.κ - 1) * U.δ * η) / (U.δ * Δ * U.ℓ)
  have hβ : ∀ η, U.δ * Δ * U.ℓ * β η = b * (U.κ + U.δ + (U.κ - 1) * U.δ * η) := fun η =>
    mul_div_cancel₀ _ hD.ne'
  let L : ℝ → ℝ := fun η => max (β η) ((b + U.n * β η) / (b + U.n))
  let f : ℝ → ℝ := fun η => U.ℓ * U.δ * Δ * (m - η * U.δ * Δ) * L η
    - m * b * (U.ν + U.δ + (U.ν - 1) * η * U.δ)
  have cβ : Continuous β := by fun_prop
  have cf : Continuous f := by
    have cL : Continuous L := cβ.max ((continuous_const.add (continuous_const.mul cβ)).div_const _)
    fun_prop
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = m / (U.δ * Δ) := ⟨_, rfl⟩
  have hη₁0 : 0 < η₁ := by rw [hη₁]; positivity
  have e₁ : η₁ * U.δ * Δ = m := by rw [hη₁]; field_simp
  have f0 : 0 < f 0 := by
    have h1 : U.ℓ * U.δ * Δ * m * β 0 ≤ U.ℓ * U.δ * Δ * m * L 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 := hβ 0
    have h3 : 0 < m * b * Δ := by positivity
    have h4 : U.ℓ * U.δ * Δ * m * β 0 = m * b * (U.κ + U.δ) := by linear_combination m * h2
    have h5 : f 0 = U.ℓ * U.δ * Δ * m * L 0 - m * b * (U.ν + U.δ) := by simp only [f]; ring
    rw [h5]
    rw [hΔ] at h3
    linarith
  have f1 : f η₁ < 0 := by
    have h1 : U.κ + (1 / U.a) * U.γ = 1 / U.a + U.γ := by
      field_simp; linear_combination h.flow - U.γ * h.sum
    have h2 : 0 < U.δ * Δ - (U.γ - U.ν) * (1 / U.a - U.ν) := by rw [hΔ]; linarith [h.short]
    have h3 : Δ * (U.ν + U.δ + (U.ν - 1) * η₁ * U.δ) = U.δ * Δ - (U.γ - U.ν) * (1 / U.a - U.ν) := by
      have h4 : m = (1 / U.a) * U.γ := by rw [hm]; ring
      have h5 : Δ * (U.ν + U.δ + (U.ν - 1) * η₁ * U.δ) = Δ * (U.ν + U.δ) + (U.ν - 1) * m := by
        rw [← e₁]; ring
      rw [h5, h4, hΔ]
      linear_combination U.ν * h1
    have h4 : 0 < U.ν + U.δ + (U.ν - 1) * η₁ * U.δ :=
      pos_of_mul_pos_right (h3 ▸ h2) hΔ0.le
    have h5 : f η₁ = -(m * b * (U.ν + U.δ + (U.ν - 1) * η₁ * U.δ)) := by
      simp only [f]; rw [e₁]; ring
    rw [h5]
    exact neg_neg_of_pos (by positivity)
  obtain ⟨η, ⟨hη0, hη1⟩, hη⟩ := intermediate_value_Ioo' hη₁0.le cf.continuousOn ⟨f1, f0⟩
  have hβ0 : 0 < β η := by
    have : 0 < b * (U.κ + U.δ + (U.κ - 1) * U.δ * η) := by
      have : 0 < U.κ - 1 := by linarith
      positivity
    exact div_pos this hD
  have hη' : U.ℓ * U.δ * Δ * (m - η * U.δ * Δ) * L η = m * b * (U.ν + U.δ + (U.ν - 1) * η * U.δ) := by
    have : f η = 0 := hη
    simp only [f] at this
    linarith
  refine ⟨η, β η, _, L η, hη0, hβ0, ?_, hβ η, rfl, rfl, hη'⟩
  have h1 : 0 < m - η * U.δ * Δ := by
    have := mul_lt_mul_of_pos_right hη1 (mul_pos hδ hΔ0)
    linarith
  have h2 : 0 < L η := lt_max_of_lt_left hβ0
  have h3 : 0 < m * b * (U.ν + U.δ + (U.ν - 1) * η * U.δ) := by rw [← hη']; positivity
  exact pos_of_mul_pos_right h3 (by positivity)

/-- The slope of the first term of the storage function. -/
noncomputable def slope (θ q ζ : ℝ) : ℝ := ((1 - θ) * (1 - chiSq ζ) + θ * (1 - 1 / ζ)) / q

omit h in
theorem continuousOn_slope {θ q : ℝ} : ContinuousOn (slope θ q) (Ioi 0) :=
  ((continuousOn_const.mul (continuousOn_const.sub continuousOn_chiSq)).add (continuousOn_const.mul
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun _ hz => (mem_Ioi.1 hz).ne')))).div_const _

omit h in
theorem slope_neg {θ q ζ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hq : 0 < q) (h0 : 0 < ζ) (h1 : ζ < 1) :
    slope θ q ζ < 0 := by
  have h2 := one_lt_chiSq h0 h1
  have h3 : 1 < 1 / ζ := (one_lt_div h0).2 h1
  have h4 := mul_pos (sub_pos.2 hθ1) (sub_pos.2 h2)
  have h5 := mul_nonneg hθ (sub_pos.2 h3).le
  exact div_neg_of_neg_of_pos (by linarith) hq

omit h in
theorem slope_pos {θ q ζ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hq : 0 < q) (h1 : 1 < ζ) :
    0 < slope θ q ζ := by
  have h2 := chiSq_lt_one h1
  have h3 : 1 / ζ < 1 := (div_lt_one (by linarith)).2 h1
  have h4 := mul_pos (sub_pos.2 hθ1) (sub_pos.2 h2)
  have h5 := mul_nonneg hθ (sub_pos.2 h3).le
  exact div_pos (by linarith) hq

/-- **One city.** `A₁ * slope` and `A₂ * (1 - d / M)` are the slopes of the two terms of the storage function.
-/
theorem exists_store : ∃ d c₀ c₁ A₁ A₂ : ℝ, ∃ σ : ℝ → ℝ, 0 < d ∧ 0 < c₀ ∧ 0 < A₁ ∧ 0 < A₂ ∧
    ContinuousOn σ (Ioi 0) ∧ (∀ ζ, 0 < ζ → ζ < 1 → σ ζ < 0) ∧ (∀ ζ, 1 < ζ → 0 < σ ζ) ∧
    ∀ s e v ζ : ℝ, 0 < s → 0 < e → 0 < v → 0 < ζ →
      U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (U.zs * ζ - U.zs) →
      ∀ M F : ℝ, M = d - c₀ * (v - 1) + c₁ * (ζ - 1) →
        F = hfun (1 / s) + (s - 1) / s * U.drift s (U.zs * ζ)
          - A₁ * (σ ζ * (U.dz s e v (U.zs * ζ) / U.zs))
          - A₂ * ((1 - d / M) * (-(c₀ * (U.γ * (e - v))) + c₁ * (U.dz s e v (U.zs * ζ) / U.zs))) →
        0 < M ∧ 0 ≤ F ∧ (F = 0 → s = 1 ∧ ζ = 1 ∧ v = 1) := by
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have hδ := h.δ_pos
  have ha := h.a_pos
  have hz0 := h.zs_pos
  obtain ⟨b, hb⟩ : ∃ b, b = 1 + U.n := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = U.κ - U.ν := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = U.γ / U.a := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = U.κ - 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by linarith
  have hΔ0 : 0 < Δ := by linarith [h.ν_lt]
  have hl0 : 0 < l := by linarith [h.one_lt_κ]
  have hm0 : 0 < m := hm ▸ div_pos h.γ_pos ha
  obtain ⟨η, β, E, L, hη0, hβ0, hE0, hβ, hE, hL, hG⟩ := h.exists_eta hb hΔ hm
  rw [← hl] at hβ
  have hδz : U.δ * U.zs = b := by rw [hb]; unfold zs; field_simp
  have hnν : U.n = U.ν * U.ℓ := rfl
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = U.n / b := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ div_nonneg hn hb0.le
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hb0]; linarith
  have hnθ : U.n = b * θ := by rw [hθ]; field_simp
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = l / (Δ * U.ℓ) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  have hq0 : 0 < max 1 β := lt_max_of_lt_left one_pos
  have hθβ : 0 < 1 + θ * β := by positivity
  refine ⟨1 + β, c₀, c₀ * η * b, b ^ 2 / (U.δ * Δ * U.ℓ), (1 + θ * β) * (U.δ * Δ) / (m * E * c₀),
    slope θ (max 1 β), by linarith, hc₀0, by positivity, by positivity, continuousOn_slope,
    fun ζ h0 h1 => slope_neg hθ0 hθ1 hq0 h0 h1, fun ζ h1 => slope_pos hθ0 hθ1 hq0 h1, ?_⟩
  intro s e v ζ hs he hv hζ hN M F hM hF
  have hκy : (U.κ - U.γ) * U.y = l := by rw [hl]; linear_combination U.κ * h.sum - h.flow
  obtain ⟨B, hB⟩ : ∃ B, B = s - M + β * ζ := ⟨_, rfl⟩
  -- the drift and the equation for the immune
  have hD : U.drift s (U.zs * ζ) = U.n * (s - 1) - b * (ζ - 1) := by
    unfold drift; linear_combination -(ζ - 1) * hδz
  have hN' : U.δ * (U.a * e + U.y * v) = U.δ * (1 - U.ℓ * (s - 1)) - b * (ζ - 1) := by
    rw [hN]; linear_combination -(ζ - 1) * hδz
  have hcΔ : c₀ * (Δ * U.ℓ) = l := by rw [hc₀]; field_simp
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = v - 1 - η * b * (ζ - 1) := ⟨_, rfl⟩
  have hMZ : c₀ * Z = 1 + β - M := by rw [hM, hZ]; ring
  have hB' : U.δ * (Δ * U.ℓ * B) = U.δ * Δ * U.ℓ * (s - 1)
      + b * (U.κ + U.δ + l * U.δ * η) * (ζ - 1) + U.δ * l * Z := by
    rw [hB]
    linear_combination (ζ - 1) * hβ - U.δ * Δ * U.ℓ * hMZ + (U.δ * Z) * hcΔ
  have hdz : U.dz s e v (U.zs * ζ) = -(Δ * U.ℓ * B) := by
    refine mul_left_cancel₀ hδ.ne' ?_
    unfold dz
    rw [hD]
    linear_combination U.κ * hN' - U.δ * v * hκy + hB' + U.δ * l * hZ + U.δ * (s - 1) * hnν
      + U.δ * U.ℓ * (s - 1) * hΔ - U.δ * hl
  -- `M` is greater than `s`
  have hsM : s < M := by
    have h1 : 0 < U.κ * U.a * e + U.γ * U.y * v := by
      have := h.one_lt_κ; have := h.γ_pos; have := h.y_pos
      positivity
    have h2 : Δ * U.ℓ * B < b * ζ := by
      have h3 : U.dz s e v (U.zs * ζ) = U.κ * U.a * e + U.γ * U.y * v - 1 + (U.n * (s - 1) - b * (ζ - 1)) := by
        unfold dz; rw [hD]
      have := mul_nonneg hn hs.le
      linarith
    have h3 : b * ζ ≤ Δ * U.ℓ * (β * ζ) := by
      refine le_of_mul_le_mul_left ?_ hδ
      have h4 : U.δ * (Δ * U.ℓ * (β * ζ)) = U.δ * (b * ζ) + b * ζ * (U.κ + l * U.δ * η) := by
        linear_combination ζ * hβ
      have h5 : 0 ≤ b * ζ * (U.κ + l * U.δ * η) := by
        have := h.one_lt_κ
        positivity
      linarith
    have h4 := lt_of_mul_lt_mul_left (h2.trans_le h3) (by positivity)
    linarith
  have hM0 : 0 < M := hs.trans hsM
  -- the derivative of `M`
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + θ * β) * (U.δ * Δ) / (m * E * c₀)
      * (-(c₀ * (U.γ * (e - v))) + c₀ * η * b * (U.dz s e v (U.zs * ζ) / U.zs)) := ⟨_, rfl⟩
  have hγm : U.γ = m * U.a := by rw [hm]; field_simp
  have hX' : m * E * X = (1 + θ * β) * (U.ℓ * U.δ * Δ * (m - η * U.δ * Δ) * B - m * b * E * (ζ - 1)
      - m * U.δ * (U.ν - 1) * Z) := by
    have h1 : b * (U.dz s e v (U.zs * ζ) / U.zs) = -(U.δ * (Δ * U.ℓ * B)) := by
      rw [hdz, ← hδz]; field_simp
    have h2 : m * E * X = -((1 + θ * β) * (U.δ * Δ) * (U.γ * (e - v)
        - η * (b * (U.dz s e v (U.zs * ζ) / U.zs)))) := by
      rw [hX]; field_simp; ring
    have h3 : U.δ * (U.γ * (e - v)) = m * (U.δ * (U.a * e + U.y * v) - U.δ * v) := by
      rw [hγm]; linear_combination -(U.δ * m * v) * h.sum
    rw [h2, h1]
    linear_combination -((1 + θ * β) * Δ) * h3 - ((1 + θ * β) * Δ * m) * hN'
      - ((1 + θ * β) * m) * hB' - ((1 + θ * β) * Δ * m * U.δ) * hZ
      + ((1 + θ * β) * m * b * (ζ - 1)) * hE + ((1 + θ * β) * m * U.δ * Z) * (hΔ - hl)
      + ((1 + θ * β) * m * b * (ζ - 1)) * (U.δ * η * (hΔ - hl) + hΔ)
  -- the coefficient of the square
  have hR : E * U.n * c₀ - (1 + θ * β) * U.δ * (U.ν - 1) = U.ν + U.δ := by
    refine mul_left_cancel₀ hΔ0.ne' ?_
    have h1 : U.δ * Δ * (θ * β) = U.ν * (U.κ + U.δ + l * U.δ * η) := by
      refine mul_left_cancel₀ (mul_pos hb0 hℓ).ne' ?_
      linear_combination (-(U.δ * Δ * U.ℓ * β)) * hnθ + U.n * hβ
        + b * (U.κ + U.δ + l * U.δ * η) * hnν
    linear_combination E * (Δ * c₀) * hnν + E * U.ν * hcΔ - (U.ν - 1) * h1 + U.ν * l * hE
      - (U.δ * (U.ν - 1)) * hΔ + (U.ν * (U.ν + U.δ)) * hl - (U.ν + U.δ) * hΔ
  obtain ⟨t, ht⟩ : ∃ t, t = (1 + β) / M - 1 := ⟨_, rfl⟩
  have ht' : t = c₀ * Z / M := by rw [ht, hMZ]; field_simp
  have hbθ : b * (1 - θ) = 1 := by linear_combination hb + hnθ
  -- the first two terms
  have hF1 : hfun (1 / s) + (s - 1) / s * U.drift s (U.zs * ζ)
      = (hfun (ζ / s) - hfun ζ) + U.n * (ζ / s - ζ + s - 1) := by
    rw [hD]
    unfold hfun
    rw [Real.log_div one_ne_zero hs.ne', Real.log_div hζ.ne' hs.ne', Real.log_one]
    field_simp
    linear_combination -((s - 1) * (ζ - 1)) * hb
  have hF2 : b ^ 2 / (U.δ * Δ * U.ℓ) * (slope θ (max 1 β) ζ * (U.dz s e v (U.zs * ζ) / U.zs))
      = -(b * slope θ (max 1 β) ζ * B) := by
    rw [hdz, ← hδz]; field_simp
  have hF3 : F = (hfun (ζ / s) - hfun ζ) + U.n * (ζ / s - ζ + s - 1)
      + b * slope θ (max 1 β) ζ * B + t * X := by
    rw [hF, hF1, hF2, hX, ht]; ring
  -- the derivative of `M` once more, with `g = (1 + θ * β) / L`
  have key : ∀ g, g * L = 1 + θ * β → E * X = b * E * g * B - (1 + θ * β) * (b * E * (ζ - 1)
      + U.δ * (U.ν - 1) * Z) := by
    intro g hg
    have hL0 : L ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hθβ.ne hg
    refine mul_left_cancel₀ (mul_ne_zero hm0.ne' hL0) ?_
    linear_combination L * hX' + ((1 + θ * β) * B) * hG - (m * b * E * B) * hg
  have hbn : b + U.n = b * (1 + θ) := by linear_combination hnθ
  have hbnβ : b + U.n * β = b * (1 + θ * β) := by linear_combination β * hnθ
  have hL' : L = max β ((1 + θ * β) / (1 + θ)) := by
    rw [hL, hbn, hbnβ, mul_div_mul_left _ _ hb0.ne']
  have hsq : t * ((U.ν + U.δ) / E * Z) = c₀ * (U.ν + U.δ) / (E * M) * Z ^ 2 := by
    rw [ht']; field_simp
  have hνδ : 0 < U.ν + U.δ := add_pos_of_nonneg_of_pos h.ν_nonneg hδ
  obtain ⟨K, Φ, hK, hK0, hΦ, hdec⟩ : ∃ K Φ : ℝ, 0 ≤ K ∧ (K = 0 → s = 1 ∧ ζ = 1) ∧ 0 ≤ Φ ∧
      F = K + U.n * Φ + c₀ * (U.ν + U.δ) / (E * M) * Z ^ 2 := by
    rcases le_total β 1 with hβ1 | hβ1
    · obtain ⟨k1, k2⟩ := noVacc_small hβ0 hβ1 hs hζ hsM.le
      refine ⟨_, _, k1, k2, vacc_small (β := β) hs hζ hsM.le, ?_⟩
      have hLv : L = (1 + θ * β) / (1 + θ) := by
        rw [hL']
        refine max_eq_right ?_
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hx := key (1 + θ) (by rw [hLv]; field_simp)
      have hx' : X = (B - (ζ - 1)) + U.n * (2 * s - (1 - β) * ζ - M) + (U.ν + U.δ) / E * Z := by
        refine mul_left_cancel₀ hE0.ne' ?_
        have e1 : E * ((U.ν + U.δ) / E * Z) = (U.ν + U.δ) * Z := by field_simp
        rw [mul_add, e1]
        linear_combination hx + Z * hR + (E * (B - (ζ - 1))) * hb - (E * (B - β * (ζ - 1))) * hnθ
          - (E * U.n) * hMZ + (2 * E * U.n) * hB
      rw [hF3, ← hsq, ← ht, hx', max_eq_left hβ1, ← hB]
      unfold slope
      linear_combination ((1 - chiSq ζ) * B) * hbθ - ((1 - 1 / ζ) * B) * hnθ
    · obtain ⟨k1, k2⟩ := noVacc_large hβ1 hs hζ hsM.le
      refine ⟨_, _, k1, k2, vacc_large hβ1 hs hζ hsM.le, ?_⟩
      have hLv : L = β := by
        rw [hL']
        refine max_eq_left ?_
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hx := key (1 / β + θ) (by rw [hLv]; field_simp)
      have hx' : X = (B / β - (ζ - 1)) + U.n * ((1 + 1 / β) * s - M / β) + (U.ν + U.δ) / E * Z := by
        refine mul_left_cancel₀ hE0.ne' ?_
        have e1 : E * ((U.ν + U.δ) / E * Z) = (U.ν + U.δ) * Z := by field_simp
        rw [mul_add, e1]
        linear_combination hx + Z * hR + (E * (B / β - (ζ - 1))) * hb - (E * (B - β * (ζ - 1))) * hnθ
          - (E * U.n) * hMZ + (E * U.n * (1 + 1 / β)) * hB + (E * U.n * ζ) * mul_inv_cancel₀ hβ0.ne'
      rw [hF3, ← hsq, ← ht, hx', max_eq_right hβ1, ← hB]
      unfold slope
      linear_combination ((1 - chiSq ζ) / β * B) * hbθ - ((1 - 1 / ζ) / β * B) * hnθ
  have hc : 0 < c₀ * (U.ν + U.δ) / (E * M) := by positivity
  have h1 := mul_nonneg hn hΦ
  have h2 := mul_nonneg hc.le (sq_nonneg Z)
  refine ⟨hM0, by linarith, fun h0 => ?_⟩
  obtain ⟨r1, r2⟩ := hK0 (by linarith)
  have h3 : c₀ * (U.ν + U.δ) / (E * M) * Z ^ 2 = 0 := by linarith
  have h4 : Z = 0 := by simpa [hc.ne'] using h3
  refine ⟨r1, r2, ?_⟩
  rw [h4, r2] at hZ
  linarith

end Rest

end SIRS.VaccinatedNetwork.Units
