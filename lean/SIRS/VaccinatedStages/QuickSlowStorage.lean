module

public import SIRS.VaccinatedStages.Normal

@[expose] public section

/-!
# Two infectious stages with vaccination: storage functions for `κ < 1`, `ν < 1`

Three storage functions in convenient units. Here `D = ν x + δ (M - 1)` with the deviation `x` of the
susceptible people and `M` infected people, so that `1 - D` is the inflow of susceptible people, and
`θ = (ν + δ) x / (1 + δ)` is the value of `D` at which the number of infected people is `1 - θ`.

* `tiltSupply`: a multiple of `(D - θ) (D + d θ)`, for both stages (`storesV_tilt`).
* `firstSupply` and `secondSupply`: one for each stage, if the susceptible people do not enter the
  Lyapunov function otherwise (`exists_storesV_first`, `storesV_second`).
-/

namespace SIRS.VaccinatedStages.Rates

variable {R : Rates}

/-- `D` in terms of the deviations of the susceptible and the immune people. -/
def inflow (R : Rates) (x z : ℝ) : ℝ := (R.ν + R.δ) * x - R.δ * (z + x)

/-- The supply for both stages. -/
noncomputable def tiltSupply (R : Rates) (K d x z _v : ℝ) : ℝ :=
  K * ((R.inflow x z - (R.ν + R.δ) * x / (1 + R.δ))
    * (R.inflow x z + d * ((R.ν + R.δ) * x / (1 + R.δ))))

/-- The condition for `tiltSupply`. -/
def TiltBound (R : Rates) (d : ℝ) : Prop :=
  R.δ * ((R.α + R.γ) * (1 - R.ν) + (R.ν + R.δ) * (1 - R.κ)) ^ 2
    ≤ (1 + d) * ((R.ν + R.δ) * ((R.α + R.γ) * (1 - R.ν) * (R.α + R.γ - (1 - R.κ))
      + (R.ν + R.δ) * (1 - R.κ) * (R.α + R.γ + R.κ + R.δ)))

theorem storesV_tilt (h : R.Normal) (hν : R.ν < 1) {K d : ℝ} (hK : 0 < K) (hd : 0 ≤ d)
    (hb : R.TiltBound d) : R.StoresV (R.tiltSupply K d) := by
  have hA := h.valid.A_pos
  have hν0 := h.valid.ν_nonneg
  have hδ := h.δ_pos
  have hm := h.m_pos
  have hB := sub_pos.2 h.κ_lt
  have hν1 := sub_pos.2 hν
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = R.δ := ⟨_, rfl⟩
  obtain ⟨m, hme⟩ : ∃ m, m = R.α + R.γ := ⟨_, rfl⟩
  obtain ⟨A, hAe⟩ : ∃ A, A = R.ν + δ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (1 + d) * A / (1 + δ) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (1 - R.ν) / (1 + δ) := ⟨_, rfl⟩
  obtain ⟨b, hbe⟩ : ∃ b, b = (m * (1 - R.ν) + A * (1 - R.κ)) / (1 + δ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b * (m + R.κ + δ) - ζ * (m * (1 + δ)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hAe, hδe]; exact hA
  rw [← hδe] at hδ
  rw [← hme] at hm
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  have hb0 : 0 < b := by rw [hbe]; positivity
  have hH0 : 0 < H := by rw [hH]; positivity
  have h1 : δ * ζ ≤ H := by
    rw [hH, hζ, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), hAe]
    have e1 := mul_nonneg hd hA0.le
    have e2 := mul_nonneg hδ.le hν0
    rw [hAe] at e1
    linarith
  have h2 : δ * b ^ 2 ≤ H * c := by
    have e1 : H * c - δ * b ^ 2 = ((1 + d) * (A * (m * (1 - R.ν) * (m - (1 - R.κ))
        + A * (1 - R.κ) * (m + R.κ + δ))) - δ * (m * (1 - R.ν) + A * (1 - R.κ)) ^ 2)
          / (1 + δ) ^ 2 := by
      rw [hH, hc, hbe, hζ]; field_simp; ring
    have e2 : 0 ≤ H * c - δ * b ^ 2 := by
      rw [e1]
      refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
      have := hb
      unfold TiltBound at this
      rw [← hδe, ← hme, ← hAe] at this
      exact this
    linarith
  refine ⟨K * (δ * H * (b + ζ * (m + R.κ + δ)) / 2 - δ ^ 2 * ζ * b), K * (δ * H * ζ * (m * (1 + δ))),
    K * (δ * H * b * (m * (1 + δ)) / 2), fun η₁ η₀ => ?_, fun xh η₁ η₀ => ?_⟩
  · have e0 := quad_nonneg (a := δ * H * b * (m * (1 + δ)) / 2) (b := δ * H * ζ * (m * (1 + δ)))
      (c := δ * H * (b + ζ * (m + R.κ + δ)) / 2 - δ ^ 2 * ζ * b) (by positivity) (by
        have e1 := mul_nonneg (mul_nonneg hb0.le hb0.le) (sub_nonneg.2 h1)
        have e2 := mul_nonneg hζ0.le (sub_nonneg.2 h2)
        have e3 : 0 ≤ δ ^ 2 * H * (m * (1 + δ)) * (b * b * (H - δ * ζ) + ζ * (H * c - δ * b ^ 2)) := by
          positivity
        rw [hc] at e3
        linarith) η₀ η₁
    have := mul_nonneg hK.le e0
    linarith
  · have e1 : 0 ≤ K * (δ * (ζ * (H - δ * ζ) * (xh - (m + R.κ + δ) * η₁ - m * (1 + δ) * η₀) ^ 2
        + (H * c - δ * b ^ 2) * η₁ ^ 2)) := by
      have := sub_nonneg.2 h1
      have := sub_nonneg.2 h2
      positivity
    refine le_of_sub_nonneg (e1.trans_eq ?_)
    unfold tiltSupply inflow osc
    rw [← hδe, ← hme, ← hAe, hc, hbe, hζ, hH, hAe]
    field_simp
    ring

/-! ### One function for each stage -/

/-- The supply for the first stage: `u (e - 1)` and a little more. -/
noncomputable def firstSupply (R : Rates) (ε x z v : ℝ) : ℝ :=
  x / R.X * (v - (R.α + R.κ) * (x + z + v)) + ε * x ^ 2

/-- `(p + a q + b w)² ≤ (1 + a² / c + b² / d) (p² + c q² + d w²)`. -/
theorem sq_sum_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (a b p q w : ℝ) :
    (p + a * q + b * w) ^ 2
      ≤ (1 + a ^ 2 / c + b ^ 2 / d) * (p ^ 2 + c * q ^ 2 + d * w ^ 2) := by
  have h : (1 + a ^ 2 / c + b ^ 2 / d) * (p ^ 2 + c * q ^ 2 + d * w ^ 2) - (p + a * q + b * w) ^ 2
      = (a * p - c * q) ^ 2 / c + (b * p - d * w) ^ 2 / d + (a * d * w - b * c * q) ^ 2 / (c * d) := by
    field_simp; ring
  have : 0 ≤ (a * p - c * q) ^ 2 / c + (b * p - d * w) ^ 2 / d
      + (a * d * w - b * c * q) ^ 2 / (c * d) := by positivity
  linarith

theorem Normal.one_lt (h : R.Normal) : 1 < R.α + R.κ ∧ 1 < R.γ := by
  have h1 := h.valid.E_pos
  have h2 : R.E < 1 := by linarith [h.sum, h.valid.Y_pos]
  have h3 : 1 < R.α + R.κ := by
    by_contra! h4
    have := mul_le_mul_of_nonneg_right h4 h1.le
    linarith [h.one]
  refine ⟨h3, ?_⟩
  have h4 : (R.γ - 1) * (R.α + R.κ - 1) = 1 - R.κ := by linear_combination h.eq_γ
  exact sub_pos.1 (pos_of_mul_pos_left (h4 ▸ sub_pos.2 h.κ_lt) (sub_pos.2 h3).le)

theorem exists_storesV_first (h : R.Normal) : ∃ ε > 0, R.StoresV (R.firstSupply ε) := by
  have hA := h.valid.A_pos
  have hν0 := h.valid.ν_nonneg
  have hκ0 := h.valid.κ_nonneg
  have hδ := h.δ_pos
  have hm := h.m_pos
  have hX := h.valid.X_pos
  obtain ⟨hr1, hγ1⟩ := h.one_lt
  have hγ := h.valid.γ_pos
  obtain ⟨r, hr⟩ : ∃ r, r = R.α + R.κ := ⟨_, rfl⟩
  have hγr := h.eq_γ
  rw [← hr] at hr1 hγr
  have hα : R.α = R.γ * r - R.γ := by linarith
  have hκ : R.κ = r - R.γ * r + R.γ := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = R.ν * (r + R.δ) + R.δ * (R.κ + R.δ) + R.γ * R.κ
    + (R.α + R.γ) * (R.γ - 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    have := sub_pos.2 hγ1
    rw [hc]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = R.γ * (R.ν + R.δ) * ((R.α + R.γ) * (1 + R.δ)) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  obtain ⟨l, hl⟩ : ∃ l, l = 1 + (R.α + R.γ + R.κ + R.δ) ^ 2 / c
    + ((R.α + R.γ) * (1 + R.δ)) ^ 2 / d := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hr0 : 0 < r := by linarith
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = (R.α + R.γ) * (1 + R.δ) := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = R.α + R.γ + R.κ + R.δ := ⟨_, rfl⟩
  have hD₀0 : 0 < D₀ := by rw [hD₀]; positivity
  have hD₁0 : 0 < D₁ := by rw [hD₁]; positivity
  have hcD : c = D₁ * (R.γ + (R.ν + R.δ)) - D₀ - R.γ * (R.ν + R.δ) := by
    rw [hc, hD₀, hD₁, hα, hκ]; ring
  refine ⟨r / R.X / l, by positivity, r / R.X * ((D₁ + R.γ + (R.ν + R.δ)) / 2),
    r / R.X * (D₀ + R.γ * (R.ν + R.δ)),
    r / R.X * ((D₁ * (R.γ * (R.ν + R.δ)) + D₀ * (R.γ + (R.ν + R.δ))) / 2),
    fun η₁ η₀ => ?_, fun xh η₁ η₀ => ?_⟩
  · have e0 := quad_nonneg (a := (D₁ + R.γ + (R.ν + R.δ)) / 2) (b := D₀ + R.γ * (R.ν + R.δ))
      (c := (D₁ * (R.γ * (R.ν + R.δ)) + D₀ * (R.γ + (R.ν + R.δ))) / 2) (by positivity) (by
        have e1 : 0 ≤ D₀ * (R.γ - (R.ν + R.δ)) ^ 2 + D₁ ^ 2 * (R.γ * (R.ν + R.δ))
            + 4 * D₀ * R.γ * (R.ν + R.δ)
            + (D₀ + R.γ * (R.ν + R.δ)) * c := by positivity
        rw [hcD] at e1
        linarith) η₁ η₀
    have := mul_nonneg (by positivity : 0 ≤ r / R.X) e0
    linarith
  · obtain ⟨p, hp⟩ : ∃ p, p = xh - D₁ * η₁ - D₀ * η₀ := ⟨_, rfl⟩
    have e1 := sq_sum_le hc0 hd0 D₁ D₀ p η₁ η₀
    have e2 : p + D₁ * η₁ + D₀ * η₀ = xh := by rw [hp]; ring
    rw [e2, hD₀, hD₁, ← hl] at e1
    have e3 : r / R.X / l * xh ^ 2 ≤ r / R.X * (p ^ 2 + c * η₁ ^ 2 + d * η₀ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hl0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    unfold firstSupply osc
    rw [← hr]
    rw [← hD₀, ← hD₁, ← hp]
    refine le_of_sub_nonneg ((sub_nonneg.2 e3).trans_eq ?_)
    rw [hcD, hd, hp, hD₁, hD₀, hα, hκ]
    field_simp
    ring

/-- The supply for the second stage: `u (v - 1)` and a positive definite form in `U` and `v - 1`,
where `U = r X u + (e - 1)`. -/
noncomputable def secondSupply (R : Rates) (T y x z v : ℝ) : ℝ :=
  x / R.X * v + ((v - (R.α + R.κ) * (z + v)) ^ 2
    + (2 * y - 1) * ((v - (R.α + R.κ) * (z + v)) * v) + (T + (T - 2) * y) * v ^ 2)
      / ((R.α + R.κ) * R.X * (T - y))

theorem storesV_second (h : R.Normal) {T y : ℝ} (hT : T = (R.α + R.κ) * (1 + R.δ) / (R.ν + R.δ))
    (hy : y = (R.α + R.κ - R.ν) / R.γ) (hTy : y < T) : R.StoresV (R.secondSupply T y) := by
  have hA := h.valid.A_pos
  have hX := h.valid.X_pos
  have hγ := h.valid.γ_pos
  have hr0 : 0 < R.α + R.κ := by linarith [h.one_lt.1]
  have hq := sub_pos.2 hTy
  have hγr := h.eq_γ
  obtain ⟨r, hr⟩ : ∃ r, r = R.α + R.κ := ⟨_, rfl⟩
  rw [← hr] at hr0 hγr hT hy
  have hα : R.α = R.γ * r - R.γ := by linarith
  have hκ : R.κ = r - R.γ * r + R.γ := by linarith
  have hν : R.ν = r - R.γ * y := by rw [hy]; field_simp; ring
  obtain ⟨A, hAe⟩ : ∃ A, A = R.ν + R.δ := ⟨_, rfl⟩
  rw [← hAe] at hT hA
  have hTA : r + r * R.δ = T * A := by rw [hT]; field_simp
  have hδ : R.δ = A - r + R.γ * y := by linarith
  refine StoresV.of_form (r ^ 2 / (2 * A * (T - y) * (r * R.X)))
    (r * (r - 1 - y) / (A * (T - y) * (r * R.X)))
    (((r - 1 - y) ^ 2 / (A * (T - y)) + 1 / R.γ) / (2 * (r * R.X))) (fun z v => ?_) fun x z v => ?_
  · have e1 : r ^ 2 / (2 * A * (T - y) * (r * R.X)) * z ^ 2
        + r * (r - 1 - y) / (A * (T - y) * (r * R.X)) * (z * v)
        + ((r - 1 - y) ^ 2 / (A * (T - y)) + 1 / R.γ) / (2 * (r * R.X)) * v ^ 2
        = ((r * z + (r - 1 - y) * v) ^ 2 / (A * (T - y)) + v ^ 2 / R.γ) / (2 * (r * R.X)) := by
      field_simp; ring
    rw [e1]; positivity
  · refine le_of_sub_nonneg (le_of_eq ?_)
    unfold secondSupply
    rw [← hr, hα, hκ, hν]
    have hT' : T = (r + r * R.δ) / A := by rw [hTA]; field_simp
    have hne : T - y ≠ 0 := hq.ne'
    field_simp
    rw [hδ] at hTA ⊢
    linear_combination (v ^ 2 * (r - 1 - y) + r * v * z) * hTA

end SIRS.VaccinatedStages.Rates
