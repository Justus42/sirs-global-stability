module

public import SIRS.VaccinatedNetwork.City

@[expose] public section

/-!
# One city, fast vaccination

The inequality of `SIRS/VaccinatedNetwork/City.lean` for `ν > 1` in the units of that file, that is, for
vaccination that is faster than recovery. The storage function is simpler here: with `Q = z - z*` its
slope is `1 - z* / z` for `Q ≤ 0` and `δ² / (n R) * min Q 1` for `Q ≥ 0`.

* `z < z*`: the inequality of `SIRS/VaccinatedNetwork/Deficit.lean` with `c = 1`. The number `R` only
  occurs in the hypotheses there and may be replaced by `(1 + n) / ℓ` (`Fast.deficitData`).
* `z > z*`: this needs `δ ≤ 1`, `Λ ≤ 1` and an upper bound for `s = x / x*`. The bound `s ≤ 2 R - 1`
  suffices, that is `x ≤ 2 X - x*`, where `X > x*` is the value without infection.

`Units.HasStore` says that a city has a storage function with a positive loss outside the equilibrium. The
network only uses this property. It holds for slow vaccination under (e) (`Valid.hasStore`) and for fast
vaccination (`Fast.hasStore`).
-/

namespace SIRS.VaccinatedNetwork

open Real

namespace Units

/-- The loss of `SIRS/VaccinatedNetwork/City.lean` for an arbitrary slope `g` of the storage function. -/
noncomputable def lossW (U : Units) (g s e v z : ℝ) : ℝ :=
  hfun (1 / s) + (s - 1) / s * U.drift s z - g * U.dz s e v z + hfun (1 + U.θ * (e / v - 1))

/-- A storage function with weights `w₀`, `w₁`, `ρ` whose loss is positive at every state with
`x ≤ 2 X - x*` except the equilibrium. -/
def HasStore (U : Units) : Prop :=
  ∃ w₀ w₁ ρ m₁ : ℝ, 0 < w₀ ∧ 0 ≤ w₁ ∧ 0 < ρ ∧ 0 < m₁ ∧ m₁ ≤ U.zs ∧
    ∀ s e v z : ℝ, 0 < s → 0 < e → 0 < v → 0 < z → s ≤ 2 * U.R - 1 →
      U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (z - U.zs) →
      ¬(s = 1 ∧ e = 1 ∧ v = 1 ∧ z = U.zs) → 0 < U.lossW (slope w₀ w₁ ρ U.zs m₁ z) s e v z

/-- Slow vaccination under condition (e). -/
theorem Valid.hasStore {U : Units} (h : U.Valid) (hE : U.CondE) : U.HasStore := by
  have hw : 0 ≤ U.w₁ := by
    have := h.n_nonneg
    have := h.deficitData.c₀_le
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h.n_nonneg
  exact ⟨U.c₀, U.w₁, U.ρ, U.m₁, h.c₀_pos, hw, h.ρ_pos, h.m₁_pos, h.m₁_le,
    fun s e v z hs he hv hz _ hN hne => h.loss_pos hE hs he hv hz hN hne⟩

/-- What holds in these units if `κ ≤ γ`, vaccination is faster than recovery, and (d) holds. -/
structure Fast (U : Units) : Prop where
  δ_pos : 0 < U.δ
  δ_le : U.δ ≤ 1
  ν_gt : 1 < U.ν
  κ_nonneg : 0 ≤ U.κ
  κ_le : U.κ ≤ 1
  a_pos : 0 < U.a
  y_pos : 0 < U.y
  P_pos : 0 < U.P
  sum : U.a + U.y = 1
  flow : U.κ * U.a + U.γ * U.y = 1
  a_le : U.a ≤ U.θ
  θ_le : U.θ ≤ 1
  short : U.δ * (U.γ - 1) ≤ U.θ

/-- The two stages of infection for `z > z*`: the reserve `h (1 + θ (e / v - 1))` pays for the late
recoveries, up to a loss that is linear in `Θ`. -/
theorem stage_loss {θ a y e v k τ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 < a) (hy : 0 < y)
    (he : 0 < e) (hv : 0 < v) (hk : 0 ≤ k) (hτ : 0 ≤ τ) (hkτ : k ≤ τ * θ) :
    ∃ Θ η : ℝ, 0 ≤ Θ ∧ Θ ≤ 1 ∧ 0 ≤ η ∧ (Θ = 0 ∨ 0 < η) ∧
      Θ ^ 2 / 2 + η - τ * Θ * (a * e + y * v)
        ≤ hfun (1 + θ * (e / v - 1)) - k * (y * (v - e)) := by
  have hev := div_pos he hv
  rcases le_or_gt v e with hle | hlt
  · refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, Or.inl rfl, ?_⟩
    have k1 : 0 ≤ e / v - 1 := by rw [sub_nonneg, one_le_div hv]; exact hle
    have k2 : 0 ≤ hfun (1 + θ * (e / v - 1)) := hfun_nonneg (by positivity)
    have k3 : 0 ≤ k * (y * (e - v)) := mul_nonneg hk (mul_nonneg hy.le (by linarith))
    linarith
  · have k1 : e / v < 1 := (div_lt_one hv).2 hlt
    obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = θ * (1 - e / v) := ⟨_, rfl⟩
    have k2 : 0 < Θ := by rw [hΘ]; exact mul_pos hθ (by linarith)
    have k3 : Θ < 1 := by
      rw [hΘ]
      have := mul_le_mul_of_nonneg_right hθ1 (by linarith : 0 ≤ 1 - e / v)
      linarith
    have k4 := sq_lt_hfun (x := 1 - Θ) (by linarith) (by linarith)
    have k5 : 1 + θ * (e / v - 1) = 1 - Θ := by rw [hΘ]; ring
    rw [sub_sub_cancel] at k4
    refine ⟨Θ, hfun (1 - Θ) - Θ ^ 2 / 2, k2.le, k3.le, by linarith, Or.inr (by linarith), ?_⟩
    rw [k5]
    have k6 : k * (y * (v - e)) ≤ τ * Θ * (y * v) := by
      have e1 := mul_le_mul_of_nonneg_right hkτ
        (mul_nonneg hy.le (sub_nonneg.2 hlt.le) : 0 ≤ y * (v - e))
      have e2 : τ * θ * (y * (v - e)) = τ * Θ * (y * v) := by rw [hΘ]; field_simp
      rwa [e2] at e1
    have k7 : 0 ≤ τ * Θ * (a * e) := by positivity
    linarith

namespace Fast

variable {U : Units} (h : U.Fast)

include h

theorem ν_pos : 0 < U.ν := one_pos.trans h.ν_gt

theorem A_pos : 0 < U.ν + U.δ := add_pos h.ν_pos h.δ_pos

theorem R_pos : 0 < U.R := by have := h.P_pos; unfold R; linarith

theorem ℓ_pos : 0 < U.ℓ := by
  have := h.A_pos; have := h.P_pos; have := h.δ_pos
  unfold ℓ; positivity

theorem n_pos : 0 < U.n := mul_pos h.ν_pos h.ℓ_pos

theorem zs_pos : 0 < U.zs := div_pos (by linarith [h.n_pos]) h.δ_pos

theorem one_le_γ : 1 ≤ U.γ := by
  have h1 := mul_le_mul_of_nonneg_right h.κ_le h.a_pos.le
  have h2 : 1 * U.y ≤ U.γ * U.y := by linarith [h.flow, h.sum]
  exact le_of_mul_le_mul_right h2 h.y_pos

theorem θ_pos : 0 < U.θ := h.a_pos.trans_le h.a_le

/-! ### Fewer immune people than at the equilibrium -/

theorem deficitData : DeficitData U.δ U.n U.ℓ ((1 + U.n) / U.ℓ) 1 where
  δ_pos := h.δ_pos
  n_nonneg := h.n_pos.le
  ℓ_pos := h.ℓ_pos
  R_pos := div_pos (by linarith [h.n_pos]) h.ℓ_pos
  c₀_pos := one_pos
  c₀_le := le_rfl
  c₀_eq := by have := h.ℓ_pos.ne'; field_simp
  gap_le := by
    have := h.δ_pos; have := h.n_pos; have := h.ℓ_pos
    rw [sub_self]; positivity
  c₀_le' := by
    have h1 := h.n_pos
    have h2 := h.ℓ_pos.ne'
    have h3 : (1 + U.n) / ((1 + U.n) / U.ℓ) = U.ℓ := by field_simp
    have h4 := mul_le_mul_of_nonneg_right h.ν_gt.le h.ℓ_pos.le
    rw [h3]
    have : U.n = U.ν * U.ℓ := rfl
    linarith

omit h in
theorem slope_left {ρ z : ℝ} (hzs : z ≤ U.zs) :
    slope 1 0 ρ U.zs U.zs z = 1 - U.zs / z := by
  unfold slope
  rw [min_eq_left hzs, max_eq_right (sub_nonpos.2 hzs), min_eq_left zero_le_one]
  ring

omit h in
theorem slope_right {ρ z zs : ℝ} (h0 : 0 < zs) (hzs : zs ≤ z) :
    slope 1 0 ρ zs zs z = ρ * min (z - zs) 1 := by
  unfold slope
  rw [min_eq_right hzs, div_self h0.ne', max_eq_left (sub_nonneg.2 hzs)]
  ring

theorem loss_pos_left {ρ s e v z : ℝ} (hs : 0 < s) (he : 0 < e) (hv : 0 < v) (hz : 0 < z)
    (hzs : z < U.zs) (hN : U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (z - U.zs)) :
    0 < U.lossW (slope 1 0 ρ U.zs U.zs z) s e v z := by
  have hz0 := h.zs_pos
  have hδ := h.δ_pos
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - z / U.zs := ⟨_, rfl⟩
  have hzq : z = U.zs * (1 - q) := by rw [hq]; field_simp; ring
  have hq0 : 0 < q := by rw [hq, sub_pos, div_lt_one hz0]; exact hzs
  have hq1 : q < 1 := by rw [hq]; linarith [div_pos hz hz0]
  have hζ : 0 < 1 - q := by linarith
  have hδz : U.δ * U.zs = 1 + U.n := by unfold zs; field_simp
  have hN' : U.a * e + U.y * v = 1 - U.ℓ * (s - 1) + (1 + U.n) * q / U.δ := by
    rw [hN, hzq, ← hδz]; field_simp; ring
  have hNpos : 0 < U.a * e + U.y * v := by
    have := h.a_pos; have := h.y_pos; positivity
  have hD : U.drift s z = U.n * (s - 1) + (1 + U.n) * q := by
    unfold drift
    rw [hzq, ← hδz]; ring
  have h1 := h.deficitData.deficit_pos hq0 hq1 hs (hN' ▸ hNpos)
  have hc : coeff U.n 1 q = 1 := by unfold coeff; split_ifs <;> simp
  obtain ⟨β, hβ⟩ : ∃ β, β = q / (1 - q) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have h2 := log_le_recovery h.κ_nonneg h.κ_le h.a_pos h.y_pos h.sum h.flow h.a_le h.θ_le he hv hβ0
  rw [hc, ← hN'] at h1
  unfold deficit at h1
  rw [one_mul, ← hβ] at h1
  have hg : 1 - U.zs / z = -β := by rw [hzq, hβ]; field_simp; ring
  unfold lossW dz
  rw [slope_left hzs.le, hg, hD]
  have h3 : hfun (1 / s) = -((s - 1) / s) + log s := by
    unfold hfun; rw [one_div, log_inv]; field_simp; ring
  rw [h3]
  linarith

/-! ### More immune people than at the equilibrium -/

theorem loss_pos_right {s e v z : ℝ} (hs : 0 < s) (he : 0 < e) (hv : 0 < v)
    (hzs : U.zs < z) (hsR : s ≤ 2 * U.R - 1)
    (hN : U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (z - U.zs)) :
    0 < U.lossW (slope 1 0 (U.δ ^ 2 / (U.n * U.R)) U.zs U.zs z) s e v z := by
  have hδ := h.δ_pos
  have hδ1 := h.δ_le
  have hR := h.R_pos
  have hP := h.P_pos
  have hA := h.A_pos
  have hℓ := h.ℓ_pos
  have hn := h.n_pos
  have hν := h.ν_pos
  have hν1 := h.ν_gt
  have hθ := h.θ_pos
  have ha := h.a_pos
  have hy := h.y_pos
  have hγ := h.one_le_γ
  have h1δ : 0 < 1 + U.δ := by linarith
  rw [slope_right h.zs_pos hzs.le]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = z - U.zs := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = min Q 1 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact lt_min hQ0 one_pos
  have hpQ : p ≤ Q := by rw [hp]; exact min_le_left _ _
  rw [← hQ] at hN
  -- the constants
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (U.n * U.R) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hρ : U.δ ^ 2 / (U.n * U.R) = t * U.δ ^ 2 := by rw [ht]; ring
  have hPR : U.P / U.R = 1 - 1 / U.R := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hR.ne']; unfold R; ring
  have ht1 : t * (1 + U.δ) = (1 + U.δ / U.ν) * (U.P / U.R) := by
    rw [ht]; unfold n ℓ; field_simp
  have hPR0 : 0 < U.P / U.R := by positivity
  have hPR1 : U.P / U.R < 1 := by rw [hPR]; have := one_div_pos.2 hR; linarith
  have ht2 : U.P / U.R ≤ t * (1 + U.δ) := by
    rw [ht1]
    have : 0 ≤ U.δ / U.ν * (U.P / U.R) := by positivity
    linarith
  have ht3 : t ≤ 1 := by
    have k1 : U.δ / U.ν ≤ U.δ := div_le_self hδ.le hν1.le
    have k2 : (1 + U.δ / U.ν) * (U.P / U.R) ≤ (1 + U.δ) * 1 :=
      mul_le_mul (by linarith) hPR1.le hPR0.le h1δ.le
    rw [← ht1] at k2
    exact le_of_mul_le_mul_right (by linarith : t * (1 + U.δ) ≤ 1 * (1 + U.δ)) h1δ
  have ht4 : t * U.n = 1 / U.R := by rw [ht]; field_simp
  have ht5 : t * U.ℓ ≤ 1 := by
    have k1 : t * U.ℓ ≤ t * U.n := mul_le_mul_of_nonneg_left
      (by have := mul_le_mul_of_nonneg_right hν1.le hℓ.le; unfold n; linarith) ht0.le
    rw [ht4] at k1
    linarith
  rw [hρ, ← hQ, ← hp]
  -- the two stages
  obtain ⟨Θ, η, hΘ0, hΘ1, hη, hηΘ, hstage⟩ := stage_loss (k := t * U.δ ^ 2 * p * (U.γ - 1))
    (τ := t * U.δ * p) hθ h.θ_le ha hy he hv
    (mul_nonneg (by positivity) (by linarith)) (by positivity) (by
      have := mul_le_mul_of_nonneg_left h.short (by positivity : 0 ≤ t * U.δ * p)
      linarith)
  have hdz : U.dz s e v z = (U.ν - 1) * U.ℓ * (s - 1) - (1 + U.δ) * Q
      + (U.γ - 1) * (U.y * (v - e)) := by
    have k1 : U.κ * U.a * e + U.γ * U.y * v
        = (U.a * e + U.y * v) + (U.γ - 1) * U.y * (v - e) := by
      linear_combination e * h.flow - e * h.sum
    unfold dz drift
    rw [k1, hN, ← hQ]
    unfold n
    ring
  have hloss : U.lossW (t * U.δ ^ 2 * p) s e v z = hfun (1 / s)
      + (s - 1) / s * (U.n * (s - 1) - U.δ * Q) - t * U.δ ^ 2 * p * ((U.ν - 1) * U.ℓ * (s - 1))
      + t * U.δ ^ 2 * (1 + U.δ) * (p * Q)
      + (hfun (1 + U.θ * (e / v - 1))
        - t * U.δ ^ 2 * p * (U.γ - 1) * (U.y * (v - e))) := by
    unfold lossW
    rw [hdz]
    unfold drift
    rw [← hQ]
    ring
  rw [hloss]
  obtain ⟨G, hG⟩ : ∃ G, G = t * U.δ ^ 2 * (1 + U.δ) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  have htG : (t * U.δ) ^ 2 ≤ G := by
    rw [hG]
    have k1 := mul_le_mul_of_nonneg_left (by linarith : t ≤ 1 + U.δ)
      (by positivity : 0 ≤ t * U.δ ^ 2)
    linarith
  -- the loss of the two stages for `N ≤ 1`
  have hΘp := VaccinatedStages.quad_nonneg (a := 1 / 2) (b := -(t * U.δ)) (c := G / 2)
    (by norm_num) (by rw [neg_sq]; linarith) Θ p
  rw [hN] at hstage
  rw [← hG]
  have hGpQ : G * (p * p) ≤ G * (p * Q) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpQ hp0.le) hG0.le
  have hpos : Θ = 0 → 0 < G / 2 * p ^ 2 := fun _ => by positivity
  rcases le_or_gt s 1 with hs1 | hs1
  · -- fewer susceptible people than at the equilibrium
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - s := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by linarith
    have hinv : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    have k1 := hfun_nonneg (one_div_pos.2 hs)
    have k2 : U.δ * (w * p) ≤ (s - 1) / s * (U.n * (s - 1) - U.δ * Q) := by
      have e1 : (s - 1) / s * (U.n * (s - 1) - U.δ * Q)
          = (U.n * w ^ 2 + U.δ * (w * Q)) * (1 / s) := by rw [hw]; field_simp; ring
      have e2 : U.δ * (w * p) ≤ U.δ * (w * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpQ hw0) hδ.le
      have e3 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ U.n * w ^ 2 + U.δ * (w * Q))
      have e4 : 0 ≤ U.n * w ^ 2 := by positivity
      rw [e1]
      linarith
    have k3 : t * U.δ ^ 2 * p * ((U.ν - 1) * U.ℓ * (s - 1)) ≤ 0 := by
      have : 0 ≤ t * U.δ ^ 2 * p * ((U.ν - 1) * U.ℓ * w) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith) hℓ.le) hw0)
      rw [hw] at this
      linarith
    have k4 : t * U.δ * p * Θ * (1 - U.ℓ * (s - 1) - Q)
        ≤ t * U.δ * (Θ * p) + U.δ * (w * p) := by
      have e1 : t * U.δ * p * Θ * (1 - U.ℓ * (s - 1) - Q)
          = t * U.δ * (Θ * p) + t * U.ℓ * Θ * (U.δ * (w * p)) - t * U.δ * p * Θ * Q := by
        rw [hw]; ring
      have e2 : t * U.ℓ * Θ ≤ 1 := (mul_le_mul ht5 hΘ1 hΘ0 zero_le_one).trans (one_mul 1).le
      have e3 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ U.δ * (w * p))
      have e4 : 0 ≤ t * U.δ * p * Θ * Q := by positivity
      linarith
    have k5 : 0 < G / 2 * p ^ 2 := by positivity
    linarith
  · -- more susceptible people than at the equilibrium
    have hNpos : 0 < U.a * e + U.y * v := by positivity
    rw [hN] at hNpos
    have hℓs : 0 < U.ℓ * (s - 1) := mul_pos hℓ (by linarith)
    have hpQ' : p = Q := by rw [hp]; exact min_eq_left (by linarith)
    obtain ⟨u, hu⟩ : ∃ u, u = s - 1 := ⟨_, rfl⟩
    have hu0 : 0 < u := by linarith
    have k1 : (u / s) ^ 2 / 2 ≤ hfun (1 / s) := by
      have e1 := sq_le_hfun (x := 1 / s) (by positivity) ((div_le_one hs).2 hs1.le)
      have e2 : 1 - 1 / s = u / s := by rw [hu]; field_simp
      rwa [e2] at e1
    -- the mixed term
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = s / U.R := ⟨_, rfl⟩
    have hσ0 : 0 < σ := by rw [hσ]; positivity
    have k2 : (σ - 1) ^ 2 ≤ U.P / U.R := by
      have e1 : σ - 1 ≤ U.P / U.R := by
        have : s / U.R ≤ (2 * U.R - 1) / U.R := div_le_div_of_nonneg_right hsR hR.le
        have e2 : (2 * U.R - 1) / U.R = 2 - 1 / U.R := by field_simp
        rw [hσ]; linarith
      have e3 : -(U.P / U.R) ≤ σ - 1 := by
        have : 1 / U.R ≤ s / U.R := div_le_div_of_nonneg_right hs1.le hR.le
        rw [hσ]; linarith
      have e4 := mul_nonneg (sub_nonneg.2 e1) (by linarith : 0 ≤ σ - 1 + U.P / U.R)
      have e5 := mul_le_mul_of_nonneg_right hPR1.le hPR0.le
      linarith
    have k3 : (1 + U.δ * σ) ^ 2 ≤ (1 + 2 * (U.n * s)) * (t * (1 + U.δ)) := by
      have e1 : (1 + 2 * (U.n * s)) * (t * (1 + U.δ)) = t * (1 + U.δ) + 2 * σ * (1 + U.δ) := by
        have : U.n * s * t = σ := by rw [hσ, mul_right_comm, mul_comm U.n, ht4]; ring
        linear_combination 2 * (1 + U.δ) * this
      have e2 : (U.δ * σ) ^ 2 ≤ σ ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have := mul_le_mul_of_nonneg_right hδ1 hσ0.le
        linarith
      rw [e1]
      linarith
    have k4 : 0 ≤ (1 / 2 + U.n * s) * (u / s) ^ 2 + -(U.δ * (1 + U.δ * σ)) * (u / s * Q)
        + G / 2 * Q ^ 2 := by
      refine VaccinatedStages.quad_nonneg (by positivity) ?_ _ _
      have := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ U.δ ^ 2)
      rw [neg_sq, hG]
      linarith
    have k5 : (s - 1) / s * (U.n * (s - 1) - U.δ * Q)
        = U.n * s * (u / s) ^ 2 - U.δ * (u / s * Q) := by rw [← hu]; field_simp
    have k6 : t * U.δ ^ 2 * p * ((U.ν - 1) * U.ℓ * (s - 1)) ≤ U.δ * (U.δ * σ) * (u / s * Q) := by
      have e1 : U.δ * (U.δ * σ) * (u / s * Q) = U.δ ^ 2 * (1 / U.R) * (u * Q) := by
        rw [hσ]; field_simp
      have e2 : t * ((U.ν - 1) * U.ℓ) ≤ 1 / U.R := by
        rw [← ht4]
        refine mul_le_mul_of_nonneg_left ?_ ht0.le
        unfold n; linarith
      have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ U.δ ^ 2 * (u * Q))
      rw [e1, hpQ', ← hu]
      linarith
    have k7 : t * U.δ * p * Θ * (1 - U.ℓ * (s - 1) - Q) ≤ t * U.δ * (Θ * p) := by
      have := mul_nonneg (by positivity : 0 ≤ t * U.δ * p * Θ)
        (by linarith : 0 ≤ U.ℓ * (s - 1) + Q)
      linarith
    rw [k5]
    rw [hpQ'] at k6 k7 hΘp hstage hpos ⊢
    rcases hηΘ with h0 | h0
    · have := hpos h0
      rw [h0] at hstage k7
      linarith
    · linarith

/-! ### The result -/

theorem hasStore : U.HasStore := by
  have hz := h.zs_pos
  have hn := h.n_pos
  have hR := h.R_pos
  have hδ := h.δ_pos
  refine ⟨1, 0, U.δ ^ 2 / (U.n * U.R), U.zs, one_pos, le_rfl, by positivity, hz, le_rfl,
    fun s e v z hs he hv hz' hsR hN hne => ?_⟩
  rcases lt_trichotomy z U.zs with h1 | h1 | h1
  · exact h.loss_pos_left hs he hv hz' h1 hN
  · have hg : slope 1 0 (U.δ ^ 2 / (U.n * U.R)) U.zs U.zs z = 0 := by
      rw [slope_right hz h1.ge, h1, sub_self, min_eq_left zero_le_one, mul_zero]
    have hd : U.drift s z = U.n * (s - 1) := by unfold drift; rw [h1]; ring
    have hθ := h.θ_pos
    have hev := div_pos he hv
    have k0 : 0 < 1 + U.θ * (e / v - 1) := by nlinarith [h.θ_le]
    have k1 := hfun_nonneg (one_div_pos.2 hs)
    have k2 := hfun_nonneg k0
    have k3 : 0 ≤ (s - 1) / s * (U.n * (s - 1)) := by
      have : (s - 1) / s * (U.n * (s - 1)) = U.n * (s - 1) ^ 2 / s := by ring
      rw [this]
      exact div_nonneg (mul_nonneg hn.le (sq_nonneg _)) hs.le
    unfold lossW
    rw [hg, hd, zero_mul, sub_zero]
    by_cases hs1 : s = 1
    · have hev1 : e / v ≠ 1 := fun h2 => by
        rw [div_eq_one_iff_eq hv.ne'] at h2
        rw [hs1, h1, h2] at hN
        have : v = 1 := by linear_combination hN - v * h.sum
        exact hne ⟨hs1, h2.trans this, this, h1⟩
      have k4 := hfun_pos k0 fun h2 => (mul_ne_zero hθ.ne' (sub_ne_zero.2 hev1)) (by linarith)
      linarith
    · have k4 := hfun_pos (one_div_pos.2 hs) fun h2 => hs1 (by
        rw [div_eq_one_iff_eq hs.ne'] at h2; exact h2.symm)
      linarith
  · exact h.loss_pos_right hs he hv h1 hsR hN

end Fast

end Units

end SIRS.VaccinatedNetwork
