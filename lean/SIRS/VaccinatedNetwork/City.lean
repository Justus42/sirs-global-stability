module

public import SIRS.VaccinatedNetwork.Deficit
public import SIRS.VaccinatedNetwork.Storage
public import SIRS.VaccinatedStages.Storage

@[expose] public section

/-!
# The inequality for one city, vaccination not faster than the mean recovery

`Units.Valid.loss_pos` is inequality (1) of `verallgemeinerung/impfung-netz-langsam/SATZ.md` for `ν ≤ 1`,
under condition (e) there, for the storage function of `SIRS/VaccinatedNetwork/Storage.lean`, which has a
continuous derivative.

Units: the mean duration of an infection is `1`, and `a* + y* = 1`. Death rates are included in `κ`, `γ`
and `ν`. The variable `z` is `(ν + δ) X / δ - x - a - y`, which is the number of immune people up to a
constant.
-/

namespace SIRS.VaccinatedNetwork

open Real

/-! ### Logarithms -/

/-- `h x ≥ (1 - x)² / 2` for `x ≤ 1`, strict for `x < 1`. -/
theorem sq_lt_hfun {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : (1 - x) ^ 2 / 2 < hfun x := by
  have h1 : |1 - x| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h2 := hasSum_pow_div_log_of_abs_lt_one h1
  have h3 := h2.summable.sum_le_tsum (Finset.range 3) fun i _ => by
    have : 0 ≤ 1 - x := by linarith
    positivity
  rw [h2.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
  norm_num at h3
  have h4 : 0 < (1 - x) ^ 3 := pow_pos (by linarith) 3
  unfold hfun
  linarith

theorem sq_le_hfun {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : (1 - x) ^ 2 / 2 ≤ hfun x := by
  rcases hx1.eq_or_lt with rfl | h
  · simp [hfun]
  · exact (sq_lt_hfun hx0 h).le

/-- `h (1 / s) ≥ (1 - s)² / 2` for `s ≤ 1`. -/
theorem sq_le_hfun_inv {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : (1 - s) ^ 2 / 2 ≤ hfun (1 / s) := by
  have h1 := Unified.Unordered.hfun_le_of_le hs0 hs1
  have h2 : (1 - s) ^ 2 / 2 ≤ (s - 1) ^ 2 / (2 * s) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [sq_nonneg (s - 1)]
  have h3 : hfun (1 / s) = (s - 1) ^ 2 / s - hfun s := by
    unfold hfun
    rw [one_div, log_inv]
    field_simp
    ring
  have h4 : (s - 1) ^ 2 / s = 2 * ((s - 1) ^ 2 / (2 * s)) := by field_simp
  rw [h3]
  linarith

theorem hfun_mono {p r : ℝ} (hp : 1 ≤ p) (h : p ≤ r) : hfun p ≤ hfun r := by
  have h1 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < r) (by linarith : 0 < p))
  rw [log_div (by linarith) (by linarith)] at h1
  have h2 : r / p - 1 ≤ r - p := by
    rw [div_sub_one (by linarith)]
    exact div_le_self (by linarith) hp
  unfold hfun
  linarith

/-- **The two stages of infection** (Lemma 2 of the plain-text proof): recoveries, and the reserve that
the distribution over the stages gives. Here `N = a e + y v`. -/
theorem log_le_recovery {κ γ a y θ e v β : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) (ha : 0 < a) (hy : 0 < y)
    (hsum : a + y = 1) (hflow : κ * a + γ * y = 1) (hθ : a ≤ θ) (hθ1 : θ ≤ 1) (he : 0 < e)
    (hv : 0 < v) (hβ : 0 ≤ β) : log (1 + β * (a * e + y * v))
      ≤ β * (κ * a * e + γ * y * v) + hfun (1 + θ * (e / v - 1)) := by
  have hN : 0 < a * e + y * v := by positivity
  have hf : κ * a * e + γ * y * v = (a * e + y * v) - (1 - κ) * a * (e - v) := by
    linear_combination v * hflow - v * hsum
  have hX : 0 < 1 + β * (a * e + y * v) := by positivity
  rcases le_total e v with h | h
  · have h1 := log_le_sub_one_of_pos hX
    have h2 : 0 ≤ β * ((1 - κ) * a * (v - e)) :=
      mul_nonneg hβ (mul_nonneg (mul_nonneg (by linarith) ha.le) (by linarith))
    have h3 : 0 ≤ hfun (1 + θ * (e / v - 1)) := by
      refine hfun_nonneg ?_
      have := div_pos he hv
      nlinarith
    rw [hf]
    linarith
  · have h1 : 1 ≤ e / v := (one_le_div hv).2 h
    obtain ⟨r, hr⟩ : ∃ r, r = (a * e + y * v) / v := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; positivity
    have hra : r = 1 + a * (e / v - 1) := by
      rw [hr]; field_simp; linear_combination v * hsum
    have hr1 : 1 ≤ r := by rw [hra]; nlinarith
    have h2 : hfun r ≤ hfun (1 + θ * (e / v - 1)) := by
      refine hfun_mono hr1 ?_
      rw [hra]
      have := mul_le_mul_of_nonneg_right hθ (by linarith : 0 ≤ e / v - 1)
      linarith
    have h3 : v ≤ κ * a * e + γ * y * v := by
      have k1 := mul_nonneg (mul_nonneg hκ0 ha.le) (sub_nonneg.2 h)
      have k2 : a * e + y * v = v + a * (e - v) := by linear_combination v * hsum
      rw [hf]
      linarith
    have hNv : a * e + y * v = r * v := by rw [hr]; field_simp
    have h4 := log_le_sub_one_of_pos (div_pos hX hr0)
    rw [log_div hX.ne' hr0.ne'] at h4
    have h5 : (1 + β * (a * e + y * v)) / r = 1 / r + β * v := by rw [hNv]; field_simp
    rw [h5] at h4
    have h6 := mul_le_mul_of_nonneg_left h3 hβ
    -- `2 log r ≤ r - 1 / r`
    have h7 : 2 * log r ≤ r - 1 / r := by
      have := Unified.Unordered.hfun_le_of_le (inv_pos.2 hr0) (inv_le_one_of_one_le₀ hr1)
      unfold hfun at this
      rw [log_inv] at this
      have e1 : (r⁻¹ - 1) ^ 2 / (2 * r⁻¹) = (r - 2 + 1 / r) / 2 := by field_simp; ring
      rw [e1, ← one_div] at this
      linarith
    unfold hfun at h2 ⊢
    linarith

/-! ### The rates of a city -/

/-- The rates of a city in the units of this file, and the numbers `a*`, `y*`, `P = X / x* - 1`. -/
structure Units where
  δ : ℝ
  ν : ℝ
  κ : ℝ
  γ : ℝ
  a : ℝ
  y : ℝ
  P : ℝ
  θ : ℝ

namespace Units

/-- What holds in these units if `κ ≤ γ` in the model. Later `θ = min 1 (γ / (α + κ))`. -/
structure Valid (U : Units) : Prop where
  δ_pos : 0 < U.δ
  ν_nonneg : 0 ≤ U.ν
  ν_le : U.ν ≤ 1
  κ_nonneg : 0 ≤ U.κ
  κ_le : U.κ ≤ 1
  a_pos : 0 < U.a
  y_pos : 0 < U.y
  P_pos : 0 < U.P
  sum : U.a + U.y = 1
  flow : U.κ * U.a + U.γ * U.y = 1
  a_le : U.a ≤ U.θ
  θ_le : U.θ ≤ 1

noncomputable section

variable (U : Units)

/-- `X / x*` -/
def R : ℝ := 1 + U.P

/-- `x*` -/
def ℓ : ℝ := (1 + U.δ) / ((U.ν + U.δ) * U.P)

/-- `ν x*` -/
def n : ℝ := U.ν * U.ℓ

/-- `z*` -/
def zs : ℝ := (1 + U.n) / U.δ

/-- The slope of the storage function just below `z*`, as a multiple of `1 - z* / z`. -/
def c₀ : ℝ := ((U.ν + U.δ) * U.P / (1 + U.δ) + U.ν) / U.R

/-- The slope just above `z*`. -/
def ρ : ℝ := U.δ ^ 2 * U.P / ((1 + U.δ) * U.R)

/-- The number `Λ` of the plain-text proof; `Λ ≤ 1` is condition (d) for `ν ≤ 1`. -/
def Λ : ℝ := U.δ * (U.γ - 1) / U.θ

/-- The number `B`. -/
def B : ℝ := (1 + U.n) * U.P / U.R

/-- The number `Ξ`. -/
def Ξ : ℝ := U.Λ ^ 2 * U.P / ((1 + U.δ) ^ 2 * U.R)

/-- **Condition (e)** in these units. -/
def CondE : Prop :=
  U.Ξ ≤ 2 - U.B ∧
    U.Λ * U.δ / ((U.ν + U.δ) * U.R) ≤ U.δ * U.B + √((1 + 2 * U.n) * (1 - U.Ξ / 2))

/-- The second weight of the storage function. -/
def w₁ : ℝ := (1 - U.c₀) * (1 + U.n) / U.n

/-- Where the second term of the storage function starts; without vaccination there is none. -/
def m₁ : ℝ := if U.n = 0 then U.zs else U.n / U.δ

/-- The slope of the storage function of the city. -/
def g (z : ℝ) : ℝ := slope U.c₀ U.w₁ U.ρ U.zs U.m₁ z

/-- The drift `1 - (x' + J)`. -/
def drift (s z : ℝ) : ℝ := U.n * (s - 1) - U.δ * (z - U.zs)

/-- The right-hand side of the equation for `z`; `e = a / a*`, `v = y / y*`. -/
def dz (s e v z : ℝ) : ℝ := U.κ * U.a * e + U.γ * U.y * v - 1 + U.drift s z

/-- What is left in city `i` of `-V'`, divided by the new infections at the equilibrium. -/
def loss (s e v z : ℝ) : ℝ :=
  hfun (1 / s) + (s - 1) / s * U.drift s z - U.g z * U.dz s e v z + hfun (1 + U.θ * (e / v - 1))

end

namespace Valid

variable {U : Units} (h : U.Valid)

include h

theorem R_pos : 0 < U.R := by have := h.P_pos; unfold R; linarith

theorem A_pos : 0 < U.ν + U.δ := add_pos_of_nonneg_of_pos h.ν_nonneg h.δ_pos

theorem ℓ_pos : 0 < U.ℓ := by
  have := h.A_pos; have := h.P_pos; have := h.δ_pos
  unfold ℓ; positivity

theorem n_nonneg : 0 ≤ U.n := mul_nonneg h.ν_nonneg h.ℓ_pos.le

theorem zs_pos : 0 < U.zs := div_pos (by linarith [h.n_nonneg]) h.δ_pos

theorem c₀_mul : U.c₀ * U.ℓ * U.R = 1 + U.n := by
  have := h.A_pos.ne'; have := h.P_pos.ne'; have := h.R_pos.ne'
  have : 1 + U.δ ≠ 0 := by linarith [h.δ_pos]
  unfold c₀ n ℓ
  field_simp

theorem c₀_pos : 0 < U.c₀ := by
  have := h.A_pos; have := h.P_pos; have := h.R_pos; have := h.δ_pos; have := h.ν_nonneg
  unfold c₀; positivity

/-- `1 - c₀ = (1 - ν) k` with `k = (1 + P / (1 + δ)) / R` -/
theorem one_sub_c₀ : 1 - U.c₀ = (1 - U.ν) * ((1 + U.P / (1 + U.δ)) / U.R) := by
  have hR := h.R_pos.ne'
  have : 1 + U.δ ≠ 0 := by linarith [h.δ_pos]
  unfold c₀
  field_simp
  unfold R
  ring

theorem k_eq : U.c₀ / U.δ + 1 / U.R = (1 + U.ν / U.δ) * ((1 + U.P / (1 + U.δ)) / U.R) := by
  have hR := h.R_pos.ne'
  have := h.δ_pos.ne'
  have : 1 + U.δ ≠ 0 := by linarith [h.δ_pos]
  unfold c₀
  field_simp
  ring

theorem k_pos : 0 < (1 + U.P / (1 + U.δ)) / U.R := by
  have := h.P_pos; have := h.R_pos; have := h.δ_pos
  positivity

theorem deficitData : DeficitData U.δ U.n U.ℓ U.R U.c₀ where
  δ_pos := h.δ_pos
  n_nonneg := h.n_nonneg
  ℓ_pos := h.ℓ_pos
  R_pos := h.R_pos
  c₀_pos := h.c₀_pos
  c₀_le := by
    have := mul_nonneg (sub_nonneg.2 h.ν_le) h.k_pos.le
    rw [← h.one_sub_c₀] at this
    linarith
  c₀_eq := h.c₀_mul
  gap_le := by
    rw [h.one_sub_c₀, h.k_eq]
    have : 0 ≤ U.ν / U.δ := div_nonneg h.ν_nonneg h.δ_pos.le
    exact mul_le_mul_of_nonneg_right (by linarith [h.ν_nonneg]) h.k_pos.le
  c₀_le' := by
    have hR := h.R_pos
    have hP := h.P_pos
    have k1 : (U.ν + U.δ) / (1 + U.δ) ≤ 1 := by
      rw [div_le_one (by linarith [h.δ_pos])]; linarith [h.ν_le]
    have k2 : U.c₀ = (1 + U.n) * ((U.ν + U.δ) / (1 + U.δ)) * (U.P / U.R) := by
      have k3 := h.c₀_mul
      have k4 : U.ℓ * ((U.ν + U.δ) / (1 + U.δ)) * U.P = 1 := by
        have := h.A_pos.ne'; have := hP.ne'
        have : 1 + U.δ ≠ 0 := by linarith [h.δ_pos]
        unfold ℓ; field_simp
      rw [← k3]
      field_simp
      linear_combination -U.c₀ * k4
    have k3 : U.P / U.R = 1 - 1 / U.R := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hR.ne']; unfold R; ring
    have k4 := mul_le_mul_of_nonneg_left k1
      (mul_nonneg (by linarith [h.n_nonneg] : 0 ≤ 1 + U.n) (div_pos hP hR).le)
    have k5 : (1 + U.n) / U.R = (1 + U.n) * (1 / U.R) := by ring
    rw [k2, k5]
    rw [k3] at k4 ⊢
    linarith

/-! ### Fewer immune people than at the equilibrium -/

theorem m₁_pos : 0 < U.m₁ := by
  unfold m₁
  split_ifs with h0
  · exact h.zs_pos
  · exact div_pos (h.n_nonneg.lt_of_ne' h0) h.δ_pos

theorem m₁_le : U.m₁ ≤ U.zs := by
  unfold m₁
  split_ifs with h0
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (by linarith) h.δ_pos.le

/-- For `z = z* (1 - q)` the slope is the one of `SIRS/VaccinatedNetwork/Deficit.lean`. -/
theorem g_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    U.g (U.zs * (1 - q)) = -(coeff U.n U.c₀ q * q / (1 - q)) := by
  have hz := h.zs_pos
  have hζ : 0 < 1 - q := by linarith
  have hδ := h.δ_pos
  have k1 : U.zs * (1 - q) ≤ U.zs := by nlinarith
  have k2 : max (U.zs * (1 - q) - U.zs) 0 = 0 := max_eq_right (by linarith)
  have k3 : 1 - U.zs / (U.zs * (1 - q)) = -(q / (1 - q)) := by field_simp; ring
  unfold g slope
  rw [min_eq_left k1, k2, min_eq_left zero_le_one, mul_zero, add_zero, k3]
  rcases h.n_nonneg.eq_or_lt with hn | hn
  · have e1 : U.w₁ = 0 := by unfold w₁; rw [← hn, div_zero]
    have e2 : coeff U.n U.c₀ q = U.c₀ := by
      unfold coeff; rw [← hn, ite_eq_left (by linarith)]
    rw [e1, e2]; ring
  · have e1 : U.m₁ = U.n / U.δ := by unfold m₁; rw [ite_eq_right hn.ne']
    have e2 : U.zs = (1 + U.n) / U.δ := rfl
    unfold coeff
    rw [e1]
    split_ifs with hb
    · have : U.n / U.δ ≤ U.zs * (1 - q) := by
        rw [e2, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      rw [min_eq_right this, div_self (div_pos hn hδ).ne']
      ring
    · have : U.zs * (1 - q) ≤ U.n / U.δ := by
        rw [e2, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      rw [min_eq_left this, e2]
      unfold w₁
      have : 1 + U.n ≠ 0 := by linarith
      field_simp
      ring

theorem loss_pos_left {s e v z : ℝ} (hs : 0 < s) (he : 0 < e) (hv : 0 < v) (hz : 0 < z)
    (hzs : z < U.zs) (hN : U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (z - U.zs)) :
    0 < U.loss s e v z := by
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
  have hc : 0 ≤ coeff U.n U.c₀ q := by
    have k0 := h.c₀_pos
    have k1 := h.deficitData.c₀_le
    unfold coeff
    split_ifs with hb
    · exact k0.le
    · have hn : 0 < U.n := by nlinarith [h.n_nonneg]
      have k2 : (1 - q) / (U.n * q) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have k3 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 1 - U.c₀)
      rw [mul_div_assoc]
      linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = coeff U.n U.c₀ q * q / (1 - q) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have h2 := log_le_recovery h.κ_nonneg h.κ_le h.a_pos h.y_pos h.sum h.flow h.a_le h.θ_le he hv hβ0
  rw [← hN'] at h1
  unfold deficit at h1
  rw [← hβ] at h1
  unfold loss dz
  rw [hzq, h.g_left hq0 hq1, ← hβ, ← hzq, hD]
  have h3 : hfun (1 / s) = -((s - 1) / s) + log s := by
    unfold hfun; rw [one_div, log_inv]; field_simp; ring
  rw [h3]
  linarith

/-! ### More immune people than at the equilibrium -/

theorem g_right {z : ℝ} (hz : U.zs ≤ z) : U.g z = U.ρ * min (z - U.zs) 1 := by
  unfold g slope
  rw [min_eq_right hz, min_eq_right (h.m₁_le.trans hz), div_self h.zs_pos.ne',
    div_self h.m₁_pos.ne', max_eq_left (sub_nonneg.2 hz)]
  ring

theorem ρ_pos : 0 < U.ρ := by
  have := h.δ_pos; have := h.P_pos; have := h.R_pos
  unfold ρ; positivity

theorem one_le_γ : 1 ≤ U.γ := by
  have h1 := mul_le_mul_of_nonneg_right h.κ_le h.a_pos.le
  have h2 : 1 * U.y ≤ U.γ * U.y := by linarith [h.flow, h.sum]
  exact le_of_mul_le_mul_right h2 h.y_pos

theorem θ_pos : 0 < U.θ := h.a_pos.trans_le h.a_le

theorem Λ_nonneg : 0 ≤ U.Λ :=
  div_nonneg (mul_nonneg h.δ_pos.le (by linarith [h.one_le_γ])) h.θ_pos.le

theorem B_eq : U.B = 1 - (1 - U.ν) * U.δ / ((U.ν + U.δ) * U.R) := by
  have := h.A_pos.ne'; have := h.P_pos.ne'; have := h.R_pos.ne'
  unfold B n ℓ
  field_simp
  unfold R
  ring

theorem B_le : U.B ≤ 1 := by
  have := div_nonneg (mul_nonneg (sub_nonneg.2 h.ν_le) h.δ_pos.le) (mul_pos h.A_pos h.R_pos).le
  rw [h.B_eq]; linarith

theorem B_pos : 0 < U.B := by
  have := h.n_nonneg; have := h.P_pos; have := h.R_pos
  unfold B; positivity

theorem loss_pos_right (hE : U.CondE) {s e v z : ℝ} (hs : 0 < s) (he : 0 < e) (hv : 0 < v)
    (hzs : U.zs < z) (hN : U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (z - U.zs)) :
    0 < U.loss s e v z := by
  have hδ := h.δ_pos
  have hR := h.R_pos
  have hP := h.P_pos
  have hA := h.A_pos
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have hB := h.B_pos
  have hB1 := h.B_le
  have hρ := h.ρ_pos
  have hθ := h.θ_pos
  have hΛ := h.Λ_nonneg
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = z - U.zs := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = min Q 1 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact lt_min hQ0 one_pos
  have hp1 : p ≤ 1 := by rw [hp]; exact min_le_right _ _
  have hpQ : p ≤ Q := by rw [hp]; exact min_le_left _ _
  rw [← hQ] at hN
  have ha := h.a_pos
  have hy := h.y_pos
  -- the constants
  obtain ⟨G, hG⟩ : ∃ G, G = U.δ ^ 2 * U.P / U.R := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  have hρG : U.ρ * (1 + U.δ) = G := by
    have : 1 + U.δ ≠ 0 := by linarith
    rw [hG]; unfold ρ; field_simp
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = U.ρ * U.Λ / U.δ := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hσ2 : σ ^ 2 = G * U.Ξ := by
    have : 1 + U.δ ≠ 0 := by linarith
    rw [hσ, hG]; unfold ρ Ξ; field_simp
  have hσℓ : σ * U.ℓ = U.Λ * U.δ / ((U.ν + U.δ) * U.R) := by
    have : 1 + U.δ ≠ 0 := by linarith
    rw [hσ]; unfold ρ ℓ; field_simp
  have hρℓ : U.ρ * U.ℓ * (1 - U.ν) = U.δ * (1 - U.B) := by
    have : 1 + U.δ ≠ 0 := by linarith
    rw [h.B_eq]; unfold ρ ℓ; field_simp; ring
  have hΞ : 0 ≤ U.Ξ := by unfold Ξ; positivity
  obtain ⟨hE1, hE2⟩ := hE
  -- the two stages: a loss of at most `σ p Θ N`, and the reserve `Θ² / 2`
  obtain ⟨Θ, η, hΘ0, hΘ1, hη, hηΘ, hstage⟩ : ∃ Θ η : ℝ, 0 ≤ Θ ∧ Θ ≤ 1 ∧ 0 ≤ η ∧ (Θ = 0 ∨ 0 < η) ∧
      Θ ^ 2 / 2 + η - σ * p * Θ * (U.a * e + U.y * v)
        ≤ hfun (1 + U.θ * (e / v - 1)) - U.ρ * p * ((U.γ - 1) * U.y * (v - e)) := by
    have hev := div_pos he hv
    rcases le_or_gt v e with hle | hlt
    · refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, Or.inl rfl, ?_⟩
      have k1 : 0 ≤ e / v - 1 := by rw [sub_nonneg, one_le_div hv]; exact hle
      have k2 : 0 ≤ hfun (1 + U.θ * (e / v - 1)) := hfun_nonneg (by positivity)
      have k3 : 0 ≤ U.ρ * p * ((U.γ - 1) * U.y * (e - v)) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith [h.one_le_γ]) hy.le)
          (by linarith))
      linarith
    · have k1 : e / v < 1 := (div_lt_one hv).2 hlt
      obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = U.θ * (1 - e / v) := ⟨_, rfl⟩
      have k2 : 0 < Θ := by rw [hΘ]; exact mul_pos hθ (by linarith)
      have k3 : Θ < 1 := by
        rw [hΘ]
        have := mul_le_mul_of_nonneg_right h.θ_le (by linarith : 0 ≤ 1 - e / v)
        linarith
      have k4 := sq_lt_hfun (x := 1 - Θ) (by linarith) (by linarith)
      have k5 : 1 + U.θ * (e / v - 1) = 1 - Θ := by rw [hΘ]; ring
      refine ⟨Θ, hfun (1 - Θ) - Θ ^ 2 / 2, k2.le, k3.le, ?_, Or.inr ?_, ?_⟩
      · rw [sub_sub_cancel] at k4; linarith
      · rw [sub_sub_cancel] at k4; linarith
      · rw [k5]
        have k6 : U.ρ * p * ((U.γ - 1) * U.y * (v - e)) = σ * p * Θ * (U.y * v) := by
          rw [hσ, hΘ]; unfold Λ; field_simp
        have k7 : 0 ≤ σ * p * Θ * (U.a * e) := by positivity
        rw [k6]
        linarith
  -- the equation for `z`
  have hdz : U.dz s e v z = -(1 - U.ν) * U.ℓ * (s - 1) - (1 + U.δ) * Q
      + (U.γ - 1) * U.y * (v - e) := by
    have k1 : U.κ * U.a * e + U.γ * U.y * v
        = (U.a * e + U.y * v) + (U.γ - 1) * U.y * (v - e) := by
      linear_combination e * h.flow - e * h.sum
    unfold dz drift
    rw [k1, hN, ← hQ]
    unfold n
    ring
  have hloss : U.loss s e v z = hfun (1 / s) + (s - 1) / s * (U.n * (s - 1) - U.δ * Q)
      + p * (U.δ * (1 - U.B)) * (s - 1) + G * (p * Q)
      + (hfun (1 + U.θ * (e / v - 1)) - U.ρ * p * ((U.γ - 1) * U.y * (v - e))) := by
    unfold loss
    rw [hdz, h.g_right hzs.le, ← hQ, ← hp, ← hρG, ← hρℓ]
    unfold drift
    rw [← hQ]
    ring
  rw [hloss]
  rw [hN] at hstage
  have hGpQ : G * (p * p) ≤ G * (p * Q) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpQ hp0.le) hG0.le
  rcases le_or_gt s 1 with hs1 | hs1
  · -- fewer susceptible people than at the equilibrium
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - s := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by linarith
    have hinv : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    have k1 := sq_le_hfun_inv hs hs1
    have k2 : U.n * w ^ 2 + U.δ * (w * p) ≤ (s - 1) / s * (U.n * (s - 1) - U.δ * Q) := by
      have e1 : (s - 1) / s * (U.n * (s - 1) - U.δ * Q)
          = (U.n * w ^ 2 + U.δ * (w * Q)) * (1 / s) := by rw [hw]; field_simp; ring
      have e2 : U.δ * (w * p) ≤ U.δ * (w * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpQ hw0) hδ.le
      have e3 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ U.n * w ^ 2 + U.δ * (w * Q))
      rw [e1]
      linarith
    have k3 : σ * p * Θ * (1 - U.ℓ * (s - 1) - Q)
        ≤ σ * (p * Θ) + U.Λ * U.δ / ((U.ν + U.δ) * U.R) * (w * (p * Θ)) := by
      rw [← hσℓ]
      have : 0 ≤ σ * p * Θ * Q := by positivity
      have e1 : σ * p * Θ * (1 - U.ℓ * (s - 1) - Q)
          = σ * (p * Θ) + σ * U.ℓ * (w * (p * Θ)) - σ * p * Θ * Q := by rw [hw]; ring
      linarith
    -- the part without `w`
    have k4 := VaccinatedStages.quad_nonneg (a := G) (b := -σ) (c := U.Ξ / 4) hG0
      (by rw [neg_sq, hσ2]; linarith) p Θ
    -- the part with `w`
    obtain ⟨r, hr⟩ : ∃ r, r = √((1 + 2 * U.n) * (1 - U.Ξ / 2)) := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; exact sqrt_nonneg _
    have hr2 : r ^ 2 = (1 + 2 * U.n) * (1 - U.Ξ / 2) := by
      rw [hr]; exact sq_sqrt (mul_nonneg (by linarith) (by linarith))
    rw [← hr] at hE2
    have k5 := VaccinatedStages.quad_nonneg (a := 1 / 2 + U.n) (b := -r) (c := (1 - U.Ξ / 2) / 2)
      (by linarith) (by rw [neg_sq, hr2]; linarith) w Θ
    have k6 : U.Λ * U.δ / ((U.ν + U.δ) * U.R) * (w * (p * Θ))
        ≤ U.δ * U.B * (w * p) + r * (w * Θ) := by
      have e1 := mul_le_mul_of_nonneg_right hE2 (by positivity : 0 ≤ w * (p * Θ))
      have e2 : w * (p * Θ) ≤ w * p := by
        have := mul_le_mul_of_nonneg_left hΘ1 (by positivity : 0 ≤ w * p)
        linarith
      have e3 : w * (p * Θ) ≤ w * Θ := by
        have := mul_le_mul_of_nonneg_right hp1 (by positivity : 0 ≤ w * Θ)
        linarith
      have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ U.δ * U.B)
      have e5 := mul_le_mul_of_nonneg_left e3 hr0
      linarith
    have k7 : p * (U.δ * (1 - U.B)) * (s - 1) = -(U.δ * (w * p)) + U.δ * U.B * (w * p) := by
      rw [hw]; ring
    rw [k7]
    rw [← hw] at k1
    rcases hηΘ with h0 | h0
    · -- without a loss, the term with `G` is left
      have e1 : 0 < G * (p * p) := by positivity
      have e2 : 0 ≤ U.δ * U.B * (w * p) := by positivity
      have e3 : 0 ≤ U.n * w ^ 2 := by positivity
      have e4 : 0 ≤ w ^ 2 := sq_nonneg w
      rw [h0] at hstage
      linarith
    · linarith
  · -- more susceptible people than at the equilibrium
    have hNpos : 0 < U.a * e + U.y * v := by positivity
    rw [hN] at hNpos
    have hℓs : 0 < U.ℓ * (s - 1) := mul_pos hℓ (by linarith)
    have hpQ' : p = Q := by rw [hp]; exact min_eq_left (by linarith)
    obtain ⟨t, ht⟩ : ∃ t, t = (s - 1) / s := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) hs
    have hts : s - 1 = t * s := by rw [ht]; field_simp
    have hts' : t ≤ s - 1 := by rw [hts]; nlinarith
    have k1 : t ^ 2 / 2 ≤ hfun (1 / s) := by
      have e1 := sq_le_hfun (x := 1 / s) (by positivity) ((div_le_one hs).2 hs1.le)
      have e2 : 1 - 1 / s = t := by rw [ht]; field_simp
      rwa [e2] at e1
    have k2 : U.n * t ^ 2 - U.δ * t * Q ≤ t * (U.n * (s - 1) - U.δ * Q) := by
      have := mul_le_mul_of_nonneg_left hts' (mul_nonneg hn ht0.le)
      linarith
    have k3 : Q * (U.δ * (1 - U.B)) * t ≤ Q * (U.δ * (1 - U.B)) * (s - 1) :=
      mul_le_mul_of_nonneg_left hts' (mul_nonneg hQ0.le (mul_nonneg hδ.le (by linarith)))
    have k4 : σ * p * Θ * (1 - U.ℓ * (s - 1) - Q) ≤ σ * (Q * Θ) := by
      rw [hpQ']
      have := mul_nonneg (by positivity : 0 ≤ σ * Q * Θ) (by linarith : 0 ≤ U.ℓ * (s - 1) + Q)
      linarith
    have hGB : (1 + U.n) * (U.B * G) = (U.δ * U.B) ^ 2 := by
      rw [hG]; unfold B; field_simp
    have k5 := VaccinatedStages.quad_nonneg (a := (1 + U.n) / 2) (b := -(U.δ * U.B))
      (c := U.B * G / 2) (by linarith) (by rw [neg_sq, ← hGB]; linarith) t Q
    have k6 := VaccinatedStages.quad_nonneg (a := 1 / 2) (b := -σ) (c := (1 - U.B / 2) * G)
      (by norm_num) (by rw [neg_sq, hσ2]; linarith [mul_le_mul_of_nonneg_left hE1 hG0.le]) Θ Q
    have k7 : 0 ≤ U.n * t ^ 2 := by positivity
    rw [← ht]
    rw [hpQ'] at hstage k4 hGpQ ⊢
    rcases hηΘ with h0 | h0
    · have e1 : 0 < (1 - U.B / 2) * G * Q ^ 2 :=
        mul_pos (mul_pos (by linarith) hG0) (by positivity)
      rw [h0] at hstage
      linarith
    · linarith

/-! ### The result -/

/-- **The inequality for one city.** Under condition (e) every state except the equilibrium has a
positive loss. The hypothesis `hN` says that `x + a + y + z` has its constant value. -/
theorem loss_pos (hE : U.CondE) {s e v z : ℝ} (hs : 0 < s) (he : 0 < e) (hv : 0 < v) (hz : 0 < z)
    (hN : U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (z - U.zs))
    (hne : ¬(s = 1 ∧ e = 1 ∧ v = 1 ∧ z = U.zs)) : 0 < U.loss s e v z := by
  rcases lt_trichotomy z U.zs with h1 | h1 | h1
  · exact h.loss_pos_left hs he hv hz h1 hN
  · have hg : U.g z = 0 := by rw [h.g_right h1.ge, h1, sub_self, min_eq_left zero_le_one, mul_zero]
    have hd : U.drift s z = U.n * (s - 1) := by unfold drift; rw [h1]; ring
    have hθ := h.θ_pos
    have hev := div_pos he hv
    have k0 : 0 < 1 + U.θ * (e / v - 1) := by nlinarith [h.θ_le]
    have k1 := hfun_nonneg (one_div_pos.2 hs)
    have k2 := hfun_nonneg k0
    have k3 : 0 ≤ (s - 1) / s * (U.n * (s - 1)) := by
      have : (s - 1) / s * (U.n * (s - 1)) = U.n * (s - 1) ^ 2 / s := by ring
      rw [this]
      exact div_nonneg (mul_nonneg h.n_nonneg (sq_nonneg _)) hs.le
    unfold loss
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
  · exact h.loss_pos_right hE hs he hv h1 hN

end Valid

end Units

end SIRS.VaccinatedNetwork
