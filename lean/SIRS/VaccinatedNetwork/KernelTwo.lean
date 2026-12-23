module

public import SIRS.Latency.LyapunovV
public import SIRS.VaccinatedNetwork.KernelOne
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The kernel inequality without vaccination, fewer immune people than at the equilibrium

Notation of `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md`, section 5, with `z = ζ < 1`,
`c = χ = 1 - log z / 2` and `v = M / (1 + β)`. For fixed `v` the kernel is an affine function of `β` (if `β ≤ 1`)
or of `1 / β` (if `1 ≤ β`). So it is enough to look at `β = 0`, `β = 1`, `β = ∞` and the boundary `M = s`.
-/

open Set

namespace SIRS.VaccinatedNetwork.Kernel

open Real

/-! ### The number `Y = c ^ 2 * z` -/

/-- The tangents of `g * (1 - log g)`. -/
theorem tangent_g {g r l : ℝ} (hg : 0 < g) (hr : exp (-l) ≤ r) : g * (1 - log g) ≤ r + l * g := by
  have h1 := add_one_le_exp (-l - log g)
  rw [exp_sub, exp_log hg, le_div_iff₀ hg] at h1
  linarith

theorem c_eq {z : ℝ} (hz : 0 < z) : 1 - log z / 2 = 1 - log (√z) := by
  rw [log_sqrt hz.le]

theorem sq_eq {z : ℝ} (hz : 0 < z) : (1 - log z / 2) ^ 2 * z = (√z * (1 - log (√z))) ^ 2 := by
  rw [c_eq hz, mul_pow, sq_sqrt hz.le, mul_comm]

theorem one_lt_c {z : ℝ} (hz : 0 < z) (hz1 : z < 1) : 1 < 1 - log z / 2 := by
  linarith [log_neg hz hz1]

theorem g_lt_one {g : ℝ} (hg : 0 < g) (hg1 : g < 1) : 0 < g * (1 - log g) ∧ g * (1 - log g) < 1 := by
  have h1 := log_neg hg hg1
  refine ⟨mul_pos hg (by linarith), ?_⟩
  have h2 := log_lt_sub_one_of_pos (inv_pos.2 hg) (by
    intro h; rw [inv_eq_one] at h; exact hg1.ne h)
  rw [log_inv] at h2
  have h3 := mul_lt_mul_of_pos_left h2 hg
  rw [mul_sub, mul_inv_cancel₀ hg.ne'] at h3
  linarith

theorem Y_lt_one {z : ℝ} (hz : 0 < z) (hz1 : z < 1) : (1 - log z / 2) ^ 2 * z < 1 := by
  rw [sq_eq hz]
  obtain ⟨h1, h2⟩ := g_lt_one (sqrt_pos.2 hz) (by rw [sqrt_lt' one_pos]; simpa using hz1)
  exact pow_lt_one₀ h1.le h2 two_ne_zero

theorem Y_le_one {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : (1 - log z / 2) ^ 2 * z ≤ 1 := by
  rcases hz1.eq_or_lt with rfl | h
  · simp
  · exact (Y_lt_one hz h).le

theorem log_254 : 0.9318 ≤ log 2.54 := by
  have h1 := log_ge_of_one_le (t := 1.1269) (by norm_num)
  have h2 : log 1.1269 + log 1.1269 ≤ log 1.27 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    exact log_le_log (by norm_num) (by norm_num)
  have h3 : log 2.54 = log 2 + log 1.27 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h4 := log_two_gt_d9
  norm_num at h1 h2 h3 h4 ⊢
  linarith

/-- The closest estimate of the whole proof: the difference gets as small as `0.0082`. -/
theorem Y_lt_log {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : (1 - log z / 2) ^ 2 * z < log (2 + z) := by
  rcases le_total 0.72 z with h0 | h0
  · refine (Y_le_one hz hz1).trans_lt ?_
    rw [lt_log_iff_exp_lt (by linarith)]
    have := exp_one_lt_d9
    norm_num at this h0 ⊢; linarith
  rw [sq_eq hz]
  obtain ⟨g, hg⟩ : ∃ g, g = √z := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ sqrt_pos.2 hz
  have hgz : g ^ 2 = z := by rw [hg, sq_sqrt hz.le]
  have hg1 : g ≤ 1 := by rw [hg]; exact sqrt_le_iff.2 ⟨zero_le_one, by simpa using hz1⟩
  rw [← hg]
  have hy0 : 0 ≤ g * (1 - log g) := mul_nonneg hg0.le (by linarith [log_nonpos hg0.le hg1])
  rcases le_total z (1 / 4) with h | h
  · -- small `z`
    have hr : exp (-1) ≤ 0.368 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      have := exp_one_gt_d9
      norm_num at this ⊢; linarith
    have h1 := pow_le_pow_left₀ hy0 (tangent_g hg0 hr) 2
    have h2 := log_ge_of_one_le (t := 1 + z / 2) (by linarith)
    have h3 : log (2 + z) = log 2 + log (1 + z / 2) := by
      rw [← log_mul (by norm_num) (by linarith)]; ring_nf
    have h4 := log_two_gt_d9
    have h5 : g ≤ 1 / 2 := by
      by_contra h6; push Not at h6
      have := mul_lt_mul'' h6 h6 (by norm_num) (by norm_num)
      linarith
    have h6 : 0 ≤ log (1 + z / 2) := log_nonneg (by linarith)
    have h7 : (1 + z / 2 + 1) * log (1 + z / 2) ≤ 2.125 * log (1 + z / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h6
    have h8 : g ^ 2 ≤ 1 / 2 * g := by
      have := mul_le_mul_of_nonneg_right h5 hg0.le
      linarith
    rw [h3]
    norm_num at h1 h4 h7
    linarith
  · -- the tangent at `z = 0.54`
    have hr : exp (-0.308) ≤ 0.7353 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := sum_le_exp_of_nonneg (x := 0.308) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    have h1 := pow_le_pow_left₀ hy0 (tangent_g hg0 hr) 2
    have h2 := sq_nonneg (g - 0.735)
    obtain ⟨x, hx⟩ : ∃ x, x = (2 + z) / 2.54 := ⟨_, rfl⟩
    have hx0 : 0 < x := by rw [hx]; positivity
    have hzx : z = 2.54 * x - 2 := by rw [hx]; field_simp; ring
    have h3 : log (2 + z) = log 2.54 + log x := by
      rw [← log_mul (by norm_num) hx0.ne', hzx]; ring_nf
    have h4 := log_254
    have h5 : (g * (1 - log g)) ^ 2 ≤ 0.70716 + 0.40305 * z := by
      norm_num at h1 h2 ⊢; linarith
    rw [h3]
    refine h5.trans_lt ?_
    rw [hzx]
    rcases le_total x 1 with h6 | h6
    · have h7 : (x - x⁻¹) / 2 ≤ log x := by
        rcases h6.eq_or_lt with rfl | h8
        · simp
        · have := SIRS.Latency.two_log_lt (one_lt_inv_iff₀.2 ⟨hx0, h8⟩)
          rw [log_inv, inv_inv] at this
          linarith
      have h8 : x⁻¹ < 2 * (0.9318 - 0.70716 - 0.40305 * (2.54 * x - 2)) + x := by
        rw [inv_lt_iff_one_lt_mul₀ hx0]
        have h9 : 0.885 ≤ x := by rw [hx, le_div_iff₀ (by norm_num)]; norm_num; linarith
        have := mul_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 h6)
        norm_num at this ⊢
        linarith
      linarith
    · have h7 := log_ge_of_one_le h6
      have h9 : x ≤ 1.071 := by
        rw [hx, div_le_iff₀ (by norm_num)]; norm_num at h0 ⊢; linarith
      have h8 : 0 < (x + 1) * (0.9318 + log x - (0.70716 + 0.40305 * (2.54 * x - 2))) := by
        have := mul_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 h6)
        norm_num at this ⊢
        linarith
      have := pos_of_mul_pos_right h8 (by linarith)
      linarith

theorem exp_mul_le {β y : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hy : 0 ≤ y) :
    exp (β * y) ≤ 1 + β * y + β ^ 2 * (exp y - 1 - y) := by
  have h : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ (n + 2) / (n + 2).factorial) (exp x - 1 - x) := fun x => by
    have h1 : HasSum (fun n : ℕ => x ^ n / n.factorial) (exp x) := by
      rw [exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
    have h2 := (hasSum_nat_add_iff' 2).2 h1
    simpa [Finset.sum_range_succ, sub_sub] using h2
  have h1 := hasSum_le (fun n : ℕ => ?_) (h (β * y)) ((h y).mul_left (β ^ 2))
  · linarith
  · have h2 : β ^ n ≤ 1 := pow_le_one₀ hβ hβ1
    have h3 : (β * y) ^ (n + 2) / (n + 2).factorial
        = β ^ n * (β ^ 2 * (y ^ (n + 2) / (n + 2).factorial)) := by ring
    rw [h3]
    exact mul_le_of_le_one_left (by positivity) h2

/-! ### The boundary `M = s` -/

theorem boundary_small {β z : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hz : 0 < z) (hz1 : z < 1) :
    β * ((1 - log z / 2) ^ 2 * z) < log (1 + β + β ^ 2 * z) := by
  have h1 := Y_lt_log hz hz1.le
  have h2 := Y_lt_one hz hz1
  have h0 : 0 ≤ (1 - log z / 2) ^ 2 * z := by positivity
  generalize (1 - log z / 2) ^ 2 * z = Y at *
  rw [lt_log_iff_exp_lt (by linarith)] at h1
  rw [lt_log_iff_exp_lt (by positivity)]
  refine (exp_mul_le hβ.le hβ1 h0).trans_lt ?_
  have h3 := mul_lt_mul_of_pos_left h1 (pow_pos hβ 2)
  have h4 : 0 ≤ β * (1 - β) * (1 - Y) := mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
  linarith

theorem boundary_large {β z : ℝ} (hβ : 1 ≤ β) (hz : 0 < z) (hz1 : z < 1) :
    (1 - log z / 2) ^ 2 * z < log (1 + β + z) :=
  (Y_lt_log hz hz1.le).trans_le (log_le_log (by linarith) (by linarith))

theorem log_add_div_ge {s a : ℝ} (hs : 0 < s) (ha : 0 < a) : 1 + log a ≤ log s + a / s := by
  have := log_le_sub_one_of_pos (div_pos ha hs)
  rw [log_div ha.ne' hs.ne'] at this
  linarith

/-! ### `β = 0` -/

theorem zero_nonneg {s z v : ℝ} (hs : 0 < s) (hz : 0 < z) (hz1 : z < 1) (hsv : s ≤ v) :
    0 ≤ log s + z / s - 2 - (1 - log z / 2) ^ 2 * s + (1 - log z / 2) ^ 2 * v + (s + 1 - z) / v := by
  have hv : 0 < v := hs.trans_le hsv
  have hc := one_lt_c hz hz1
  have hlz : 1 - z ≤ 2 * (1 - log z / 2 - 1) := by linarith [log_le_sub_one_of_pos hz]
  obtain ⟨c, hcd⟩ : ∃ c, c = 1 - log z / 2 := ⟨_, rfl⟩
  rw [← hcd] at hc hlz ⊢
  obtain ⟨k₂, hk₂⟩ : ∃ k, k = 1 + s - z := ⟨_, rfl⟩
  have hk0 : 0 < k₂ := by linarith
  have e : log s + z / s - 2 - c ^ 2 * s + c ^ 2 * v + (s + 1 - z) / v
      = hfun (1 / s) + (v - s) * (c ^ 2 - k₂ / (s * v)) := by
    rw [hfun_inv, hk₂]; field_simp; ring
  rw [e]
  have hh := hfun_nonneg (one_div_pos.2 hs)
  rcases le_or_gt k₂ (c ^ 2 * s ^ 2) with h | h
  · have h1 : k₂ / (s * v) ≤ c ^ 2 := by
      rw [div_le_iff₀ (mul_pos hs hv)]
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_left hsv (by positivity : 0 ≤ c ^ 2 * s)
      linarith
    have := mul_nonneg (sub_nonneg.2 hsv) (sub_nonneg.2 h1)
    linarith
  · have hs1 : s ≤ 1 := by
      by_contra h1; push Not at h1
      have h2 : c ^ 2 - 1 ≤ (c ^ 2 - 1) * s ^ 2 :=
        le_mul_of_one_le_right (by linarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hc)])
          (one_le_pow₀ h1.le)
      have h3 : 0 < s * (s - 1) := mul_pos hs (by linarith)
      have h4 := sq_nonneg (c - 1)
      linarith
    obtain ⟨k, hk⟩ : ∃ k, k = √k₂ := ⟨_, rfl⟩
    have hkk : k ^ 2 = k₂ := by rw [hk, sq_sqrt hk0.le]
    have hkp : 0 < k := hk ▸ sqrt_pos.2 hk0
    have h1 : c * s < k := by
      by_contra h2; push Not at h2
      have := pow_le_pow_left₀ hkp.le h2 2
      rw [mul_pow] at this; linarith
    obtain ⟨b, hb⟩ : ∃ b, b = 1 - log s / 2 := ⟨_, rfl⟩
    have hY : b ^ 2 * s ≤ 1 := hb ▸ Y_le_one hs hs1
    have h2 : k - c * s ≤ 1 - s * b := by
      have h3 := sq_nonneg (k - 1)
      have h4 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hz hs)) hs.le
      rw [log_div hz.ne' hs.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hs.ne'] at h4
      rw [hcd, hb]
      linarith
    have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ k - c * s) h2 2
    have h4 : 0 ≤ (c * v - k) ^ 2 / v := by positivity
    have h5 : hfun (1 / s) + (v - s) * (c ^ 2 - k₂ / (s * v))
        = (1 - b ^ 2 * s) + (c * v - k) ^ 2 / v + ((1 - s * b) ^ 2 - (k - c * s) ^ 2) / s := by
      have : log s = 2 - 2 * b := by rw [hb]; ring
      rw [hfun_inv, this, ← hkk]; field_simp; ring
    rw [h5]
    have h6 : 0 ≤ ((1 - s * b) ^ 2 - (k - c * s) ^ 2) / s := div_nonneg (by linarith) hs.le
    linarith

/-! ### `β = ∞` -/

theorem infinity_pos {s z v : ℝ} (hs : 0 < s) (hz : 0 < z) (hz1 : z < 1) (hv : 0 < v) :
    0 < log s + z / s - 2 - (1 - log z / 2) ^ 2 * z + (1 - log z / 2) ^ 2 * v + 1 / v := by
  have h1 := log_add_div_ge hs hz
  have h2 := Y_lt_one hz hz1
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - log z / 2 := ⟨_, rfl⟩
  rw [← hc] at h2 ⊢
  have h3 : 0 ≤ (c * v - 1) ^ 2 / v := by positivity
  have h4 : (c * v - 1) ^ 2 / v = c ^ 2 * v + 1 / v - 2 * c := by field_simp; ring
  linarith

/-! ### `β = 1` -/

theorem hfun_inv_ge_sq {τ : ℝ} (h0 : 0 < τ) (h1 : τ ^ 2 ≤ 2) :
    (1 - τ) ^ 2 ≤ 2 * log τ + 1 / τ ^ 2 - 1 := by
  rcases le_total τ 1 with h | h
  · have h2 : (τ - τ⁻¹) / 2 ≤ log τ := by
      rcases h.eq_or_lt with rfl | h3
      · simp
      · have := SIRS.Latency.two_log_lt (one_lt_inv_iff₀.2 ⟨h0, h3⟩)
        rw [log_inv, inv_inv] at this
        linarith
    have h3 : τ - τ⁻¹ + 1 / τ ^ 2 - 1 - (1 - τ) ^ 2 = (1 - τ) ^ 2 * (1 + τ - τ ^ 2) / τ ^ 2 := by
      field_simp; ring
    have h4 : 0 ≤ (1 - τ) ^ 2 * (1 + τ - τ ^ 2) / τ ^ 2 := by
      have : 0 ≤ 1 + τ - τ ^ 2 := by linarith [mul_nonneg h0.le (sub_nonneg.2 h)]
      positivity
    linarith
  · have h2 := log_ge_of_one_le h
    have h3 : 0 ≤ (τ - 1) ^ 2 * (3 * τ + 1 - (τ + 1) * τ ^ 2) := by
      have h4 : (τ + 1) * τ ^ 2 ≤ (τ + 1) * 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      exact mul_nonneg (sq_nonneg _) (by linarith)
    have h4 : (τ + 1) * τ ^ 2 * (2 * log τ + 1 / τ ^ 2 - 1 - (1 - τ) ^ 2)
        = 2 * τ ^ 2 * ((τ + 1) * log τ - 2 * (τ - 1))
          + (τ - 1) ^ 2 * (3 * τ + 1 - (τ + 1) * τ ^ 2) := by
      field_simp; ring
    have h5 : 0 ≤ (τ + 1) * τ ^ 2 * (2 * log τ + 1 / τ ^ 2 - 1 - (1 - τ) ^ 2) := by
      rw [h4]
      exact add_nonneg (mul_nonneg (by positivity) (by linarith)) h3
    have := nonneg_of_mul_nonneg_right h5 (by positivity)
    linarith

/-- `β = 1` and `s ≤ 2 * z`. Here `s ≤ M` is not needed. -/
theorem one_pos_near {s z M : ℝ} (hs : 0 < s) (hz : 0 < z) (hz1 : z < 1) (hM : 0 < M) (h : s ≤ 2 * z) :
    0 < log s + z / s - 3 - (1 - log z / 2) ^ 2 * (s + z) + (1 - log z / 2) ^ 2 * M
      + 2 * (1 + s) / M := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = √(s / z) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = √z := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ sqrt_pos.2 (div_pos hs hz)
  have hg0 : 0 < g := hg ▸ sqrt_pos.2 hz
  have hg1 : g < 1 := by rw [hg, sqrt_lt' one_pos]; simpa using hz1
  have hgz : z = g ^ 2 := by rw [hg, sq_sqrt hz.le]
  have hsz : s = τ ^ 2 * g ^ 2 := by
    rw [hτ, sq_sqrt (div_pos hs hz).le, ← hgz]; field_simp
  have hτ2 : τ ^ 2 ≤ 2 := by
    rw [hτ, sq_sqrt (div_pos hs hz).le, div_le_iff₀ hz]; exact h
  have h1 := hfun_inv_ge_sq hτ0 hτ2
  obtain ⟨hy0, hy1⟩ := g_lt_one hg0 hg1
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - log g := ⟨_, rfl⟩
  have hcz : 1 - log z / 2 = c := by rw [c_eq hz, hc, hg]
  rw [← hc] at hy0 hy1
  obtain ⟨y, hy⟩ : ∃ y, y = g * c := ⟨_, rfl⟩
  rw [← hy] at hy0 hy1
  have h2 : 0 ≤ (c * M - (1 + τ * g)) ^ 2 / M + (1 - τ * g) ^ 2 / M := by positivity
  have h3 : (c * M - (1 + τ * g)) ^ 2 / M + (1 - τ * g) ^ 2 / M
      = c ^ 2 * M + 2 * (1 + s) / M - 2 * c * (1 + τ * g) := by
    rw [hsz]; field_simp; ring
  have hls : log s = 2 * log τ + (2 - 2 * c) := by
    rw [hsz, log_mul (by positivity) (by positivity), log_pow, log_pow, hc]; push_cast; ring
  have hzs : z / s = 1 / τ ^ 2 := by rw [hsz, hgz]; field_simp
  have h4 : c ^ 2 * (s + z) = y ^ 2 * (1 + τ ^ 2) := by rw [hsz, hgz, hy]; ring
  have h5 : 2 * c * (τ * g) = 2 * y * τ := by rw [hy]; ring
  have h6 : 0 < y * (1 - y) * (1 + τ ^ 2) := by
    have : 0 < 1 - y := by linarith
    positivity
  have h7 := mul_le_mul_of_nonneg_left h1 hy0.le
  have h8 : 0 ≤ (1 - y) * (2 * log τ + 1 / τ ^ 2 - 1) :=
    mul_nonneg (by linarith) ((sq_nonneg _).trans h1)
  rw [hcz, hls, hzs, h4]
  linarith

theorem concave_log_div {z : ℝ} (hz : 0 < z) (l : ℝ) :
    ConcaveOn ℝ (Ici (2 * z)) fun s => log s + z / s + l * s := by
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => log s + z / s + l * s) (1 / s - z / s ^ 2 + l) s :=
    fun s hs => by
      have h1 := hasDerivAt_log hs.ne'
      have h2 := (hasDerivAt_const s z).div (hasDerivAt_id s) hs.ne'
      have h3 := (hasDerivAt_id s).const_mul l
      refine ((h1.add h2).add h3).congr_deriv ?_
      simp only [id]; field_simp; ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _) (fun s hs => ?_) ?_ ?_
  · exact (hd s ((by linarith : 0 < 2 * z).trans_le hs)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun s hs => (hd s ((by linarith : 0 < 2 * z).trans hs)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro a ha b hb hab
    have ha0 : 0 < a := (by linarith : 0 < 2 * z).trans ha
    have hb0 : 0 < b := (by linarith : 0 < 2 * z).trans hb
    rw [(hd a ha0).deriv, (hd b hb0).deriv]
    have h1 : z * (a + b) ≤ a * b := by
      have h2 := mul_lt_mul_of_pos_right (mem_Ioi.1 ha) hb0
      have h3 := mul_lt_mul_of_pos_right (mem_Ioi.1 hb) ha0
      linarith
    have h4 : (1 / a - z / a ^ 2 + l) - (1 / b - z / b ^ 2 + l)
        = (b - a) * (a * b - z * (a + b)) / (a ^ 2 * b ^ 2) := by field_simp; ring
    have h5 : 0 ≤ (b - a) * (a * b - z * (a + b)) / (a ^ 2 * b ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith

/-- `β = 1`. -/
theorem one_pos_all {s z M : ℝ} (hs : 0 < s) (hz : 0 < z) (hz1 : z < 1) (hsM : s ≤ M) :
    0 < log s + z / s - 3 - (1 - log z / 2) ^ 2 * (s + z) + (1 - log z / 2) ^ 2 * M
      + 2 * (1 + s) / M := by
  have hM : 0 < M := hs.trans_le hsM
  rcases le_total s (2 * z) with h | h
  · exact one_pos_near hs hz hz1 hM h
  have h1 := one_pos_near (by linarith : 0 < 2 * z) hz hz1 hM le_rfl
  have h2 : 0 < log M + z / M - 3 - (1 - log z / 2) ^ 2 * (M + z) + (1 - log z / 2) ^ 2 * M
      + 2 * (1 + M) / M := by
    have h3 := log_add_div_ge hM (by linarith : 0 < 2 + z)
    have h4 := Y_lt_log hz hz1.le
    have h5 : z / M + 2 * (1 + M) / M = (2 + z) / M + 2 := by field_simp; ring
    linarith
  generalize (1 - log z / 2) ^ 2 = C at *
  have h3 := (concave_log_div hz (2 / M - C)).ge_on_segment (x := 2 * z) (y := M) (z := s)
    (mem_Ici.2 le_rfl) (mem_Ici.2 (h.trans hsM)) (by rw [segment_eq_Icc (h.trans hsM)]; exact ⟨h, hsM⟩)
  have e : ∀ x : ℝ, log x + z / x - 3 - C * (x + z) + C * M + 2 * (1 + x) / M
      = (log x + z / x + (2 / M - C) * x) + (2 / M + C * M - 3 - C * z) := fun x => by ring
  rw [e] at h1 h2 ⊢
  rcases min_le_iff.1 h3 with h4 | h4 <;> linarith

/-! ### All `β` -/

/-- An affine function that is positive at both ends of an interval. -/
theorem affine_pos {A B x y β : ℝ} (hx : x < β) (hβ : β ≤ y) (h0 : 0 ≤ A + x * B) (h1 : 0 < A + y * B) :
    0 < A + β * B := by
  have h2 : 0 ≤ (y - β) * (A + x * B) := mul_nonneg (by linarith) h0
  have h3 : 0 < (β - x) * (A + y * B) := mul_pos (by linarith) h1
  have h4 : 0 < (y - x) * (A + β * B) := by linarith
  exact pos_of_mul_pos_right h4 (by linarith)

/-- `β ≤ 1`. -/
theorem immune_small_small {s z β M : ℝ} (hs : 0 < s) (hz : 0 < z) (hz1 : z < 1) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hsM : s ≤ M) :
    0 < log s + z / s - 1 - (1 + β) - (1 - log z / 2) ^ 2 * (s + β * z) + (1 - log z / 2) ^ 2 * M
      + (1 + β) * (s + 1 - z + β * z) / M := by
  have hd : 0 < 1 + β := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = M / (1 + β) := ⟨_, rfl⟩
  have hMv : M = (1 + β) * v := by rw [hv]; field_simp
  have hv0 : 0 < v := hv ▸ div_pos (hs.trans_le hsM) hd
  have h1 := one_pos_all (M := 2 * v) hs hz hz1 (by
    rw [hMv] at hsM; exact hsM.trans (mul_le_mul_of_nonneg_right (by linarith) hv0.le))
  have h0 : s ≤ v → _ := zero_nonneg hs hz hz1
  have hb : v < s → 0 < log s + (s / v + (s / v - 1) ^ 2 * z) / s - 1
      - (s / v - 1) * ((1 - log z / 2) ^ 2 * z) := fun h => by
    have h2 : 0 < s / v - 1 := sub_pos.2 ((one_lt_div hv0).2 h)
    have h3 : s / v - 1 ≤ β := by
      rw [sub_le_iff_le_add, div_le_iff₀ hv0]; linarith
    have h4 := boundary_small h2 (h3.trans hβ1) hz hz1
    have h5 := log_add_div_ge hs (by positivity : 0 < s / v + (s / v - 1) ^ 2 * z)
    rw [add_sub_cancel] at h4
    linarith
  generalize (1 - log z / 2) ^ 2 = C at *
  have e : log s + z / s - 1 - (1 + β) - C * (s + β * z) + C * M + (1 + β) * (s + 1 - z + β * z) / M
      = (log s + z / s - 2 - C * s + C * v + (s + 1 - z) / v) + β * ((C * v - 1) * (1 - z / v)) := by
    rw [hMv]; field_simp; ring
  have e1 : log s + z / s - 3 - C * (s + z) + C * (2 * v) + 2 * (1 + s) / (2 * v)
      = (log s + z / s - 2 - C * s + C * v + (s + 1 - z) / v) + 1 * ((C * v - 1) * (1 - z / v)) := by
    field_simp; ring
  rw [e1] at h1
  rw [e]
  rcases le_or_gt s v with h | h
  · exact affine_pos hβ hβ1 (by simpa using h0 h) h1
  · have h2 := hb h
    have e2 : log s + (s / v + (s / v - 1) ^ 2 * z) / s - 1 - (s / v - 1) * (C * z)
        = (log s + z / s - 2 - C * s + C * v + (s + 1 - z) / v)
          + (s / v - 1) * ((C * v - 1) * (1 - z / v)) := by
      field_simp; ring
    rw [e2] at h2
    have h3 : s / v - 1 ≤ β := by
      rw [sub_le_iff_le_add, div_le_iff₀ hv0]; linarith
    rcases h3.eq_or_lt with h4 | h4
    · rwa [h4] at h2
    · exact affine_pos h4 hβ1 h2.le h1

/-- `1 ≤ β`, with `k = 1 / β`. -/
theorem immune_small_large {s z β k M : ℝ} (hs : 0 < s) (hz : 0 < z) (hz1 : z < 1) (hβ : 1 ≤ β)
    (hk : k * β = 1) (hsM : s ≤ M) :
    0 < log s + z / s - 1 + k * (-(1 + β) - (1 - log z / 2) ^ 2 * (s + β * z) + (1 - log z / 2) ^ 2 * M
      + (1 + β) * (s + β) / M) := by
  have hβ0 : 0 < β := by linarith
  have hkβ : k = 1 / β := by rw [eq_div_iff hβ0.ne', hk]
  have hk0 : 0 < k := hkβ ▸ one_div_pos.2 hβ0
  have hk1 : k ≤ 1 := by rw [hkβ]; exact (div_le_one hβ0).2 hβ
  have hd : 0 < 1 + β := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = M / (1 + β) := ⟨_, rfl⟩
  have hMv : M = (1 + β) * v := by rw [hv]; field_simp
  have hv0 : 0 < v := hv ▸ div_pos (hs.trans_le hsM) hd
  have h0 := infinity_pos hs hz hz1 hv0
  have h1 : s ≤ 2 * v → _ := one_pos_all (M := 2 * v) hs hz hz1
  have hb : 2 * v < s → 0 < log s + (s / v + z) / s - 1 - (1 - log z / 2) ^ 2 * z := fun h => by
    have h2 : 1 ≤ s / v - 1 := by
      have := (lt_div_iff₀ hv0).2 h
      linarith
    have h4 := boundary_large h2 hz hz1
    have h5 := log_add_div_ge hs (by positivity : 0 < s / v + z)
    rw [add_sub_cancel] at h4
    linarith
  generalize (1 - log z / 2) ^ 2 = C at *
  have e : log s + z / s - 1 + k * (-(1 + β) - C * (s + β * z) + C * M + (1 + β) * (s + β) / M)
      = (log s + z / s - 2 - C * z + C * v + 1 / v) + k * ((C * v - 1) * (1 - s / v)) := by
    rw [hMv, hkβ]; field_simp; ring
  rw [e]
  have h0' : 0 ≤ (log s + z / s - 2 - C * z + C * v + 1 / v) + 0 * ((C * v - 1) * (1 - s / v)) := by
    rw [zero_mul, add_zero]; exact h0.le
  rcases le_or_gt s (2 * v) with h | h
  · have h2 := h1 h
    have e1 : log s + z / s - 3 - C * (s + z) + C * (2 * v) + 2 * (1 + s) / (2 * v)
        = (log s + z / s - 2 - C * z + C * v + 1 / v) + 1 * ((C * v - 1) * (1 - s / v)) := by
      field_simp; ring
    rw [e1] at h2
    exact affine_pos hk0 hk1 h0' h2
  · have h2 := hb h
    have hsv : 0 < s - v := by linarith
    have e2 : log s + (s / v + z) / s - 1 - C * z
        = (log s + z / s - 2 - C * z + C * v + 1 / v) + v / (s - v) * ((C * v - 1) * (1 - s / v)) := by
      field_simp; ring
    rw [e2] at h2
    refine affine_pos hk0 ?_ h0' h2
    rw [hkβ, div_le_div_iff₀ hβ0 hsv]
    linarith

end SIRS.VaccinatedNetwork.Kernel
