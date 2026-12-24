module

public import SIRS.FatalNetwork.Slope

@[expose] public section

/-!
# The inequality for one city at the largest possible natural death rate

Section 8 of `verallgemeinerung/todesfaelle-netz/SATZ.md`. The number `A` is the scale of section 5 there, `zs` is the
number of immune people at the equilibrium, and `μ` is the natural death rate. `rate` is the coefficient of `μ`.
We write `s = 1 / q ^ 2` and use `R` with `R ^ 2 = 1 + g * ζ`.

The minimum over `A` is taken separately in several parts of the sum. This gives a bound that is linear in `μ`
and makes the concavity argument of the plain-text proof unnecessary.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X N A q R zs μ : ℝ}

/-- The coefficient of the natural death rate, without the probability of dying (which only helps). -/
noncomputable def rate (ℓ zs s ζ g N A : ℝ) : ℝ :=
  (1 + zs) * (1 / s - 1) * (A - ζ) + ℓ * (s - A) ^ 2 / (s * A) + (1 + ℓ + zs) * (1 - A) ^ 2 / A
    + (1 / A - 1) * zs * ζ * g + g * (N - ζ)

/-- `x + y ≥ 2 √(x y)` for one part of the sum. -/
theorem part_ge (hA : 0 < A) (q R : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    2 * q * R * w ≤ A * w * q ^ 2 + w * R ^ 2 / A := by
  have e : A * w * q ^ 2 + w * R ^ 2 / A - 2 * q * R * w = w * (A * q - R) ^ 2 / A := by field_simp; ring
  have : 0 ≤ w * (A * q - R) ^ 2 / A := by positivity
  linarith

theorem two_hfun : hfun (q ^ 2) = q ^ 2 - 1 + 2 * (hfun q - q + 1) := by
  unfold hfun; rw [log_pow]; push_cast; ring

/-- The number in brackets that is multiplied by `n`. -/
noncomputable def bracket (g q R : ℝ) : ℝ := (1 - g) / q ^ 2 - 3 + 2 * q * R

/-- The case `n ≤ zs`: here the end is `μ * (1 + zs) = 1 + n`. -/
theorem top_a (hA : 0 < A) (hq : 0 < q) (hs : s = 1 / q ^ 2) (hR : R ^ 2 = 1 + g * ζ) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hμ : μ * (1 + zs) = 1 + n) (hn : 0 ≤ n) (hℓ : 0 < ℓ) :
    n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N)
      ≤ core n s ζ g - g * N + μ * rate ℓ zs s ζ g N A := by
  have hzs : zs = (1 + n) / μ - 1 := by field_simp; linarith
  have h1 := part_ge hA q R (by linarith : 0 ≤ 1 + n - μ)
  have hs0 : 0 < s := by rw [hs]; positivity
  have h2 := part_ge hA q 1 (by positivity : 0 ≤ μ * (1 + ℓ * (1 + s)))
  have hg : (1 + n - μ) * R ^ 2 = (1 + n - μ) * (1 + g * ζ) := by rw [hR]
  have e : core n s ζ g - g * N + μ * rate ℓ zs s ζ g N A
      = n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N)
        + (A * (1 + n - μ) * q ^ 2 + (1 + n - μ) * (1 + g * ζ) / A - 2 * q * R * (1 + n - μ))
        + (A * (μ * (1 + ℓ * (1 + s))) * q ^ 2 + μ * (1 + ℓ * (1 + s)) * 1 ^ 2 / A
          - 2 * q * 1 * (μ * (1 + ℓ * (1 + s)))) := by
    have h3 : 1 / s = q ^ 2 := by rw [hs]; field_simp
    unfold core rate bracket
    rw [h3, two_hfun, hzs, hs]
    field_simp
    ring
  rw [e]
  rw [hg] at h1
  linarith

/-- The case `zs ≤ n`: here the end is `μ = 1`. -/
theorem top_b (hA : 0 < A) (hq : 0 < q) (hs : s = 1 / q ^ 2) (hR : R ^ 2 = 1 + g * ζ) (hzs : 0 ≤ zs)
    (hℓ : 0 < ℓ) :
    zs * bracket g q R + 2 * hfun q + 2 * ℓ * (1 - q) ^ 2 / q
        + (n - zs) * ((ζ - s) * (g - (s - 1) / s))
      ≤ core n s ζ g - g * N + rate ℓ zs s ζ g N A := by
  have h1 := part_ge hA q R hzs
  have hs0 : 0 < s := by rw [hs]; positivity
  have h2 := part_ge hA q 1 (by positivity : 0 ≤ 1 + ℓ * (1 + s))
  have hg : zs * R ^ 2 = zs * (1 + g * ζ) := by rw [hR]
  have e : core n s ζ g - g * N + rate ℓ zs s ζ g N A
      = zs * bracket g q R + 2 * hfun q + 2 * ℓ * (1 - q) ^ 2 / q
        + (n - zs) * ((ζ - s) * (g - (s - 1) / s))
        + (A * zs * q ^ 2 + zs * (1 + g * ζ) / A - 2 * q * R * zs)
        + (A * (1 + ℓ * (1 + s)) * q ^ 2 + (1 + ℓ * (1 + s)) * 1 ^ 2 / A
          - 2 * q * 1 * (1 + ℓ * (1 + s))) := by
    have h3 : 1 / s = q ^ 2 := by rw [hs]; field_simp
    unfold core rate bracket
    rw [h3, two_hfun, hs]
    field_simp
    ring
  rw [e]
  rw [hg] at h1
  linarith

/-- (15). -/
theorem bracket_nonneg (hq : 0 < q) (hR : 0 < R) (hg : g < 1) (h : 1 ≤ R ^ 2 * (1 - g)) : 0 ≤ bracket g q R := by
  have h1 : 0 < 1 - g := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = √(1 - g) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact sqrt_pos.2 h1
  have hk2 : k ^ 2 = 1 - g := by rw [hk]; exact sq_sqrt h1.le
  have hRk : 1 ≤ R * k := by
    have : 1 ^ 2 ≤ (R * k) ^ 2 := by rw [mul_pow, hk2]; linarith
    exact (sq_le_sq₀ zero_le_one (by positivity)).1 this
  obtain ⟨t, ht⟩ : ∃ t, t = k / q := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have h2 : 2 / t ≤ 2 * q * R := by
    rw [div_le_iff₀ ht0, ht]
    have : 2 * q * R * (k / q) = 2 * (R * k) := by field_simp
    linarith
  have h3 : bracket g q R = t ^ 2 - 3 + 2 * q * R := by rw [bracket, ← hk2, ht, div_pow]
  have h4 : 0 ≤ t ^ 2 - 3 + 2 / t := by
    have : t ^ 2 - 3 + 2 / t = (t - 1) ^ 2 * (t + 2) / t := by field_simp; ring
    rw [this]; positivity
  linarith

/-- `2 h(q) + 2 q (R - 1) ≥ 2 log R`. -/
theorem log_le_two_hfun (hq : 0 < q) (hR : 0 < R) : 2 * log R ≤ 2 * hfun q + 2 * q * (R - 1) := by
  have h := log_le_sub_one_of_pos (mul_pos hq hR)
  rw [log_mul hq.ne' hR.ne'] at h
  unfold hfun
  linarith

/-- The product `(1 + g ζ) (1 - g) ≥ 1`. -/
theorem one_le_prod (h : 0 ≤ g * (ζ - 1 - g * ζ)) (hR : R ^ 2 = 1 + g * ζ) : 1 ≤ R ^ 2 * (1 - g) := by
  rw [hR]; linarith

end SIRS.FatalNetwork
