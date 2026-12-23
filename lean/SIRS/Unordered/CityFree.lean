module

public import SIRS.Unordered.Quadratic

@[expose] public section

/-!
# One city near the disease-free state

`exists_dfe_storage`: a positive definite quadratic function `Φ` of the deviations `X, N, Z` of `x`,
`x + y`, `z` from the disease-free state with

  `Φ' ≤ - J X - k (X² + N² + Z²) + τ k J²`,

where `J` is the number of new infections. In an open city this holds without the last term. In a closed
city without vaccination that term is needed, but `τ` may be as small as desired. All small `k > 0` are
possible, so that the same `k` can be used for all cities.
-/

namespace SIRS.Unified.Unordered

/-- The rates of an open or closed city satisfy what `exists_storage` needs. -/
theorem open_rates {γ δ ν μS μI μR : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hν : 0 ≤ ν) (hS : 0 < μS)
    (hI : 0 < μI) (hR : 0 < μR) :
    0 < (γ + μI) * (δ + μR) - γ * δ ∧ 0 < (μS + ν) * (δ + μR) - δ * ν ∧ 0 < μS + ν ∧
      0 < γ + μI ∧ 0 < δ + μR := by
  refine ⟨?_, ?_, by positivity, by positivity, by positivity⟩
  · have : (γ + μI) * (δ + μR) - γ * δ = γ * μR + μI * δ + μI * μR := by ring
    rw [this]; positivity
  · have : (μS + ν) * (δ + μR) - δ * ν = μS * δ + μS * μR + ν * μR := by ring
    rw [this]; positivity

/-- What `exists_dfe_storage` says about the numbers `q, m, n, η`. -/
def DfeStorage (γ δ ν μS μI μR τ k q m n η : ℝ) : Prop :=
  (∃ c, 0 < c ∧ ∀ X N Z : ℝ, (μS = 0 → Z = -N) → c * (X ^ 2 + N ^ 2 + Z ^ 2)
    ≤ X ^ 2 / 2 + (q * N ^ 2 + 2 * m * N * Z + n * Z ^ 2) / 2 + η * X * N) ∧
  ∀ X N Z J : ℝ, (μS = 0 → Z = -N) →
    (X + η * N) * (-(μS + ν) * X + δ * Z - J)
      + (q * N + m * Z + η * X) * (-(γ + μI) * N + (γ + μI - (μS + ν)) * X + δ * Z)
      + (m * N + n * Z) * (γ * N + (ν - γ) * X - (δ + μR) * Z)
    ≤ -J * X - k * (X ^ 2 + N ^ 2 + Z ^ 2) + τ * k * J ^ 2

theorem exists_dfe_storage {γ δ ν μS μI μR : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hν : 0 ≤ ν)
    (h : (0 < μS ∧ 0 < μI ∧ 0 < μR) ∨ (μS = 0 ∧ μI = 0 ∧ μR = 0)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ κ, 0 < κ ∧ ∀ k, 0 < k → k ≤ κ → ∃ q m n η, DfeStorage γ δ ν μS μI μR τ k q m n η := by
  rcases h with ⟨hS, hI, hR⟩ | ⟨rfl, rfl, rfl⟩
  · -- an open city
    obtain ⟨hL, hM, ha, hr, he⟩ := open_rates hγ hδ hν hS hI hR
    obtain ⟨q, m, n, κ, hκ, h1, h2⟩ := exists_storage (E := 0) (ν := ν) hr he hγ hδ hL ha
      (by rw [zero_mul]; positivity) (by rw [zero_mul]; positivity)
    refine ⟨κ, hκ, fun k hk hkκ => ⟨q, m, n, 0, ⟨min (1 / 2) (κ / 2), by positivity,
      fun X N Z _ => ?_⟩, fun X N Z J _ => ?_⟩⟩
    · have h3 := h2 N Z
      have h4 := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (κ / 2)) (sq_nonneg X)
      have h5 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (κ / 2))
        (by positivity : 0 ≤ N ^ 2 + Z ^ 2)
      linarith
    · have h3 := h1 X N Z
      have h4 := mul_le_mul_of_nonneg_right hkκ (by positivity : 0 ≤ X ^ 2 + N ^ 2 + Z ^ 2)
      have h5 : 0 ≤ τ * k * J ^ 2 := by positivity
      unfold storageForm at h3
      linarith
  · -- a closed city: `Z = -N`
    obtain ⟨q, hq0, hq⟩ : ∃ q, 0 < q ∧ q * (γ + ν) = δ := ⟨δ / (γ + ν), by positivity, by field_simp⟩
    rcases hν.eq_or_lt with rfl | hν
    · -- without vaccination
      have hqγ : q * γ = δ := by linarith
      obtain ⟨C, hC⟩ : ∃ C, C = 2 + 2 / γ * (δ + (γ + δ) ^ 2 / γ + 1 / (2 * τ * γ)) := ⟨_, rfl⟩
      have hC0 : 0 < C := by rw [hC]; positivity
      refine ⟨min (q * (γ + δ) / C) (min (γ / 4) (q * γ / 4)), by positivity, fun k hk hkκ =>
        ⟨q, 0, 0, -(2 * k / γ), ⟨min (1 / 8) (q / 8), by positivity, fun X N Z hZ => ?_⟩,
          fun X N Z J hZ => ?_⟩⟩
      · rw [hZ rfl]
        have k2 : 2 * k / γ ≤ 1 / 2 := by
          rw [div_le_iff₀ hγ]
          linarith [hkκ.trans ((min_le_right _ _).trans (min_le_left _ _))]
        have k3 : 2 * k / γ ≤ q / 2 := by
          rw [div_le_iff₀ hγ]
          linarith [hkκ.trans ((min_le_right _ _).trans (min_le_right _ _))]
        obtain ⟨b, hb⟩ : ∃ b, b = 2 * k / γ := ⟨_, rfl⟩
        have hb0 : 0 < b := by rw [hb]; positivity
        rw [← hb] at k2 k3 ⊢
        have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / 8) (q / 8)) (sq_nonneg X)
        have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 8) (q / 8)) (sq_nonneg N)
        have h3 : b * (X * N) ≤ b * (X ^ 2 / 2 + N ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (X - N)]) hb0.le
        have h4 := mul_le_mul_of_nonneg_right k2 (sq_nonneg X)
        have h5 := mul_le_mul_of_nonneg_right k3 (sq_nonneg N)
        linarith [sq_nonneg X, mul_nonneg hq0.le (sq_nonneg N)]
      · rw [hZ rfl]
        have k1 : k * C ≤ q * (γ + δ) := by
          rw [← le_div_iff₀ hC0]; exact hkκ.trans (min_le_left _ _)
        have h1 := mul_le_mul_of_nonneg_right k1 (sq_nonneg N)
        have h2 : 0 ≤ k / γ * ((γ + δ) * N * (2 / γ) ^ 1 - X) ^ 2 * (γ / 2) := by positivity
        have h3 : 0 ≤ τ * k * (J - N / (τ * γ)) ^ 2 := by positivity
        have e1 : (X + -(2 * k / γ) * N) * (-(0 + 0) * X + δ * -N - J)
            + (q * N + 0 * -N + -(2 * k / γ) * X) * (-(γ + 0) * N + (γ + 0 - (0 + 0)) * X + δ * -N)
            + (0 * N + 0 * -N) * (γ * N + (0 - γ) * X - (δ + 0) * -N)
            = -J * X - q * (γ + δ) * N ^ 2 + 2 * k / γ * (δ * N ^ 2 + N * J)
              + 2 * k / γ * ((γ + δ) * X * N) - 2 * k * X ^ 2 := by
          field_simp
          linear_combination (X * N * γ) * hqγ
        have e2 : k * C = 2 * k + 2 * k / γ * (δ + (γ + δ) ^ 2 / γ) + k / (τ * γ ^ 2) := by
          rw [hC]; field_simp; ring
        have e3 : k / γ * ((γ + δ) * N * (2 / γ) ^ 1 - X) ^ 2 * (γ / 2)
            = 2 * k / γ * ((γ + δ) ^ 2 / γ) * N ^ 2 - 2 * k / γ * ((γ + δ) * X * N)
              + k / 2 * X ^ 2 := by field_simp; ring
        have e4 : τ * k * (J - N / (τ * γ)) ^ 2
            = τ * k * J ^ 2 - 2 * k / γ * (N * J) + k / (τ * γ ^ 2) * N ^ 2 := by field_simp; ring
        rw [e1]
        rw [e2] at h1
        rw [e3] at h2
        rw [e4] at h3
        have h6 : 0 ≤ k * X ^ 2 := by positivity
        linarith
    · -- with vaccination
      obtain ⟨κ, hκ, h1⟩ := exists_bound_of_neg
        (f := fun X N Z => -ν * X ^ 2 + (q * (γ - ν) - δ) * X * N - q * (γ + δ) * N ^ 2 - Z ^ 2)
        (by fun_prop) (fun c X N Z => by ring) fun X N Z hp => by
          have e1 : -ν * X ^ 2 + (q * (γ - ν) - δ) * X * N - q * (γ + δ) * N ^ 2 - Z ^ 2
              = -(ν * (X + q * N) ^ 2 + q * (γ + δ - ν * q) * N ^ 2 + Z ^ 2) := by
            linear_combination (X * N) * hq
          have h2 : 0 < γ + δ - ν * q := by
            have : ν * q ≤ δ := by linarith [mul_pos hq0 hγ]
            linarith
          rw [e1, neg_lt_zero]
          by_contra! h0
          have n1 : 0 ≤ ν * (X + q * N) ^ 2 := by positivity
          have n2 : 0 ≤ q * (γ + δ - ν * q) * N ^ 2 := by positivity
          have n3 := sq_nonneg Z
          have hZ : Z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
          have hN : N = 0 := pow_eq_zero_iff two_ne_zero |>.1
            ((mul_eq_zero.1 (by linarith : q * (γ + δ - ν * q) * N ^ 2 = 0)).resolve_left
              (by positivity))
          have hX := pow_eq_zero_iff two_ne_zero |>.1
            ((mul_eq_zero.1 (by linarith : ν * (X + q * N) ^ 2 = 0)).resolve_left hν.ne')
          rw [hN, mul_zero, add_zero] at hX
          rw [hX, hN, hZ] at hp
          norm_num at hp
      refine ⟨κ / 2, by positivity, fun k hk hkκ => ⟨q, 0, 0, 0, ⟨min (1 / 4) (q / 4), by positivity,
        fun X N Z hZ => ?_⟩, fun X N Z J hZ => ?_⟩⟩
      · rw [hZ rfl]
        have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / 4) (q / 4)) (sq_nonneg X)
        have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 4) (q / 4)) (sq_nonneg N)
        have := sq_nonneg X
        linarith
      · rw [hZ rfl]
        have h2 := h1 X N 0
        have h3 := mul_le_mul_of_nonneg_right hkκ (by positivity : 0 ≤ X ^ 2 + 2 * N ^ 2)
        have h4 : 0 ≤ τ * k * J ^ 2 := by positivity
        have h5 : 0 ≤ κ * X ^ 2 := by positivity
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero] at h2
        linarith

end SIRS.Unified.Unordered
