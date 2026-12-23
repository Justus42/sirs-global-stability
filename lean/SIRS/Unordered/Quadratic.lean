module

public import Mathlib

@[expose] public section

/-!
# A quadratic function for one city, for arbitrary death rates

Let `X, N, Z` be the deviations of `x`, `x + y`, `z` from an equilibrium, and `J` that of the number of new
infections. Then, with `a = μS + ν`, `r = γ + μI`, `e = δ + μR`,

  `X' = -a X + δ Z - J`,  `N' = -r N + (r - a) X + δ Z`,  `Z' = γ N + (ν - γ) X - e Z`.

`J` does not enter `N'` and `Z'`. The file finds a positive definite quadratic function
`Q = X² / 2 + (q N² + 2 m N Z + n Z²) / 2` with

  `Q' ≤ - J X - E X² - k (X² + N² + Z²)`,  `k > 0`,

for every `E ≥ 0` below an explicit bound (`exists_storage`). In the language of control theory the city is
a passive system with input `J` and output `-X`. No order between the death rates is needed.
-/

namespace SIRS.Unified.Unordered

/-- `Q' + J X + E X²`, a quadratic form in `X, N, Z`. -/
def storageForm (a r e γ δ ν E q m n X N Z : ℝ) : ℝ :=
  E * X ^ 2 + X * (-a * X + δ * Z) + (q * N + m * Z) * (-r * N + (r - a) * X + δ * Z)
    + (m * N + n * Z) * (γ * N + (ν - γ) * X - e * Z)

/-- A negative definite quadratic form in three variables is at most `-k` times the square of the length. -/
theorem exists_bound_of_neg {f : ℝ → ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hs : ∀ c X N Z, f (c * X) (c * N) (c * Z) = c ^ 2 * f X N Z)
    (hneg : ∀ X N Z, 0 < X ^ 2 + N ^ 2 + Z ^ 2 → f X N Z < 0) :
    ∃ k, 0 < k ∧ ∀ X N Z, f X N Z ≤ -(k * (X ^ 2 + N ^ 2 + Z ^ 2)) := by
  let S : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}
  have hS : IsCompact S := by
    refine (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ), (-1 : ℝ))) (b := (1, 1, 1))).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun p hp => ?_
    have hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp
    have h1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2] :
      p.1 * p.1 ≤ 1)
    have h2 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2] :
      p.2.1 * p.2.1 ≤ 1)
    have h3 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1] :
      p.2.2 * p.2.2 ≤ 1)
    rw [abs_le] at h1 h2 h3
    exact ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩⟩
  obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn ⟨(1, 0, 0), by simp [S]⟩ hf.continuousOn
  have hp1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp
  refine ⟨-f p.1 p.2.1 p.2.2, neg_pos.2 (hneg _ _ _ (by rw [hp1]; exact one_pos)), fun X N Z => ?_⟩
  rcases (by positivity : 0 ≤ X ^ 2 + N ^ 2 + Z ^ 2).eq_or_lt with h | h
  · have hX : X = 0 := by nlinarith [sq_nonneg X, sq_nonneg N, sq_nonneg Z]
    have hN : N = 0 := by nlinarith [sq_nonneg X, sq_nonneg N, sq_nonneg Z]
    have hZ : Z = 0 := by nlinarith [sq_nonneg X, sq_nonneg N, sq_nonneg Z]
    have := hs 0 0 0 0
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at this
    rw [hX, hN, hZ, this]; simp
  · obtain ⟨s, hs0, hs2⟩ : ∃ s, 0 < s ∧ s ^ 2 = X ^ 2 + N ^ 2 + Z ^ 2 :=
      ⟨_, Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩
    have h1 : (X / s, N / s, Z / s) ∈ S := by
      change (X / s) ^ 2 + (N / s) ^ 2 + (Z / s) ^ 2 = 1
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hs2, div_self h.ne']
    have h2 : f (X / s) (N / s) (Z / s) ≤ f p.1 p.2.1 p.2.2 := hmax h1
    have h3 := hs s (X / s) (N / s) (Z / s)
    rw [mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ hs0.ne', mul_div_cancel₀ _ hs0.ne'] at h3
    rw [h3, ← hs2]
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
    linarith

variable {a r e γ δ ν E : ℝ}

/-- The general case: the number `D` is not zero, so the infection moves all of `X, N, Z`. -/
theorem exists_form_of_ne (hL : 0 < r * e - γ * δ) (hEa : E < a)
    (hE0 : E * (r * e - γ * δ) < r * (a * e - δ * ν))
    (hE1 : E * (r ^ 2 + e ^ 2 + 2 * γ * δ)
      < e * (a * e - δ * ν) + a * r ^ 2 + γ * δ * (r + a + e))
    (hD : (a - r) * (γ * a - ν * r) - ((a * e - δ * ν) - (r * e - γ * δ)) * (γ - ν) ≠ 0) :
    ∃ q m n, ∀ X N Z : ℝ, 0 < X ^ 2 + N ^ 2 + Z ^ 2 → storageForm a r e γ δ ν E q m n X N Z < 0 := by
  obtain ⟨L, hLd⟩ : ∃ L, L = r * e - γ * δ := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = a * e - δ * ν := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D, D = (a - r) * (γ * a - ν * r) - (M - L) * (γ - ν) := ⟨_, rfl⟩
  rw [← hLd] at hL hE0
  rw [← hMd] at hE0 hE1
  rw [← hMd, ← hLd, ← hDd] at hD
  -- `Q` in the coordinates `ξ₁, ξ₀`
  obtain ⟨A, hA⟩ : ∃ A, A = a * (r + e) + M + r * a + γ * δ - 2 * E * (r + e) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = a * L + r * M - 2 * E * L := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = L * (M + r * a + γ * δ) + r * M * (r + e) - 2 * E * (r + e) * L := ⟨_, rfl⟩
  -- the inverse of the change of coordinates
  obtain ⟨p, hp⟩ : ∃ p, p = (γ * a - ν * r) / D := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = -(M - L) / D := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = -(γ - ν) / D := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (a - r) / D := ⟨_, rfl⟩
  refine ⟨A * p ^ 2 + 2 * B * p * u + C * u ^ 2, A * p * s + B * (p * v + s * u) + C * u * v,
    A * s ^ 2 + 2 * B * s * v + C * v ^ 2, fun X N Z h => ?_⟩
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = p * N + s * Z := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = u * N + v * Z := ⟨_, rfl⟩
  have hN : N = (a - r) * x1 + (M - L) * x0 := by
    rw [hx1, hx0, hp, hs, hu, hv]; field_simp; rw [hDd]; ring
  have hZ : Z = (γ - ν) * x1 + (γ * a - ν * r) * x0 := by
    rw [hx1, hx0, hp, hs, hu, hv]; field_simp; rw [hDd]; ring
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = -X - (r + e) * x1 - L * x0 := ⟨_, rfl⟩
  have i1 : p * (a - r) + s * (γ - ν) = 1 := by
    rw [hp, hs]; field_simp; rw [hDd]; ring
  have i2 : p * (M - L) + s * (γ * a - ν * r) = 0 := by rw [hp, hs]; field_simp; ring
  have i3 : u * (a - r) + v * (γ - ν) = 0 := by rw [hu, hv]; field_simp; ring
  have i4 : u * (M - L) + v * (γ * a - ν * r) = 1 := by
    rw [hu, hv]; field_simp; rw [hDd]; ring
  have dN : -r * N + (r - a) * X + δ * Z = (a - r) * x2 + (M - L) * x1 := by
    rw [hx2, hN, hZ, hMd, hLd]; ring
  have dZ : γ * N + (ν - γ) * X - e * Z = (γ - ν) * x2 + (γ * a - ν * r) * x1 := by
    rw [hx2, hN, hZ, hMd, hLd]; ring
  have d1 : p * (-r * N + (r - a) * X + δ * Z) + s * (γ * N + (ν - γ) * X - e * Z) = x2 := by
    rw [dN, dZ]; linear_combination x2 * i1 + x1 * i2
  have d0 : u * (-r * N + (r - a) * X + δ * Z) + v * (γ * N + (ν - γ) * X - e * Z) = x1 := by
    rw [dN, dZ]; linear_combination x2 * i3 + x1 * i4
  have key : storageForm a r e γ δ ν E (A * p ^ 2 + 2 * B * p * u + C * u ^ 2)
      (A * p * s + B * (p * v + s * u) + C * u * v) (A * s ^ 2 + 2 * B * s * v + C * v ^ 2) X N Z
      = -((a - E) * x2 ^ 2 + (e * M + a * r ^ 2 + γ * δ * (r + a + e)
          - E * (r ^ 2 + e ^ 2 + 2 * γ * δ)) * x1 ^ 2 + L * (r * M - E * L) * x0 ^ 2) := by
    have h1 : storageForm a r e γ δ ν E (A * p ^ 2 + 2 * B * p * u + C * u ^ 2)
        (A * p * s + B * (p * v + s * u) + C * u * v) (A * s ^ 2 + 2 * B * s * v + C * v ^ 2) X N Z
        = E * X ^ 2 + X * (-a * X + δ * Z)
          + (A * x1 + B * x0) * (p * (-r * N + (r - a) * X + δ * Z)
            + s * (γ * N + (ν - γ) * X - e * Z))
          + (B * x1 + C * x0) * (u * (-r * N + (r - a) * X + δ * Z)
            + v * (γ * N + (ν - γ) * X - e * Z)) := by
      rw [hx1, hx0, storageForm]; ring
    have hX : X = -x2 - (r + e) * x1 - L * x0 := by rw [hx2]; ring
    rw [h1, d1, d0, hZ, hX, hA, hB, hC, hMd, hLd]
    ring
  rw [key, neg_lt_zero]
  have c2 : 0 < a - E := sub_pos.2 hEa
  have c1 := sub_pos.2 hE1
  have c0 : 0 < L * (r * M - E * L) := mul_pos hL (sub_pos.2 hE0)
  by_contra! h0
  have n2 := mul_nonneg c2.le (sq_nonneg x2)
  have n1 := mul_nonneg c1.le (sq_nonneg x1)
  have n0 := mul_nonneg c0.le (sq_nonneg x0)
  have z2 : x2 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (by linarith : (a - E) * x2 ^ 2 = 0)).resolve_left c2.ne')
  have z1 : x1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (le_antisymm (by linarith) n1)).resolve_left c1.ne')
  have z0 : x0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (by linarith : L * (r * M - E * L) * x0 ^ 2 = 0)).resolve_left c0.ne')
  have : X = 0 := by
    have : X = -x2 - (r + e) * x1 - L * x0 := by rw [hx2]; ring
    rw [this, z2, z1, z0]; ring
  rw [this, hN, hZ, z1, z0] at h
  norm_num at h

/-- A quadratic form in two variables plus a large multiple of the square of a third one. -/
theorem exists_large {A B C D : ℝ} (hA : 0 < A) (h : B ^ 2 < 4 * A * C) :
    ∃ K, 0 < K ∧ ∀ X Z R : ℝ, 0 < X ^ 2 + Z ^ 2 + R ^ 2 →
      -A * X ^ 2 + B * X * Z - C * Z ^ 2 + D * R * Z - K * R ^ 2 < 0 := by
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ B ^ 2 = 4 * A * (C - 2 * c) := by
    refine ⟨(4 * A * C - B ^ 2) / (8 * A), div_pos (by linarith) (by positivity), ?_⟩
    field_simp; ring
  refine ⟨D ^ 2 / (4 * c) + 1, by positivity, fun X Z R hpos => ?_⟩
  have h1 : -A * X ^ 2 + B * X * Z - C * Z ^ 2 + D * R * Z - (D ^ 2 / (4 * c) + 1) * R ^ 2
      = -((X * (2 * A) - B * Z) ^ 2 / (4 * A) + c * Z ^ 2
        + (2 * c * Z - D * R) ^ 2 / (4 * c) + R ^ 2) := by
    have : B ^ 2 / (4 * A) = C - 2 * c := by rw [hc]; field_simp
    have h2 : (X * (2 * A) - B * Z) ^ 2 / (4 * A)
        = A * X ^ 2 - B * X * Z + B ^ 2 / (4 * A) * Z ^ 2 := by field_simp; ring
    rw [h2, this]
    field_simp
    ring
  rw [h1, neg_lt_zero]
  by_contra! h0
  have n1 : 0 ≤ (X * (2 * A) - B * Z) ^ 2 / (4 * A) := by positivity
  have n2 : 0 ≤ c * Z ^ 2 := by positivity
  have n3 : 0 ≤ (2 * c * Z - D * R) ^ 2 / (4 * c) := by positivity
  have n4 := sq_nonneg R
  have hR : R = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have hZ : Z = 0 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (by linarith : c * Z ^ 2 = 0)).resolve_left hc0.ne')
  have hX : (X * (2 * A) - B * Z) ^ 2 / (4 * A) = 0 := by linarith
  rw [hZ, mul_zero, sub_zero, div_eq_zero_iff] at hX
  have hX := pow_eq_zero_iff two_ne_zero |>.1 (hX.resolve_right (by positivity))
  have hX := (mul_eq_zero.1 hX).resolve_right (by positivity)
  rw [hX, hZ, hR] at hpos
  norm_num at hpos

/-- The exceptional case `D = 0`: a combination `N + c Z` (or `N` and `Z`) ignores the infection. -/
theorem exists_form_of_eq (hr : 0 < r) (he : 0 < e) (hγ : 0 < γ) (hδ : 0 < δ)
    (hL : 0 < r * e - γ * δ) (hEa : E < a)
    (hE0 : E * (r * e - γ * δ) < r * (a * e - δ * ν))
    (hD : (a - r) * (γ * a - ν * r) - ((a * e - δ * ν) - (r * e - γ * δ)) * (γ - ν) = 0) :
    ∃ q m n, ∀ X N Z : ℝ, 0 < X ^ 2 + N ^ 2 + Z ^ 2 → storageForm a r e γ δ ν E q m n X N Z < 0 := by
  rcases eq_or_ne ν γ with rfl | hne
  · -- `N` and `Z` do not feel `X`
    have har : a = r := by
      have : ν * (a - r) ^ 2 = 0 := by linear_combination hD
      have := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hγ.ne')
      linarith
    subst har
    obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ c * (a * ν) < ν * (a * e - ν * δ) :=
      ⟨(a * e - ν * δ) / (2 * a), by positivity, by
        have : (a * e - ν * δ) / (2 * a) * (a * ν) = ν * (a * e - ν * δ) / 2 := by field_simp
        rw [this]; linarith [mul_pos hγ hL]⟩
    obtain ⟨K, hK0, hK⟩ : ∃ K, 0 < K ∧ δ ^ 2 < 2 * K * (a - E) * (δ * c) := by
      refine ⟨δ ^ 2 / ((a - E) * (δ * c)), ?_, ?_⟩
      · have := sub_pos.2 hEa
        positivity
      · have := sub_pos.2 hEa
        have : 2 * (δ ^ 2 / ((a - E) * (δ * c))) * (a - E) * (δ * c) = 2 * δ ^ 2 := by field_simp
        rw [this]; nlinarith [sq_pos_of_pos hδ]
    refine ⟨K * ν, 0, K * δ, fun X N Z h => ?_⟩
    have h1 : storageForm a a e ν δ ν E (K * ν) 0 (K * δ) X N Z
        = -((a - E) * X ^ 2 - δ * X * Z + K * δ * c * Z ^ 2
          + K * (a * ν * (N - δ / a * Z) ^ 2 + δ * (e - ν * δ / a - c) * Z ^ 2)) := by
      rw [storageForm]; field_simp; ring
    have hc' : 0 < e - ν * δ / a - c := by
      have : e - ν * δ / a - c = (ν * (a * e - ν * δ) - c * (a * ν)) / (a * ν) := by field_simp
      rw [this]; exact div_pos (by linarith) (by positivity)
    have hEa' := sub_pos.2 hEa
    have h2 : (a - E) * X ^ 2 - δ * X * Z + K * δ * c * Z ^ 2
        = (2 * (a - E) * X - δ * Z) ^ 2 / (4 * (a - E))
          + (4 * (a - E) * (K * δ * c) - δ ^ 2) / (4 * (a - E)) * Z ^ 2 := by field_simp; ring
    have hKc : 0 < (4 * (a - E) * (K * δ * c) - δ ^ 2) / (4 * (a - E)) :=
      div_pos (by nlinarith [sq_pos_of_pos hδ]) (by positivity)
    rw [h1, h2, neg_lt_zero]
    by_contra! h0
    have n1 : 0 ≤ (2 * (a - E) * X - δ * Z) ^ 2 / (4 * (a - E)) := by positivity
    have n2 := mul_nonneg hKc.le (sq_nonneg Z)
    have n3 : 0 ≤ K * (a * ν * (N - δ / a * Z) ^ 2) := by positivity
    have n4 : 0 ≤ K * (δ * (e - ν * δ / a - c) * Z ^ 2) := by positivity
    have hZ : Z = 0 := pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 (le_antisymm (by linarith) n2)).resolve_left hKc.ne')
    rw [hZ] at n1 n3 h0 h
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      at n1 n3 h0 h
    have hN : 0 ≤ K * (a * ν) * N ^ 2 := by positivity
    have hX : (2 * (a - E) * X) ^ 2 / (4 * (a - E)) = (a - E) * X ^ 2 := by field_simp; ring
    rw [hX] at h0
    have p1 : 0 < a - E := hEa'
    have p2 : 0 < K * (a * ν) := by positivity
    rcases (sq_nonneg X).eq_or_lt with h5 | h5
    · have : 0 < N ^ 2 := by linarith
      nlinarith [mul_pos p2 this]
    · nlinarith [mul_pos p1 h5]
  -- `R = N + c * Z` does not feel `X`
  have hg : γ - ν ≠ 0 := sub_ne_zero.2 hne.symm
  obtain ⟨c, hc⟩ : ∃ c, c * (γ - ν) = r - a := ⟨(r - a) / (γ - ν), div_mul_cancel₀ _ hg⟩
  have hroot : γ * c ^ 2 - (r - e) * c - δ = 0 := by
    have : (γ * c ^ 2 - (r - e) * c - δ) * (γ - ν) ^ 2 = 0 := by
      have ha : a = r - c * (γ - ν) := by linarith
      rw [ha] at hD
      linear_combination hD
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hg)
  have hprod : (r - c * γ) * (e + c * γ) = r * e - γ * δ := by linear_combination (-γ) * hroot
  have hρ : 0 < r - c * γ ∧ 0 < e + c * γ := by
    rcases lt_or_ge 0 (r - c * γ) with h | h
    · exact ⟨h, pos_of_mul_pos_right (hprod ▸ hL) h.le⟩
    · have : 0 < e + c * γ := by linarith
      nlinarith
  obtain ⟨hρ, hē⟩ := hρ
  -- the weight of `Z²`
  obtain ⟨n, hn, hn4⟩ : ∃ n, 0 < n ∧
      (δ - n * (γ - ν)) ^ 2 < 4 * (a - E) * (n * (e + c * γ)) := by
    have hEa' := sub_pos.2 hEa
    rcases lt_or_gt_of_ne hg with h | h
    · have hn : 0 < ν - γ := by linarith
      refine ⟨δ / (ν - γ), by positivity, ?_⟩
      have h1 : δ - δ / (ν - γ) * (γ - ν) = 2 * δ := by field_simp; ring
      have h2 : δ * (ν - γ) < (a - E) * (e + c * γ) := by
        have h3 : (a * (e + c * γ) - δ * (ν - γ)) * (r - c * γ) = r * (a * e - δ * ν) := by
          have ha : a = r - c * (γ - ν) := by linarith
          rw [ha]
          linear_combination (c*γ^2 - c*γ*ν - γ*r) * hroot
        have h4 : E * (e + c * γ) * (r - c * γ) < (a * (e + c * γ) - δ * (ν - γ)) * (r - c * γ) := by
          rw [h3]
          calc E * (e + c * γ) * (r - c * γ) = E * (r * e - γ * δ) := by rw [← hprod]; ring
            _ < _ := hE0
        have := lt_of_mul_lt_mul_right h4 hρ.le
        linarith
      rw [h1]
      have h3 : 4 * (a - E) * (δ / (ν - γ) * (e + c * γ))
          = 4 * δ * ((a - E) * (e + c * γ)) / (ν - γ) := by field_simp
      rw [h3, lt_div_iff₀ hn]
      nlinarith [mul_lt_mul_of_pos_left h2 (by positivity : 0 < 4 * δ)]
    · refine ⟨δ / (γ - ν), by positivity, ?_⟩
      have h1 : δ - δ / (γ - ν) * (γ - ν) = 0 := by field_simp; ring
      rw [h1, zero_pow two_ne_zero]
      positivity
  obtain ⟨K, hK0, hK⟩ := exists_large (D := n * γ) (sub_pos.2 hEa) hn4
  refine ⟨K / (r - c * γ), K / (r - c * γ) * c, K / (r - c * γ) * c ^ 2 + n, fun X N Z h => ?_⟩
  have h1 : storageForm a r e γ δ ν E (K / (r - c * γ)) (K / (r - c * γ) * c)
      (K / (r - c * γ) * c ^ 2 + n) X N Z
      = -(a - E) * X ^ 2 + (δ - n * (γ - ν)) * X * Z - n * (e + c * γ) * Z ^ 2
        + n * γ * (N + c * Z) * Z - K * (N + c * Z) ^ 2 := by
    have h2 : -r * N + (r - a) * X + δ * Z + c * (γ * N + (ν - γ) * X - e * Z)
        = -(r - c * γ) * (N + c * Z) := by
      linear_combination (-X) * hc - Z * hroot
    have h3 : storageForm a r e γ δ ν E (K / (r - c * γ)) (K / (r - c * γ) * c)
        (K / (r - c * γ) * c ^ 2 + n) X N Z
        = E * X ^ 2 + X * (-a * X + δ * Z) + K / (r - c * γ) * (N + c * Z)
            * (-r * N + (r - a) * X + δ * Z + c * (γ * N + (ν - γ) * X - e * Z))
          + n * Z * (γ * N + (ν - γ) * X - e * Z) := by rw [storageForm]; ring
    rw [h3, h2]
    field_simp
    ring
  rw [h1]
  refine hK X Z (N + c * Z) ?_
  by_contra! h0
  have hX : X = 0 := by nlinarith [sq_nonneg X, sq_nonneg Z, sq_nonneg (N + c * Z)]
  have hZ : Z = 0 := by nlinarith [sq_nonneg X, sq_nonneg Z, sq_nonneg (N + c * Z)]
  have hN : N + c * Z = 0 := by nlinarith [sq_nonneg X, sq_nonneg Z, sq_nonneg (N + c * Z)]
  rw [hZ, mul_zero, add_zero] at hN
  rw [hX, hZ, hN] at h
  norm_num at h

/-- If `Q' < 0` for `X = 0` and `J` arbitrary, then `Q` is positive in the direction of `N, Z`. -/
theorem storage_pos (hr : 0 < r) (he : 0 < e) (hL : 0 < r * e - γ * δ) {q m n : ℝ}
    (h : ∀ X N Z : ℝ, 0 < X ^ 2 + N ^ 2 + Z ^ 2 → storageForm a r e γ δ ν E q m n X N Z < 0)
    {N Z : ℝ} (hNZ : 0 < N ^ 2 + Z ^ 2) : 0 < q * N ^ 2 + 2 * m * N * Z + n * Z ^ 2 := by
  have h1 := h 0 N Z (by linarith)
  have h2 : storageForm a r e γ δ ν E q m n 0 (e * N + δ * Z) (γ * N + r * Z) ≤ 0 := by
    rcases (by positivity : 0 ≤ (0 : ℝ) ^ 2 + (e * N + δ * Z) ^ 2 + (γ * N + r * Z) ^ 2).eq_or_lt
      with h0 | h0
    · have a1 : e * N + δ * Z = 0 := by
        nlinarith [sq_nonneg (e * N + δ * Z), sq_nonneg (γ * N + r * Z)]
      have a2 : γ * N + r * Z = 0 := by
        nlinarith [sq_nonneg (e * N + δ * Z), sq_nonneg (γ * N + r * Z)]
      rw [a1, a2]; simp [storageForm]
    · exact (h _ _ _ h0).le
  have h3 : (r + e) * (r * e - γ * δ) * (q * N ^ 2 + 2 * m * N * Z + n * Z ^ 2)
      = -((r * e - γ * δ) * storageForm a r e γ δ ν E q m n 0 N Z
        + storageForm a r e γ δ ν E q m n 0 (e * N + δ * Z) (γ * N + r * Z)) := by
    unfold storageForm; ring
  refine pos_of_mul_pos_right (a := (r + e) * (r * e - γ * δ)) ?_ (by positivity)
  rw [h3]
  nlinarith [mul_neg_of_pos_of_neg hL h1]

/-- **The quadratic function of one open city.** -/
theorem exists_storage (hr : 0 < r) (he : 0 < e) (hγ : 0 < γ) (hδ : 0 < δ)
    (hL : 0 < r * e - γ * δ) (hEa : E < a)
    (hE0 : E * (r * e - γ * δ) < r * (a * e - δ * ν))
    (hE1 : E * (r ^ 2 + e ^ 2 + 2 * γ * δ)
      < e * (a * e - δ * ν) + a * r ^ 2 + γ * δ * (r + a + e)) :
    ∃ q m n k, 0 < k ∧ (∀ X N Z : ℝ,
        storageForm a r e γ δ ν E q m n X N Z ≤ -(k * (X ^ 2 + N ^ 2 + Z ^ 2))) ∧
      ∀ N Z : ℝ, k * (N ^ 2 + Z ^ 2) ≤ q * N ^ 2 + 2 * m * N * Z + n * Z ^ 2 := by
  obtain ⟨q, m, n, h⟩ : ∃ q m n, ∀ X N Z : ℝ, 0 < X ^ 2 + N ^ 2 + Z ^ 2 →
      storageForm a r e γ δ ν E q m n X N Z < 0 := by
    by_cases hD : (a - r) * (γ * a - ν * r) - ((a * e - δ * ν) - (r * e - γ * δ)) * (γ - ν) = 0
    · exact exists_form_of_eq hr he hγ hδ hL hEa hE0 hD
    · exact exists_form_of_ne hL hEa hE0 hE1 hD
  obtain ⟨k₁, hk₁, h1⟩ := exists_bound_of_neg (f := storageForm a r e γ δ ν E q m n)
    (by unfold storageForm; fun_prop) (fun c X N Z => by unfold storageForm; ring) h
  obtain ⟨k₂, hk₂, h2⟩ := exists_bound_of_neg
    (f := fun X N Z => -(X ^ 2 + (q * N ^ 2 + 2 * m * N * Z + n * Z ^ 2)))
    (by fun_prop) (fun c X N Z => by ring) fun X N Z hp => by
      rcases (by positivity : 0 ≤ N ^ 2 + Z ^ 2).eq_or_lt with h0 | h0
      · have hN : N = 0 := by nlinarith [sq_nonneg N, sq_nonneg Z]
        have hZ : Z = 0 := by nlinarith [sq_nonneg N, sq_nonneg Z]
        rw [hN, hZ] at hp ⊢
        norm_num at hp ⊢
        positivity
      · have := storage_pos hr he hL h h0
        nlinarith [sq_nonneg X]
  refine ⟨q, m, n, min k₁ k₂, lt_min hk₁ hk₂, fun X N Z => (h1 X N Z).trans ?_, fun N Z => ?_⟩
  · exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  · have h3 := h2 0 N Z
    have h4 := mul_le_mul_of_nonneg_right (min_le_right k₁ k₂) (by positivity : 0 ≤ N ^ 2 + Z ^ 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h3
    linarith

end SIRS.Unified.Unordered
