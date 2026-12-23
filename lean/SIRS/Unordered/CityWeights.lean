module

public import SIRS.Unordered.CityEndemic

@[expose] public section

/-!
# One city under condition (K): the function of `SIRS/Unified/City.lean`

`exists_weights_of_K`: under condition (K) the function

  `V = G x + G y + w * G (x + y + t * z) + κ * G z`,  `G r = r - r* - r* * log (r / r*)`

can be chosen as in `SIRS/Unified/City.lean`. The computation is the one of that file. The order between the
death rates is used there at two places only, and at both places condition (K) is what is needed.
`exists_cityV_of_weights` turns `V` into a function in the sense of `CityV`.

In this file `a = μS + ν`, `r = γ + μI`, `e = δ + μR`, and `X, Y, Z` are the equilibrium values.
-/

open Real Set Filter Topology

namespace SIRS.Unified.Unordered

variable {γ δ ν μS μI μR X Y Z : ℝ}

/-- The quadratic equation in condition (K) has a positive solution. -/
theorem exists_root (hγ : 0 < γ) (hδ : 0 < δ) (b : ℝ) : ∃ t, 0 < t ∧ γ * t ^ 2 = b * t + δ := by
  obtain ⟨d, hd⟩ : ∃ d, d = b ^ 2 + 4 * γ * δ := ⟨_, rfl⟩
  have h1 : b ^ 2 < d := by rw [hd]; linarith [mul_pos hγ hδ]
  have h2 := sq_sqrt ((sq_nonneg b).trans h1.le)
  have h3 : |b| < √d := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg b) h1
  refine ⟨(b + √d) / (2 * γ), div_pos (by linarith [neg_abs_le b]) (by positivity), ?_⟩
  rw [hd] at h2
  field_simp
  rw [hd]
  linear_combination h2

namespace OpenCity

/-- `cityE` in terms of the ratios. -/
theorem cityE_eq (h : OpenCity γ δ ν μS μI μR X Y Z) {t w κ x y z : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) :
    cityE γ δ ν μS μI μR X Y Z t w κ x y z = δ * Z *
      ratioE (w * (γ + μI - t * γ) * (X + Y + t * Z) / (δ * Z))
        (w * (t * (δ + μR) - δ - t * (γ + μI - t * γ)) * Z / (δ * Z))
        (w * (μS + ν - t * ν - (γ + μI - t * γ)) * X / (δ * Z))
        (κ * γ * (X + Y + t * Z) / (δ * Z)) ((γ - ν) * X / (γ * (X + Y + t * Z)))
        ((μS + ν) * X / (δ * Z)) (μS / (δ * Z)) (x / X) (z / Z)
        ((x + y + t * z) / (X + Y + t * Z)) := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  have hP : 0 < X + Y + t * Z := by positivity
  have hp : 0 < x + y + t * z := by positivity
  obtain ⟨P, hPdef⟩ : ∃ P, P = X + Y + t * Z := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = x + y + t * z := ⟨_, rfl⟩
  have e1 := h.eq_z
  have e2 := h.eq_x
  -- the right-hand sides of the equations for `P` and `z`
  have h1 : μS + δ * z - (μS + ν) * x - (γ + μI) * y + t * (γ * y + ν * x - (δ + μR) * z)
      = -((γ + μI - t * γ) * (q - P) + (μS + ν - t * ν - (γ + μI - t * γ)) * (x - X)
        + (t * (δ + μR) - δ - t * (γ + μI - t * γ)) * (z - Z)) := by
    rw [hPdef, hqdef]; linear_combination e2 + t * e1
  have h2 : γ * y + ν * x - (δ + μR) * z
      = γ * q - (γ - ν) * x - (γ * P - (γ - ν) * X) * (z / Z) := by
    have : γ * P - (γ - ν) * X = (δ + μR + t * γ) * Z := by rw [hPdef]; linear_combination e1
    rw [this, hqdef]; field_simp; ring
  unfold cityE ratioE hfun
  rw [h1, h2, one_div (x / X), log_inv, ← e2, ← hPdef, ← hqdef]
  rw [← hPdef] at hP
  rw [← hqdef] at hp
  field_simp
  ring

theorem eq_of_ratios (h : OpenCity γ δ ν μS μI μR X Y Z) {t x y z : ℝ} (ht : 0 < t)
    (h1 : x / X = 1 ∧ z / Z = 1 ∧ (x + y + t * z) / (X + Y + t * Z) = 1) :
    x = X ∧ y = Y ∧ z = Z := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  obtain ⟨h1, h2, h3⟩ := h1
  rw [div_eq_one_iff_eq hX.ne'] at h1
  rw [div_eq_one_iff_eq hZ.ne'] at h2
  rw [div_eq_one_iff_eq (by positivity)] at h3
  subst h1 h2
  exact ⟨rfl, by linarith, rfl⟩

/-- The way every case ends. -/
theorem goodWeights (h : OpenCity γ δ ν μS μI μR X Y Z) {t w κ : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hκ : 0 < κ) (H : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → (μS = 0 → x + y + z = 1) →
      0 ≤ ratioE (w * (γ + μI - t * γ) * (X + Y + t * Z) / (δ * Z))
        (w * (t * (δ + μR) - δ - t * (γ + μI - t * γ)) * Z / (δ * Z))
        (w * (μS + ν - t * ν - (γ + μI - t * γ)) * X / (δ * Z))
        (κ * γ * (X + Y + t * Z) / (δ * Z)) ((γ - ν) * X / (γ * (X + Y + t * Z)))
        ((μS + ν) * X / (δ * Z)) (μS / (δ * Z)) (x / X) (z / Z)
        ((x + y + t * z) / (X + Y + t * Z)) ∧
      (ratioE (w * (γ + μI - t * γ) * (X + Y + t * Z) / (δ * Z))
        (w * (t * (δ + μR) - δ - t * (γ + μI - t * γ)) * Z / (δ * Z))
        (w * (μS + ν - t * ν - (γ + μI - t * γ)) * X / (δ * Z))
        (κ * γ * (X + Y + t * Z) / (δ * Z)) ((γ - ν) * X / (γ * (X + Y + t * Z)))
        ((μS + ν) * X / (δ * Z)) (μS / (δ * Z)) (x / X) (z / Z)
        ((x + y + t * z) / (X + Y + t * Z)) = 0 →
        x / X = 1 ∧ z / Z = 1 ∧ (x + y + t * z) / (X + Y + t * Z) = 1)) :
    GoodWeights γ δ ν μS μI μR X Y Z t w κ := by
  refine ⟨ht, hw, hκ, fun x y z hx hy hz hs => ?_⟩
  obtain ⟨h1, h2⟩ := H x y z hx hy hz hs
  have hD : 0 < δ * Z := mul_pos h.δ_pos h.Z_pos
  rw [h.cityE_eq ht hx hy hz]
  exact ⟨mul_nonneg hD.le h1, fun h0 =>
    h.eq_of_ratios ht (h2 ((mul_eq_zero.1 h0).resolve_left hD.ne'))⟩

/-- An open city where vaccination is at least as fast as recovery. -/
theorem exists_of_fast (h : OpenCity γ δ ν μS μI μR X Y Z)
    (hK : ∀ τ, 0 < τ → γ * τ ^ 2 - ((γ + μI) - (δ + μR)) * τ - δ = 0 →
      (γ - ν) * τ ≤ γ - ν + μI - μS)
    (hνγ : γ ≤ ν) :
    ∃ t w κ, GoodWeights γ δ ν μS μI μR X Y Z t w κ := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  have hν := h.ν_nonneg
  have h0 := h.μS_pos
  have hI := h.μI_pos
  have hR := h.μR_pos
  have e1 := h.eq_z
  have e2 := h.eq_x
  have hD : 0 < δ * Z := mul_pos hδ hZ
  -- the positive root `t`
  obtain ⟨t, ht, hroot⟩ := exists_root hγ hδ (γ + μI - (δ + μR))
  obtain ⟨r, hr⟩ : ∃ r, r = γ + μI := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = δ + μR := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = μS + ν := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r - t * γ := ⟨_, rfl⟩
  have her : (e + t * γ) * ρ = e * r - δ * γ := by
    rw [hρ, he, hr]; linear_combination (-γ) * hroot
  have hdet : 0 < e * r - δ * γ := by
    have h1 := mul_pos hδ hI
    have h2 := mul_pos hR (add_pos hγ hI)
    rw [he, hr]; linarith
  have hg : 0 < e + t * γ := by rw [he]; linarith [mul_pos ht hγ]
  have hρ0 : 0 < ρ := pos_of_mul_pos_right (her ▸ hdet) hg.le
  have hf : t * e - δ - t * ρ = 0 := by rw [hρ, he, hr]; linear_combination hroot
  have hαρ : a - t * ν ≤ ρ := by
    rw [ha, hρ, hr]; linarith [hK t ht (by linear_combination hroot)]
  have hP : 0 < X + Y + t * Z := by positivity
  have hgZ : 0 < (e + t * γ) * Z := by positivity
  have e3 : (e + t * γ) * Z - (ν - γ) * X = γ * (X + Y + t * Z) := by
    rw [he]; linear_combination -e1
  have hs1 : 1 - (ν - γ) * X / ((e + t * γ) * Z) = γ * (X + Y + t * Z) / ((e + t * γ) * Z) := by
    rw [eq_div_iff hgZ.ne', sub_mul, one_mul, div_mul_cancel₀ _ hgZ.ne', e3]
  have hμ : μS = ρ * (X + Y + t * Z) + (a - t * ν - ρ) * X := by
    have : μS = ρ * (X + Y + t * Z) + (a - t * ν - ρ) * X + (t * e - δ - t * ρ) * Z := by
      rw [hρ, ha, he, hr]; linear_combination e2 + t * e1
    rw [hf] at this; linarith
  refine ⟨t, δ * γ / ((e + t * γ) * ρ), δ / (e + t * γ), h.goodWeights ht (by positivity)
    (by positivity) fun x y z hx hy hz hs => ?_⟩
  rw [← hr, ← he, ← ha, ← hρ, hf]
  have c1 : δ * γ / ((e + t * γ) * ρ) * ρ * (X + Y + t * Z) / (δ * Z)
      = 1 - (ν - γ) * X / ((e + t * γ) * Z) := by rw [hs1]; field_simp
  have c2 : δ * γ / ((e + t * γ) * ρ) * 0 * Z / (δ * Z) = 0 := by simp
  have c3 : δ * γ / ((e + t * γ) * ρ) * (a - t * ν - ρ) * X / (δ * Z)
      = -(γ * (ρ - (a - t * ν)) * X / ((e + t * γ) * ρ * Z)) := by field_simp; ring
  have c4 : δ / (e + t * γ) * γ * (X + Y + t * Z) / (δ * Z)
      = 1 - (ν - γ) * X / ((e + t * γ) * Z) := by rw [hs1]; field_simp
  have c5 : (γ - ν) * X / (γ * (X + Y + t * Z))
      = -((ν - γ) * X / ((e + t * γ) * Z)) / (1 - (ν - γ) * X / ((e + t * γ) * Z)) := by
    rw [hs1, ← neg_div, div_div_div_cancel_right₀ hgZ.ne', ← neg_mul, neg_sub]
  rw [c1, c2, c3, c4, c5]
  have hs2 : 0 < γ * (X + Y + t * Z) / ((e + t * γ) * Z) := by positivity
  refine ratioE_fast (div_pos hx hX) (div_pos hz hZ) (by positivity) le_rfl
    (div_nonneg (mul_nonneg (by linarith) hX.le) hgZ.le) (by linarith)
    (div_nonneg (mul_nonneg (mul_nonneg hγ.le (by linarith)) hX.le) (by positivity)) ?_ ?_
    (by positivity)
  · rw [hs1, div_lt_div_iff₀ (by positivity) hgZ]
    have h1 := mul_pos (mul_pos hγ h0) hgZ
    have h2 : γ * (X + Y + t * Z) * ((e + t * γ) * ρ * Z)
        - γ * (ρ - (a - t * ν)) * X * ((e + t * γ) * Z) = γ * μS * ((e + t * γ) * Z) := by
      rw [hμ]; ring
    linarith
  · have h1 : (ν - γ) * X / ((e + t * γ) * Z) + γ * (ρ - (a - t * ν)) * X / ((e + t * γ) * ρ * Z)
        = (ν * r - γ * a) * X / ((e * r - δ * γ) * Z) := by
      rw [← her]
      have : ν * r - γ * a = (ν - γ) * ρ + γ * (ρ - (a - t * ν)) := by rw [hρ]; ring
      rw [this]; field_simp
    rw [h1, div_le_div_iff₀ (by positivity) hD]
    have h2 : 0 ≤ (a * e - δ * ν) * (r * (X * Z)) := by
      have h3 : 0 ≤ a * e - δ * ν := by
        rw [ha, he]
        have := mul_nonneg h0.le (add_nonneg hδ.le hR.le)
        have := mul_nonneg hν hR.le
        linarith
      have : 0 < r := by rw [hr]; linarith
      positivity
    linarith

/-- An open city where vaccination is slower than recovery. -/
theorem exists_of_slow (h : OpenCity γ δ ν μS μI μR X Y Z)
    (hK : ∀ τ, 0 < τ → γ * τ ^ 2 - ((γ + μI) - (δ + μR)) * τ - δ = 0 →
      (γ - ν) * τ ≤ γ - ν + μI - μS)
    (hνγ : ν < γ) :
    ∃ t w κ, GoodWeights γ δ ν μS μI μR X Y Z t w κ := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  have hν := h.ν_nonneg
  have h0 := h.μS_pos
  have hI := h.μI_pos
  have hR := h.μR_pos
  have e1 := h.eq_z
  have e2 := h.eq_x
  have hD : 0 < δ * Z := mul_pos hδ hZ
  obtain ⟨r, hr⟩ : ∃ r, r = γ + μI := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = δ + μR := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = μS + ν := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have ha0 : 0 < a := by rw [ha]; linarith
  have hdet : 0 < e * r - δ * γ := by
    have h1 := mul_pos hδ hI
    have h2 := mul_pos hR (add_pos hγ hI)
    rw [he, hr]; linarith
  have hae : 0 ≤ a * e - δ * ν := by
    rw [ha, he]
    have := mul_nonneg h0.le (add_nonneg hδ.le hR.le)
    have := mul_nonneg hν hR.le
    linarith
  have hνγ' : 0 < γ - ν := by linarith
  -- facts that hold for every `t`
  have hid : ∀ t, (r - t * γ) * (e + t * γ) + γ * (t * e - δ - t * (r - t * γ)) = e * r - δ * γ :=
    fun t => by ring
  have hP : ∀ {t}, 0 < t → 0 < X + Y + t * Z := fun ht => by positivity
  have hPγ : ∀ t, γ * (X + Y + t * Z) = (e + t * γ) * Z + (γ - ν) * X := fun t => by
    rw [he]; linear_combination e1
  have hμ : ∀ t, μS = (r - t * γ) * (X + Y + t * Z) + (a - t * ν - (r - t * γ)) * X
      + (t * e - δ - t * (r - t * γ)) * Z := fun t => by
    rw [ha, he, hr]; linear_combination e2 + t * e1
  have hκ : ∀ {t}, 0 < t → 0 < δ * Z / (γ * (X + Y + t * Z)) := fun ht => by
    have := hP ht; positivity
  have hk1 : ∀ {t}, 0 < t →
      δ * Z / (γ * (X + Y + t * Z)) * γ * (X + Y + t * Z) / (δ * Z) = 1 := fun ht => by
    have := hP ht; field_simp
  have hξ0 : ∀ {t}, 0 < t → 0 ≤ (γ - ν) * X / (γ * (X + Y + t * Z)) := fun ht => by
    have := hP ht; positivity
  have hξ1 : ∀ {t}, 0 < t → (γ - ν) * X / (γ * (X + Y + t * Z)) < 1 := fun {t} ht => by
    have h1 := hP ht
    rw [div_lt_one (by positivity), hPγ]
    have : 0 < e + t * γ := by rw [he]; linarith [mul_pos ht hγ]
    linarith [mul_pos this hZ]
  have hξp : ∀ {t x y z}, 0 < t → 0 < x → 0 < y → 0 < z →
      t * Z / (X + Y + t * Z) * (z / Z) + (γ - ν) * X / (γ * (X + Y + t * Z)) * (x / X)
        < (x + y + t * z) / (X + Y + t * Z) := fun {t x y z} ht hx hy hz => by
    have h1 := hP ht
    have h2 : t * Z / (X + Y + t * Z) * (z / Z) + (γ - ν) * X / (γ * (X + Y + t * Z)) * (x / X)
        = (t * z + x - ν / γ * x) / (X + Y + t * Z) := by field_simp; ring
    rw [h2]
    refine div_lt_div_of_pos_right ?_ h1
    have : 0 ≤ ν / γ * x := by positivity
    linarith
  -- the largest admissible `t`
  obtain ⟨c, hc⟩ : ∃ c, c = (r - a) / (γ - ν) := ⟨_, rfl⟩
  have hc' : c * (γ - ν) = r - a := by rw [hc]; field_simp
  -- the positive root `τ` is at most `c`
  obtain ⟨τ, hτ0, hroot⟩ := exists_root hγ hδ (γ + μI - (δ + μR))
  have hτc : τ ≤ c := by
    refine le_of_mul_le_mul_right ?_ hνγ'
    rw [hc', hr, ha]
    linarith [hK τ hτ0 (by linear_combination hroot)]
  have hc0 : 0 < c := hτ0.trans_le hτc
  have hαρ : a - c * ν - (r - c * γ) = 0 := by linear_combination hc'
  have hfc : 0 ≤ c * e - δ - c * (r - c * γ) := by
    have h1 : τ * (c * e - δ - c * (r - c * γ)) = (c - τ) * (γ * c * τ + δ) := by
      rw [he, hr]; linear_combination c * hroot
    refine nonneg_of_mul_nonneg_right (h1 ▸ ?_) hτ0
    exact mul_nonneg (sub_nonneg.2 hτc) (by positivity)
  have hρ_of : ∀ {t}, 0 < t → t * e - δ - t * (r - t * γ) = 0 → 0 < r - t * γ := fun {t} ht h1 => by
    have h2 := hid t
    rw [h1, mul_zero, add_zero] at h2
    have : 0 < e + t * γ := by rw [he]; linarith [mul_pos ht hγ]
    exact pos_of_mul_pos_left (h2 ▸ hdet) this.le
  rcases hfc.eq_or_lt with hf0 | hf0
  · -- the size of the city does not depend on the infection
    have hf0 := hf0.symm
    have hρ := hρ_of hc0 hf0
    have h1 := hP hc0
    have hσ : 0 < c * Z / (X + Y + c * Z) := by positivity
    refine ⟨c, (1 + 2 / (c * Z / (X + Y + c * Z))) * (δ * Z) / ((r - c * γ) * (X + Y + c * Z)), _,
      h.goodWeights hc0 (by positivity) (hκ hc0) fun x y z hx hy hz hs => ?_⟩
    rw [hk1 hc0, ← hr, ← he, ← ha, hf0, hαρ, mul_zero, zero_mul, zero_mul, zero_div]
    refine ratioE_autonomous (div_pos hx hX) (div_pos hz hZ) (by positivity) hσ ?_ ?_ (hξ0 hc0)
      (hξ1 hc0) (hξp hc0 hx hy hz).le (by positivity) (by positivity)
    · rw [div_le_one h1]; linarith
    · refine le_of_eq ?_
      field_simp
  rcases le_or_gt ((c * e - δ - c * (r - c * γ)) * Z * γ - (γ - ν) * (r - c * γ) * X) 0
    with hH | hH
  · -- `t = c`
    have h1 := hP hc0
    obtain ⟨f, hf⟩ : ∃ f, f = c * e - δ - c * (r - c * γ) := ⟨_, rfl⟩
    rw [← hf] at hf0 hH
    have hρ : 0 < r - c * γ := by
      by_contra! h2
      have h3 := mul_pos (mul_pos hf0 hZ) hγ
      have h4 := mul_nonneg (mul_nonneg hνγ'.le (neg_nonneg.2 h2)) hX.le
      linarith
    refine ⟨c, (γ - ν) * X * δ / (γ * (X + Y + c * Z) * f), _,
      h.goodWeights hc0 (by positivity) (hκ hc0) fun x y z hx hy hz hs => ?_⟩
    have hdom := hξp hc0 hx hy hz
    have hσu : 0 < c * Z / (X + Y + c * Z) * (z / Z) := by positivity
    have c1 : (γ - ν) * X * δ / (γ * (X + Y + c * Z) * f) * (r - c * γ) * (X + Y + c * Z) / (δ * Z)
        = (γ - ν) * (r - c * γ) * X / (f * Z * γ) := by field_simp
    have c2 : (γ - ν) * X * δ / (γ * (X + Y + c * Z) * f) * f * Z / (δ * Z)
        = (γ - ν) * X / (γ * (X + Y + c * Z)) := by field_simp
    have hA : 0 ≤ a * X / (δ * Z) := by positivity
    rw [hk1 hc0, ← hr, ← he, ← ha, hαρ, ← hf, c1, c2, mul_zero, zero_mul, zero_div]
    have key := ratioE_slow (R := (γ - ν) * (r - c * γ) * X / (f * Z * γ))
      (m := (γ - ν) * X / (γ * (X + Y + c * Z))) (A := a * X / (δ * Z)) (B := μS / (δ * Z))
      (div_pos hx hX) (div_pos hz hZ) (div_pos (by positivity : 0 < x + y + c * z) h1)
      ((one_le_div (by positivity)).2 (by linarith)) (hξ0 hc0) (hξ1 hc0) (by linarith) le_rfl
      (by linarith [hξ0 hc0]) hA (by linarith [hξ0 hc0]) (by positivity)
    rwa [sub_self] at key
  · -- a zero `t` of `H`
    obtain ⟨t, ⟨ht0, htc⟩, hHt⟩ : ∃ t ∈ Set.Icc 0 c,
        (t * e - δ - t * (r - t * γ)) * Z * γ - (γ - ν) * (r - t * γ) * X = 0 := by
      refine intermediate_value_Icc hc0.le
        (f := fun t => (t * e - δ - t * (r - t * γ)) * Z * γ - (γ - ν) * (r - t * γ) * X)
        (by fun_prop) ⟨?_, hH.le⟩
      have h1 : 0 ≤ δ * Z * γ + (γ - ν) * r * X := by positivity
      simp only [zero_mul, sub_zero, zero_sub]
      linarith
    have ht : 0 < t := ht0.lt_of_ne' fun h1 => by
      have h2 : 0 < δ * Z * γ + (γ - ν) * r * X := by positivity
      rw [h1] at hHt
      simp only [zero_mul, sub_zero, zero_sub] at hHt
      linarith
    have h1 := hP ht
    have key : γ * ((r - t * γ) * (X + Y + t * Z)) = (e * r - δ * γ) * Z := by
      rw [← hid t]; linear_combination (r - t * γ) * hPγ t - hHt
    have hρ : 0 < r - t * γ := by
      have h2 : 0 < γ * ((r - t * γ) * (X + Y + t * Z)) := key ▸ mul_pos hdet hZ
      exact pos_of_mul_pos_left (pos_of_mul_pos_right h2 hγ.le) h1.le
    have hαρ' : a - t * ν - (r - t * γ) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right htc hνγ'.le
      linarith
    refine ⟨t, δ * Z / ((r - t * γ) * (X + Y + t * Z)), _,
      h.goodWeights ht (by positivity) (hκ ht) fun x y z hx hy hz hs => ?_⟩
    have hdom := hξp ht hx hy hz
    have hσu : 0 < t * Z / (X + Y + t * Z) * (z / Z) := by positivity
    have c1 : δ * Z / ((r - t * γ) * (X + Y + t * Z)) * (r - t * γ) * (X + Y + t * Z) / (δ * Z)
        = 1 := by field_simp
    have c2 : δ * Z / ((r - t * γ) * (X + Y + t * Z)) * (t * e - δ - t * (r - t * γ)) * Z / (δ * Z)
        = (γ - ν) * X / (γ * (X + Y + t * Z)) := by
      have h2 : (t * e - δ - t * (r - t * γ)) * Z = (γ - ν) * (r - t * γ) * X / γ := by
        rw [eq_div_iff hγ.ne']; linarith
      rw [mul_assoc, h2]; field_simp
    obtain ⟨m, hm⟩ : ∃ m, m = (γ - ν) * X / (γ * (X + Y + t * Z))
      + δ * Z / ((r - t * γ) * (X + Y + t * Z)) * (a - t * ν - (r - t * γ)) * X / (δ * Z) :=
      ⟨_, rfl⟩
    have hm' : m = (γ * a - ν * r) * X / ((e * r - δ * γ) * Z) := by
      have h2 : γ * a - ν * r = (γ - ν) * (r - t * γ) + γ * (a - t * ν - (r - t * γ)) := by ring
      obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = r - t * γ := ⟨_, rfl⟩
      rw [hm, ← key, h2, ← hρe]
      rw [← hρe] at hρ
      field_simp
    have c3 : δ * Z / ((r - t * γ) * (X + Y + t * Z)) * (a - t * ν - (r - t * γ)) * X / (δ * Z)
        = m - (γ - ν) * X / (γ * (X + Y + t * Z)) := by rw [hm]; ring
    rw [hk1 ht, ← hr, ← he, ← ha, c1, c2, c3]
    refine ratioE_slow (div_pos hx hX) (div_pos hz hZ) (by positivity) le_rfl (hξ0 ht) (hξ1 ht)
      (by linarith) ?_ ?_ (by positivity) ?_ (by positivity)
    · rw [← sub_nonpos, ← c3]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hαρ') hX.le) hD.le
    · rw [hm', lt_div_iff₀ (by positivity), ← key]
      have h2 := mul_pos hγ h0
      have h3 : γ * μS = γ * ((r - t * γ) * (X + Y + t * Z)) + (γ * a - ν * r) * X := by
        linear_combination γ * hμ t + hHt
      linarith
    · rw [hm', ← neg_div, div_le_div_iff₀ (by positivity) hD]
      have h2 : 0 ≤ (a * e - δ * ν) * (r * (X * Z)) := by positivity
      linarith

end OpenCity

/-- **Suitable weights under condition (K)** in an open city. -/
theorem exists_weights_of_K (h : OpenCity γ δ ν μS μI μR X Y Z)
    (hK : ∀ τ, 0 < τ → γ * τ ^ 2 - ((γ + μI) - (δ + μR)) * τ - δ = 0 →
      (γ - ν) * τ ≤ γ - ν + μI - μS) :
    ∃ t w κ, GoodWeights γ δ ν μS μI μR X Y Z t w κ := by
  rcases le_or_gt γ ν with h1 | h1
  · exact h.exists_of_fast hK h1
  · exact h.exists_of_slow hK h1

/-- The function `V` of one city. -/
noncomputable def weightV (X Y Z t w κ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - X - X * log (p.1 / X)) + (p.2.1 - Y - Y * log (p.2.1 / Y))
    + w * (p.1 + p.2.1 + t * p.2.2 - (X + Y + t * Z)
      - (X + Y + t * Z) * log ((p.1 + p.2.1 + t * p.2.2) / (X + Y + t * Z)))
    + κ * (p.2.2 - Z - Z * log (p.2.2 / Z))

/-- The states on which `V` is used. -/
def weightDom (μS : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ (μS = 0 → p.1 + p.2.1 + p.2.2 = 1)}

/-- `G r = r - a - a * log (r / a)` along a solution. -/
theorem hasDeriv_goh {a : ℝ} (ha : 0 < a) {r : ℝ → ℝ} {r' : ℝ} {S : Set ℝ} {τ : ℝ}
    (hr : HasDerivWithinAt r r' S τ) (h0 : 0 < r τ) :
    HasDerivWithinAt (fun τ => r τ - a - a * log (r τ / a)) ((1 - a / r τ) * r') S τ := by
  refine ((hr.sub_const a).sub (((hr.div_const a).log (div_pos h0 ha).ne').const_mul a)).congr_deriv ?_
  field_simp

/-- **From weights to a function** in the sense of `CityV`. -/
theorem exists_cityV_of_weights (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) {t w κ : ℝ}
    (hW : GoodWeights γ δ ν μS μI μR X Y Z t w κ) (Fs : Set ℝ) :
    ∃ v vx vy vz, CityV γ δ ν μS μI μR X Y Z (weightDom μS) Fs v vx vy vz ∧
      (∀ p ∈ weightDom μS, p ≠ (X, Y, Z) → v (X, Y, Z) < v p) ∧ (∀ p ∈ weightDom μS, 0 ≤ v p) ∧
      ∀ b, ∃ K ⊆ weightDom μS, IsCompact K ∧ ∀ p ∈ weightDom μS, v p ≤ b → p ∈ K := by
  obtain ⟨ht, hw, hκ, hE⟩ := hW
  have hP : 0 < X + Y + t * Z := by positivity
  have hp0 : ∀ p ∈ weightDom μS, 0 < p.1 + p.2.1 + t * p.2.2 := fun p hp =>
    add_pos (add_pos hp.1 hp.2.1) (mul_pos ht hp.2.2.1)
  have cx : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1) (weightDom μS) := by fun_prop
  have cy : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) (weightDom μS) := by fun_prop
  have cz : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) (weightDom μS) := by fun_prop
  have cp : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 + p.2.1 + t * p.2.2) (weightDom μS) := by
    fun_prop
  have cG : ∀ {a : ℝ} {r : ℝ × ℝ × ℝ → ℝ}, 0 < a → ContinuousOn r (weightDom μS) →
      (∀ p ∈ weightDom μS, 0 < r p) →
      ContinuousOn (fun p => r p - a - a * log (r p / a)) (weightDom μS) := fun ha hr h0 =>
    (hr.sub continuousOn_const).sub (continuousOn_const.mul
      ((hr.div_const _).log fun p hp => (div_pos (h0 p hp) ha).ne'))
  have cD : ∀ {a : ℝ} {r : ℝ × ℝ × ℝ → ℝ}, ContinuousOn r (weightDom μS) →
      (∀ p ∈ weightDom μS, 0 < r p) → ContinuousOn (fun p => 1 - a / r p) (weightDom μS) :=
    fun hr h0 => continuousOn_const.sub (continuousOn_const.div hr fun p hp => (h0 p hp).ne')
  have dP := cD (a := X + Y + t * Z) cp hp0
  have hnn : ∀ p ∈ weightDom μS, 0 ≤ p.1 - X - X * log (p.1 / X) ∧
      0 ≤ p.2.1 - Y - Y * log (p.2.1 / Y) ∧ 0 ≤ w * (p.1 + p.2.1 + t * p.2.2 - (X + Y + t * Z)
        - (X + Y + t * Z) * log ((p.1 + p.2.1 + t * p.2.2) / (X + Y + t * Z))) ∧
      0 ≤ κ * (p.2.2 - Z - Z * log (p.2.2 / Z)) := fun p hp =>
    ⟨goh_nonneg hX hp.1, goh_nonneg hY hp.2.1, mul_nonneg hw.le (goh_nonneg hP (hp0 p hp)),
      mul_nonneg hκ.le (goh_nonneg hZ hp.2.2.1)⟩
  refine ⟨weightV X Y Z t w κ,
    fun p => 1 - X / p.1 + w * (1 - (X + Y + t * Z) / (p.1 + p.2.1 + t * p.2.2)),
    fun p => 1 - Y / p.2.1 + w * (1 - (X + Y + t * Z) / (p.1 + p.2.1 + t * p.2.2)),
    fun p => w * t * (1 - (X + Y + t * Z) / (p.1 + p.2.1 + t * p.2.2)) + κ * (1 - Z / p.2.2),
    ⟨fun p hp => ⟨hp.1, hp.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun p hp => ?_, fun b => ?_⟩
  · exact (((cG hX cx fun p hp => hp.1).add (cG hY cy fun p hp => hp.2.1)).add
      (continuousOn_const.mul (cG hP cp hp0))).add
        (continuousOn_const.mul (cG hZ cz fun p hp => hp.2.2.1))
  · exact (cD cx fun p hp => hp.1).add (continuousOn_const.mul dP)
  · exact (cD cy fun p hp => hp.2.1).add (continuousOn_const.mul dP)
  · exact (continuousOn_const.mul dP).add (continuousOn_const.mul (cD cz fun p hp => hp.2.2.1))
  · intro x y z x' y' z' S τ hx hy hz hD
    have d4 := hasDeriv_goh hP ((hx.add hy).add (hz.const_mul t)) (hp0 _ hD)
    refine ((((hasDeriv_goh hX hx hD.1).add (hasDeriv_goh hY hy hD.2.1)).add
      (d4.const_mul w)).add ((hasDeriv_goh hZ hz hD.2.2.1).const_mul κ)).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  · intro x y z f hD _
    obtain ⟨x0, y0, z0, hs⟩ := hD
    simp only at x0 y0 z0 hs ⊢
    obtain ⟨h1, h2⟩ := hE x y z x0 y0 z0 hs
    have key : (1 - X / x + w * (1 - (X + Y + t * Z) / (x + y + t * z)))
          * (μS * (1 - x) - ν * x + δ * z - x * f)
        + (1 - Y / y + w * (1 - (X + Y + t * Z) / (x + y + t * z))) * (x * f - (γ + μI) * y)
        + (w * t * (1 - (X + Y + t * Z) / (x + y + t * z)) + κ * (1 - Z / z))
          * (γ * y + ν * x - (δ + μR) * z)
        = (X - x * Y / y) * f + (γ + μI) * Y * (log (x / X) - y / Y + 1)
          - cityE γ δ ν μS μI μR X Y Z t w κ x y z := by
      unfold cityE
      have h5 : (1 - X / x) * (x * f) = x * f - X * f := by field_simp
      have h6 : Y / y * y = Y := div_mul_cancel₀ _ y0.ne'
      have h7 : Y * (y / Y) = y := by field_simp
      have h8 : x * Y / y * f = Y / y * (x * f) := by ring
      linear_combination (-1) * h5 + (γ + μI) * h6 + (γ + μI) * h7 - h8
    rw [key]
    refine ⟨by linarith, fun hne => ?_⟩
    have : cityE γ δ ν μS μI μR X Y Z t w κ x y z ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl, rfl⟩ := h2 h0
      exact hne rfl
    linarith [h1.lt_of_ne' this]
  · intro p hp hne
    obtain ⟨n1, n2, n3, n4⟩ := hnn p hp
    have h0 : weightV X Y Z t w κ (X, Y, Z) = 0 := by
      simp [weightV, div_self hX.ne', div_self hY.ne', div_self hZ.ne', div_self hP.ne']
    rw [h0]
    unfold weightV
    by_cases h1 : p.1 = X
    · by_cases h2 : p.2.1 = Y
      · have h3 : p.2.2 ≠ Z := fun h3 => hne (Prod.ext h1 (Prod.ext h2 h3))
        have := mul_pos hκ (goh_pos hZ hp.2.2.1 h3)
        linarith
      · have := goh_pos hY hp.2.1 h2
        linarith
    · have := goh_pos hX hp.1 h1
      linarith
  · obtain ⟨n1, n2, n3, n4⟩ := hnn p hp
    unfold weightV
    linarith
  · have hcl : IsClosed {p : ℝ × ℝ × ℝ | μS = 0 → p.1 + p.2.1 + p.2.2 = 1} := by
      by_cases h0 : μS = 0
      · simpa [h0] using isClosed_eq (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.1 + p.2.1 + p.2.2)
          continuous_const
      · simp [h0]
    refine ⟨(Icc (X * exp (-(b / X + 1))) (2 * (b + X)) ×ˢ Icc (Y * exp (-(b / Y + 1))) (2 * (b + Y))
      ×ˢ Icc (Z * exp (-(b / κ / Z + 1))) (2 * (b / κ + Z)))
        ∩ {p | μS = 0 → p.1 + p.2.1 + p.2.2 = 1}, fun p hp => ?_,
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right hcl, fun p hp hb => ?_⟩
    · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
      exact ⟨(mul_pos hX (exp_pos _)).trans_le h1.1, (mul_pos hY (exp_pos _)).trans_le h2.1,
        (mul_pos hZ (exp_pos _)).trans_le h3.1, h4⟩
    · obtain ⟨n1, n2, n3, n4⟩ := hnn p hp
      unfold weightV at hb
      have b1 : p.1 - X - X * log (p.1 / X) ≤ b := by linarith
      have b2 : p.2.1 - Y - Y * log (p.2.1 / Y) ≤ b := by linarith
      have b3 : p.2.2 - Z - Z * log (p.2.2 / Z) ≤ b / κ := by rw [le_div_iff₀' hκ]; linarith
      exact ⟨⟨⟨goh_lower hX hp.1 b1, by linarith [goh_upper hX hp.1]⟩,
        ⟨goh_lower hY hp.2.1 b2, by linarith [goh_upper hY hp.2.1]⟩,
        ⟨goh_lower hZ hp.2.2.1 b3, by linarith [goh_upper hZ hp.2.2.1]⟩⟩, hp.2.2.2⟩

end SIRS.Unified.Unordered
