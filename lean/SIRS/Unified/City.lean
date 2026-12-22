module

public import SIRS.Unified.Inequality

@[expose] public section

/-!
# One city: the function `V` can be chosen

`City.exists_weights`: for every city there are numbers `t, w, κ > 0` such that `cityE`, the
contribution of the city to `-V'`, is positive except at the equilibrium. Here

  `V = G x + G y + w * G (x + y + t * z) + κ * G z`,  `G r = r - r* - r* * log (r / r*)`.

In this file `a = μS + ν`, `r = γ + μI`, `e = δ + μR`, and `X, Y, Z` are the equilibrium values.
-/

open Real

namespace SIRS.Unified

/-- The rates of one city and an equilibrium `X, Y, Z > 0`. -/
structure City (γ δ ν μS μI μR X Y Z : ℝ) : Prop where
  γ_pos : 0 < γ
  δ_pos : 0 < δ
  ν_nonneg : 0 ≤ ν
  μS_nonneg : 0 ≤ μS
  μS_le_μI : μS ≤ μI
  μS_le_μR : μS ≤ μR
  μR_le_μI : γ < ν → μR ≤ μI
  closed : μS = 0 → μI = 0 ∧ μR = 0
  X_pos : 0 < X
  Y_pos : 0 < Y
  Z_pos : 0 < Z
  eq_z : γ * Y + ν * X = (δ + μR) * Z
  eq_x : μS + δ * Z - (μS + ν) * X = (γ + μI) * Y
  size : μS = 0 → X + Y + Z = 1

/-- The contribution of one city to `-V'`, after the infection terms have been estimated. -/
noncomputable def cityE (γ δ ν μS μI μR X Y Z t w κ x y z : ℝ) : ℝ :=
  (γ + μI) * Y * log (x / X) - (1 - X / x) * (μS + δ * z - (μS + ν) * x)
    - w * ((1 - (X + Y + t * Z) / (x + y + t * z))
      * (μS + δ * z - (μS + ν) * x - (γ + μI) * y + t * (γ * y + ν * x - (δ + μR) * z)))
    - κ * ((1 - Z / z) * (γ * y + ν * x - (δ + μR) * z))

/-- `t, w, κ` are suitable weights. -/
def GoodWeights (γ δ ν μS μI μR X Y Z t w κ : ℝ) : Prop :=
  0 < t ∧ 0 < w ∧ 0 < κ ∧ ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → (μS = 0 → x + y + z = 1) →
    0 ≤ cityE γ δ ν μS μI μR X Y Z t w κ x y z ∧
      (cityE γ δ ν μS μI μR X Y Z t w κ x y z = 0 → x = X ∧ y = Y ∧ z = Z)

variable {γ δ ν μS μI μR X Y Z : ℝ}

namespace City

/-- `cityE` in terms of the ratios. -/
theorem cityE_eq (h : City γ δ ν μS μI μR X Y Z) {t w κ x y z : ℝ} (ht : 0 < t) (hx : 0 < x)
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

theorem eq_of_ratios (h : City γ δ ν μS μI μR X Y Z) {t x y z : ℝ} (ht : 0 < t)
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
theorem goodWeights (h : City γ δ ν μS μI μR X Y Z) {t w κ : ℝ} (ht : 0 < t) (hw : 0 < w)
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

theorem ratioE_one (R χ l R' χ' l' k ξ A B p u : ℝ) :
    ratioE R χ l k ξ A B p u 1 = ratioE R' χ' l' k ξ A B p u 1 := by
  simp [ratioE]

/-- A closed city. -/
theorem exists_of_closed (h : City γ δ ν μS μI μR X Y Z) (h0 : μS = 0) :
    ∃ t w κ, GoodWeights γ δ ν μS μI μR X Y Z t w κ := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  have hν := h.ν_nonneg
  obtain ⟨hI, hR⟩ := h.closed h0
  have hsum := h.size h0
  have e1 := h.eq_z
  subst h0 hI hR
  have hD : 0 < δ * Z := mul_pos hδ hZ
  rcases le_or_gt ν γ with hνγ | hνγ
  · refine ⟨1, 1, δ * Z / γ, h.goodWeights one_pos one_pos (by positivity)
      fun x y z hx hy hz hs => ?_⟩
    have hs := hs rfl
    rw [one_mul Z, one_mul z, hsum, hs, div_one, ratioE_one _ _ _ 1 ((γ - ν) * X / γ)
      (0 - (γ - ν) * X / γ)]
    have hk : δ * Z / γ * γ * 1 / (δ * Z) = 1 := by field_simp
    rw [hk, mul_one]
    refine ratioE_slow (div_pos hx hX) (div_pos hz hZ) one_pos le_rfl
      (div_nonneg (mul_nonneg (by linarith) hX.le) hγ.le) ?_ ?_
      (div_nonneg (mul_nonneg (by linarith) hX.le) hγ.le) (by norm_num) (by positivity)
      (by rw [neg_zero]; positivity) (by simp)
    · rw [div_lt_one hγ]
      have := mul_pos hγ hY
      have := mul_pos hγ hZ
      have := mul_nonneg hν hX.le
      have : γ * (X + Y + Z) = γ := by rw [hsum, mul_one]
      linarith
    · have h1 : (γ - ν) * X / γ * (x / X) = (γ - ν) * x / γ := by field_simp
      rw [h1, div_lt_one hγ]
      have := mul_pos hγ hy
      have := mul_pos hγ hz
      have := mul_nonneg hν hx.le
      have : γ * (x + y + z) = γ := by rw [hs, mul_one]
      linarith
  · refine ⟨1, 1, δ / (δ + γ), h.goodWeights one_pos one_pos (by positivity)
      fun x y z hx hy hz hs => ?_⟩
    have hs := hs rfl
    have hgz : 0 < (δ + γ) * Z := by positivity
    have e3 : (δ + γ) * Z - (ν - γ) * X = γ := by linear_combination γ * hsum - e1
    have hs1 : 1 - (ν - γ) * X / ((δ + γ) * Z) = γ / ((δ + γ) * Z) := by
      rw [eq_div_iff hgz.ne', sub_mul, one_mul, div_mul_cancel₀ _ hgz.ne', e3]
    rw [one_mul Z, one_mul z, hsum, hs, div_one, ratioE_one _ _ _ 1 0 (-0)]
    have hk : δ / (δ + γ) * γ * 1 / (δ * Z) = 1 - (ν - γ) * X / ((δ + γ) * Z) := by
      rw [hs1]; field_simp
    have hξ : (γ - ν) * X / (γ * 1)
        = -((ν - γ) * X / ((δ + γ) * Z)) / (1 - (ν - γ) * X / ((δ + γ) * Z)) := by
      rw [hs1]; field_simp; ring
    rw [hk, hξ]
    have hs2 : 0 < γ / ((δ + γ) * Z) := by positivity
    have hs0 : 0 ≤ (ν - γ) * X / ((δ + γ) * Z) :=
      div_nonneg (mul_nonneg (by linarith) hX.le) hgz.le
    refine ratioE_fast (div_pos hx hX) (div_pos hz hZ) one_pos (by linarith) hs0 (by linarith)
      le_rfl (by linarith) ?_ (by simp)
    rw [add_zero, zero_add, div_le_div_iff₀ hgz hD]
    have h1 : 0 ≤ (ν * γ + δ * γ) * (X * Z) := by positivity
    linarith

/-- An open city where vaccination is at least as fast as recovery. -/
theorem exists_of_fast (h : City γ δ ν μS μI μR X Y Z) (h0 : 0 < μS) (hνγ : γ ≤ ν) :
    ∃ t w κ, GoodWeights γ δ ν μS μI μR X Y Z t w κ := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  have hν := h.ν_nonneg
  have hI := h.μS_le_μI
  have hR := h.μS_le_μR
  have e1 := h.eq_z
  have e2 := h.eq_x
  have hD : 0 < δ * Z := mul_pos hδ hZ
  -- the positive root `t`
  obtain ⟨t, ht, hroot⟩ : ∃ t, 0 < t ∧ γ * t ^ 2 = (γ + μI - (δ + μR)) * t + δ := by
    obtain ⟨b, hb⟩ : ∃ b, b = γ + μI - (δ + μR) := ⟨_, rfl⟩
    rw [← hb]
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
  obtain ⟨r, hr⟩ : ∃ r, r = γ + μI := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = δ + μR := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = μS + ν := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r - t * γ := ⟨_, rfl⟩
  have her : (e + t * γ) * ρ = e * r - δ * γ := by
    rw [hρ, he, hr]; linear_combination (-γ) * hroot
  have hdet : 0 < e * r - δ * γ := by
    have h1 := mul_pos hδ (h0.trans_le hI)
    have h2 := mul_pos (h0.trans_le hR) (add_pos hγ (h0.trans_le hI))
    rw [he, hr]; linarith
  have hg : 0 < e + t * γ := by rw [he]; linarith [mul_pos ht hγ]
  have hρ0 : 0 < ρ := pos_of_mul_pos_right (her ▸ hdet) hg.le
  have hf : t * e - δ - t * ρ = 0 := by rw [hρ, he, hr]; linear_combination hroot
  have hαρ : a - t * ν ≤ ρ := by
    rcases hνγ.eq_or_lt with h1 | h1
    · rw [ha, hρ, hr, h1]; linarith
    · have h2 := h.μR_le_μI h1
      have ht1 : 1 ≤ t := by
        by_contra! h3
        have h4 := mul_pos (sub_pos.2 h3) (add_pos (mul_pos hγ ht) hδ)
        have h5 := mul_nonneg (sub_nonneg.2 h2) ht.le
        linarith
      have h3 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hνγ)
      rw [ha, hρ, hr]; linarith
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
        have := mul_nonneg h0.le (add_nonneg hδ.le (h0.le.trans hR))
        have := mul_nonneg hν (h0.le.trans hR)
        linarith
      have : 0 < r := by rw [hr]; linarith
      positivity
    linarith

/-- An open city where vaccination is slower than recovery. -/
theorem exists_of_slow (h : City γ δ ν μS μI μR X Y Z) (h0 : 0 < μS) (hνγ : ν < γ) :
    ∃ t w κ, GoodWeights γ δ ν μS μI μR X Y Z t w κ := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  have hν := h.ν_nonneg
  have hI := h.μS_le_μI
  have hR := h.μS_le_μR
  have e1 := h.eq_z
  have e2 := h.eq_x
  have hD : 0 < δ * Z := mul_pos hδ hZ
  obtain ⟨r, hr⟩ : ∃ r, r = γ + μI := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = δ + μR := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = μS + ν := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have ha0 : 0 < a := by rw [ha]; linarith
  have hdet : 0 < e * r - δ * γ := by
    have h1 := mul_pos hδ (h0.trans_le hI)
    have h2 := mul_pos (h0.trans_le hR) (add_pos hγ (h0.trans_le hI))
    rw [he, hr]; linarith
  have hae : 0 ≤ a * e - δ * ν := by
    rw [ha, he]
    have := mul_nonneg h0.le (add_nonneg hδ.le (h0.le.trans hR))
    have := mul_nonneg hν (h0.le.trans hR)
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
  have hc1 : 1 ≤ c := by rw [hc, one_le_div hνγ', hr, ha]; linarith
  have hc0 : 0 < c := by linarith
  have hαρ : a - c * ν - (r - c * γ) = 0 := by linear_combination hc'
  have hfc : 0 ≤ c * e - δ - c * (r - c * γ) := by
    have h1 : c * e - δ - c * (r - c * γ)
        = δ * (c - 1) + c * (μR - μS) + ν * c * (c - 1) := by
      have : r - c * γ = a - c * ν := by linarith
      rw [this, he, ha]; ring
    rw [h1]
    have := mul_nonneg hδ.le (sub_nonneg.2 hc1)
    have := mul_nonneg hc0.le (sub_nonneg.2 hR)
    have := mul_nonneg (mul_nonneg hν hc0.le) (sub_nonneg.2 hc1)
    linarith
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

/-- **Every city has suitable weights.** -/
theorem exists_weights (h : City γ δ ν μS μI μR X Y Z) :
    ∃ t w κ, GoodWeights γ δ ν μS μI μR X Y Z t w κ := by
  rcases h.μS_nonneg.eq_or_lt with h0 | h0
  · exact h.exists_of_closed h0.symm
  rcases le_or_gt γ ν with h1 | h1
  · exact h.exists_of_fast h0 h1
  · exact h.exists_of_slow h0 h1

end City

end SIRS.Unified
