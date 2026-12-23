module

public import SIRS.VaccinatedStages.Normal

@[expose] public section

/-!
# Two infectious stages with vaccination: inequalities for `κ < 1 ≤ ν`

Here `s = g ^ 2` is the ratio of the susceptible people to the equilibrium, `1 + n` the number of
infected people, and `θ = (s - 1) / (R0 - 1)`. The derivative of the Lyapunov function contains the
quadratic form `supply`. With `p = s - 1` the inequalities hold for small `R0` (`quick_neg`,
`quick_pos`), and with `p = (s - 1) / max s 1` for `R0 ≤ 2` (`quick_low`).
-/

namespace SIRS.VaccinatedStages

/-- What the storage function and the inflow of susceptible people use up. -/
def supply (δ a w θ n y : ℝ) : ℝ :=
  ((1 + δ) * θ + δ * n) ^ 2 + (1 - w) * (δ * n ^ 2 + (δ - a) * (n * θ)) + w * (a * y ^ 2)

section

variable {δ a w θ n y : ℝ}

theorem supply_nonneg (hδ : 0 < δ) (ha : 0 ≤ a) (haδ : a ≤ δ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ supply δ a w θ n y := by
  have h1 : 0 ≤ ((1 + δ) * θ + δ * n) ^ 2 + (δ * n ^ 2 + (δ - a) * (n * θ)) := by
    rcases le_total 0 (n * θ) with h | h
    · have := mul_nonneg (sub_nonneg.2 haδ) h
      positivity
    · have h2 : ((1 + δ) * θ + δ * n) ^ 2 + (δ * n ^ 2 + (δ - a) * (n * θ))
          = (θ + δ * (θ + n) / 2) ^ 2 + (3 / 4 * δ ^ 2 + δ) * (θ + n) ^ 2 + a * -(n * θ) := by ring
      have h3 := mul_nonneg ha (neg_nonneg.2 h)
      rw [h2]; positivity
  have h2 := mul_nonneg (sub_nonneg.2 hw1) h1
  have h3 : 0 ≤ w * (((1 + δ) * θ + δ * n) ^ 2 + a * y ^ 2) := by positivity
  unfold supply
  linarith

/-- The form is not small if there are fewer infected people than at the equilibrium. -/
theorem supply_ge (hδ : 0 < δ) (ha : 0 ≤ a) (haδ : a ≤ δ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {μ : ℝ} (hθ : 0 < θ) (hμ : 0 < μ) (hy : μ ^ 2 ≤ y ^ 2) :
    a * (θ * max μ θ) ≤ supply δ a w θ (-μ) y := by
  have key : a * (θ * max μ θ) ≤ ((1 + δ) * θ + δ * -μ) ^ 2 + (δ * (-μ) ^ 2 + (δ - a) * (-μ * θ)) ∧
      a * (θ * max μ θ) ≤ ((1 + δ) * θ + δ * -μ) ^ 2 + a * μ ^ 2 := by
    rcases le_total μ θ with h | h
    · rw [max_eq_right h]
      have hd := sub_nonneg.2 h
      constructor
      · have h1 : ((1 + δ) * θ + δ * -μ) ^ 2 + (δ * (-μ) ^ 2 + (δ - a) * (-μ * θ)) - a * (θ * θ)
            = θ ^ 2 + (δ - a) * (θ * (θ - μ)) + (δ ^ 2 + δ) * (θ - μ) ^ 2 := by ring
        have h2 := mul_nonneg (sub_nonneg.2 haδ) (mul_nonneg hθ.le hd)
        have h3 : 0 ≤ θ ^ 2 + (δ ^ 2 + δ) * (θ - μ) ^ 2 := by positivity
        linarith
      · have h1 : ((1 + δ) * θ + δ * -μ) ^ 2 + a * μ ^ 2 - a * (θ * θ)
            = θ ^ 2 + 2 * ((δ - a) * (θ * (θ - μ))) + (δ ^ 2 + a) * (θ - μ) ^ 2 := by ring
        have h2 := mul_nonneg (sub_nonneg.2 haδ) (mul_nonneg hθ.le hd)
        have h3 : 0 ≤ θ ^ 2 + (δ ^ 2 + a) * (θ - μ) ^ 2 := by positivity
        linarith
    · rw [max_eq_left h]
      constructor
      · have h1 : ((1 + δ) * θ + δ * -μ) ^ 2 + (δ * (-μ) ^ 2 + (δ - a) * (-μ * θ)) - a * (θ * μ)
            = (θ + δ * (θ - μ) / 2) ^ 2 + (3 / 4 * δ ^ 2 + δ) * (θ - μ) ^ 2 - 2 * a * (θ * μ)
              + a * (θ * μ) + a * (θ * μ) := by ring
        have h2 : 0 ≤ (θ + δ * (θ - μ) / 2) ^ 2 + (3 / 4 * δ ^ 2 + δ) * (θ - μ) ^ 2 := by positivity
        linarith
      · have h1 := mul_nonneg (mul_nonneg ha hμ.le) (sub_nonneg.2 h)
        have h2 := sq_nonneg ((1 + δ) * θ + δ * -μ)
        linarith
  have h1 := mul_le_mul_of_nonneg_left key.1 (sub_nonneg.2 hw1)
  have h2 := mul_le_mul_of_nonneg_left key.2 hw0
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy ha) hw0
  unfold supply
  linarith

end

/-! ### The infections from the second stage -/

section

variable {g e v : ℝ}

theorem second_eq (he : 0 < e) (hv : 0 < v) :
    2 - g ^ 2 * v / e - e / v = 2 - 2 * g - (g * v - e) ^ 2 / (e * v) := by field_simp; ring

theorem second_le (he : 0 < e) (hv : 0 < v) : 2 - g ^ 2 * v / e - e / v ≤ 2 - 2 * g := by
  rw [second_eq he hv]
  have : 0 ≤ (g * v - e) ^ 2 / (e * v) := by positivity
  linarith

/-- `s v / e + e / v ≥ s + 1` unless `e / v` is between `1` and `s`. -/
theorem second_le' {s : ℝ} (he : 0 < e) (hv : 0 < v) (h : 0 ≤ (e - v) * (e - s * v)) :
    2 - s * v / e - e / v ≤ -(s - 1) := by
  have h1 : 2 - s * v / e - e / v = -(s - 1) - (e - v) * (e - s * v) / (e * v) := by field_simp; ring
  have h2 : 0 ≤ (e - v) * (e - s * v) / (e * v) := by positivity
  linarith

variable {δ a w θ E Y : ℝ}

/-- `s < 1`, `p = s - 1`. The last assumption holds if `1 ≤ 2 δ` or `R0 ≤ 2`. -/
theorem quick_neg (hδ : 0 < δ) (ha : 0 ≤ a) (haδ : a ≤ δ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hE : 0 < E) (hY : 0 < Y) (hEY : E + Y = 1) (hg0 : 0 ≤ g) (hg1 : g < 1) (he : 0 < e)
    (hv : 0 < v) (hθ : θ < 0) (hC : 1 ≤ 2 * δ ∨ θ ≤ g ^ 2 - 1) :
    -v * (g ^ 2 - 1) ^ 2 + ((g ^ 2 - 1) + (2 - g ^ 2 * v / e - e / v))
      - (g ^ 2 - 1) * supply δ a w θ (E * e + Y * v - 1) (v - 1) / ((1 + a) * θ) < 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - g ^ 2 := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    have := mul_pos (sub_pos.2 hg1) (by linarith : 0 < 1 + g)
    rw [hu]; linarith
  have hu1 : u ≤ 1 := by rw [hu]; linarith [sq_nonneg g]
  have hgu : g ^ 2 - 1 = -u := by rw [hu]; ring
  have hden : 0 < (1 + a) * -θ := by have := neg_pos.2 hθ; positivity
  have hS := supply_nonneg (θ := θ) (n := E * e + Y * v - 1) (y := v - 1) hδ ha haδ hw0 hw1
  have hq : (g ^ 2 - 1) * supply δ a w θ (E * e + Y * v - 1) (v - 1) / ((1 + a) * θ)
      = u * supply δ a w θ (E * e + Y * v - 1) (v - 1) / ((1 + a) * -θ) := by
    rw [hgu, ← neg_div_neg_eq]; congr 1 <;> ring
  rw [hq, neg_mul, hgu, neg_sq]
  have hu2 : 0 < u ^ 2 := by positivity
  have hS' : 0 ≤ u * supply δ a w θ (E * e + Y * v - 1) (v - 1) / ((1 + a) * -θ) := by positivity
  rcases le_or_gt v e with hve | hve
  · have h1 := second_le' (s := g ^ 2) he hv (mul_nonneg (sub_nonneg.2 hve) (by
      have := mul_nonneg hu0.le hv.le
      rw [hu] at this; linarith))
    have := mul_pos hv hu2
    linarith
  · -- the second stage is ahead
    have hT : -u + (2 - g ^ 2 * v / e - e / v) < u ^ 2 := by
      rcases hg0.eq_or_lt with h0 | h0
      · have : 0 < e / v := by positivity
        have h1 : u = 1 := by rw [hu, ← h0]; ring
        rw [← h0, h1]
        have h2 : (0 : ℝ) ^ 2 * v / e = 0 := by simp
        rw [h2]; linarith
      · have h1 := second_le (g := g) he hv
        have h2 : u ^ 2 - (-u + (2 - 2 * g)) = g * ((1 - g) ^ 2 * (2 + g)) := by rw [hu]; ring
        have h3 : 0 < g * ((1 - g) ^ 2 * (2 + g)) := by
          have := sub_pos.2 hg1
          positivity
        linarith
    rcases le_or_gt 1 v with hv1 | hv1
    · have := mul_le_mul_of_nonneg_right hv1 hu2.le
      linarith
    · have hn : E * e + Y * v - 1 ≤ v - 1 := by
        have h1 := mul_le_mul_of_nonneg_left hve.le hE.le
        have h2 : E * v + Y * v = v := by rw [← add_mul, hEY, one_mul]
        linarith
      obtain ⟨φ, hφ⟩ : ∃ φ, φ = 1 - v := ⟨_, rfl⟩
      have hφ0 : 0 < φ := by linarith
      generalize E * e + Y * v - 1 = n at *
      have hnφ : n ≤ -φ := by linarith
      obtain ⟨τ, hτ⟩ : ∃ τ, τ = -θ := ⟨_, rfl⟩
      have hτ0 : 0 < τ := by linarith
      have h1 : (1 + a) * (τ * ((1 + δ) * τ + 2 * δ * φ)) ≤ supply δ a w θ n (v - 1) := by
        have h2 : ((1 + δ) * τ + δ * φ) ^ 2 ≤ ((1 + δ) * θ + δ * n) ^ 2 := by
          have h3 : ((1 + δ) * θ + δ * n) ^ 2 = ((1 + δ) * τ + δ * -n) ^ 2 := by rw [hτ]; ring
          rw [h3]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          have := mul_le_mul_of_nonneg_left hnφ hδ.le
          linarith
        have h4 : 0 ≤ n * θ := mul_nonneg_of_nonpos_of_nonpos (by linarith) hθ.le
        have h5 : 0 ≤ (1 - w) * (δ * n ^ 2 + (δ - a) * (n * θ)) + w * (a * (v - 1) ^ 2) := by
          have := sub_nonneg.2 hw1
          have := sub_nonneg.2 haδ
          positivity
        have h6 : (1 + a) * (τ * ((1 + δ) * τ + 2 * δ * φ))
            ≤ (1 + δ) * (τ * ((1 + δ) * τ + 2 * δ * φ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h7 := sq_nonneg (δ * φ)
        unfold supply
        linarith
      have h2 : u * ((1 + δ) * τ + 2 * δ * φ)
          ≤ u * supply δ a w θ n (v - 1) / ((1 + a) * -θ) := by
        rw [le_div_iff₀ hden, ← hτ]
        have := mul_le_mul_of_nonneg_left h1 hu0.le
        linarith
      have h3 : φ * u ≤ (1 + δ) * τ + 2 * δ * φ := by
        have hφ1 : φ ≤ 1 := by linarith
        rcases hC with h | h
        · have t1 := mul_le_mul_of_nonneg_left hu1 hφ0.le
          have t2 := mul_le_mul_of_nonneg_right h hφ0.le
          have t3 : 0 ≤ (1 + δ) * τ := by positivity
          linarith
        · have t1 := mul_le_mul_of_nonneg_right hφ1 hu0.le
          have t2 : u ≤ τ := by linarith
          have t3 : 0 ≤ δ * τ + 2 * δ * φ := by positivity
          linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hu0.le
      have h5 : v = 1 - φ := by linarith
      rw [h5] at hT ⊢
      rw [h5] at h2
      linarith

/-- `1 < s`, `p = s - 1`, for `R0` that is not large. -/
theorem quick_pos (hδ : 0 < δ) (ha : 0 ≤ a) (haδ : a ≤ δ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hE : 0 < E) (hY : 0 < Y) (hEY : E + Y = 1) (hg1 : 1 < g) (he : 0 < e)
    (hv : 0 < v) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : (g - 1) * (1 + a) ≤ a * (g + 1)) :
    -v * (g ^ 2 - 1) ^ 2 + ((g ^ 2 - 1) + (2 - g ^ 2 * v / e - e / v))
      - (g ^ 2 - 1) * supply δ a w θ (E * e + Y * v - 1) (v - 1) / ((1 + a) * θ) < 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = g ^ 2 - 1 := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  have hu0 : 0 < u := by
    have := mul_pos (sub_pos.2 hg1) (by linarith : 0 < 1 + g)
    rw [hu]; linarith
  have hS := supply_nonneg (θ := θ) (n := E * e + Y * v - 1) (y := v - 1) hδ ha haδ hw0 hw1
  have hden : 0 < (1 + a) * θ := by positivity
  rw [neg_mul, ← hu]
  have hu2 : 0 < u ^ 2 := by positivity
  have hS' : 0 ≤ u * supply δ a w θ (E * e + Y * v - 1) (v - 1) / ((1 + a) * θ) := by positivity
  have hvu := mul_pos hv hu2
  by_cases hve : 0 ≤ (e - v) * (e - g ^ 2 * v)
  · have h1 := second_le' (s := g ^ 2) he hv hve
    linarith
  · push Not at hve
    -- now `e` is between `v` and `s v`
    have h1 : v < e ∧ e < g ^ 2 * v := by
      have h2 : v ≤ g ^ 2 * v := le_mul_of_one_le_left hv.le (by linarith)
      constructor
      · by_contra! h3
        have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h3) (sub_nonpos.2 (h3.trans h2))
        linarith
      · by_contra! h3
        have := mul_nonneg (sub_nonneg.2 (h2.trans h3)) (sub_nonneg.2 h3)
        linarith
    obtain ⟨h1, h2⟩ := h1
    have hT := second_le (g := g) he hv
    have hsq : u + (2 - 2 * g) = (g - 1) ^ 2 := by rw [hu]; ring
    have hMl : v ≤ E * e + Y * v := by
      have h3 := mul_le_mul_of_nonneg_left h1.le hE.le
      have h4 : E * v + Y * v = v := by rw [← add_mul, hEY, one_mul]
      linarith
    have hMu : E * e + Y * v ≤ g ^ 2 * v := by
      have h3 := mul_le_mul_of_nonneg_left h2.le hE.le
      have h4 : E * (g ^ 2 * v) + Y * (g ^ 2 * v) = g ^ 2 * v := by rw [← add_mul, hEY, one_mul]
      have h5 := mul_le_mul_of_nonneg_left (h1.le.trans h2.le) hY.le
      linarith
    have hM0 : 0 < E * e + Y * v := by positivity
    generalize E * e + Y * v = M at *
    have hbig : (g - 1) ^ 2 < u ^ 2 / g ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have h3 : u ^ 2 - (g - 1) ^ 2 * g ^ 2 = (g - 1) ^ 2 * (2 * g + 1) := by rw [hu]; ring
      have h4 : 0 < (g - 1) ^ 2 * (2 * g + 1) := by
        have := sub_pos.2 hg1
        positivity
      linarith
    have hvM : M * (u ^ 2 / g ^ 2) ≤ v * u ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hMu hu2.le
      linarith
    rcases le_or_gt 1 M with hM1 | hM1
    · have := mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ u ^ 2 / g ^ 2)
      linarith
    · obtain ⟨μ, hμ⟩ : ∃ μ, μ = 1 - M := ⟨_, rfl⟩
      have hμ0 : 0 < μ := by linarith
      have hμ1 : μ < 1 := by linarith
      have h3 : M - 1 = -μ := by linarith
      rw [h3] at hS' ⊢
      have h4 := supply_ge (y := v - 1) hδ ha haδ hw0 hw1 hθ hμ0 (by
        have : (v - 1) ^ 2 = (1 - v) ^ 2 := by ring
        rw [this]
        exact pow_le_pow_left₀ hμ0.le (by linarith) 2)
      obtain ⟨l, hl⟩ : ∃ l, l = max μ θ := ⟨_, rfl⟩
      rw [← hl] at h4
      have hl0 : 0 < l := hl ▸ lt_max_of_lt_left hμ0
      have hl1 : l ≤ 1 := hl ▸ max_le hμ1.le hθ1
      have hlμ : μ ≤ l := hl ▸ le_max_left _ _
      have h5 : l * (g - 1) ^ 2 ≤ u * supply δ a w θ (-μ) (v - 1) / ((1 + a) * θ) := by
        rw [le_div_iff₀ hden]
        have h6 := mul_le_mul_of_nonneg_left h4 hu0.le
        have h7 := mul_le_mul_of_nonneg_left hC
          (by have := sub_pos.2 hg1; positivity : 0 ≤ l * θ * (g - 1))
        have h8 : u * (a * (θ * l)) = l * θ * (g - 1) * (a * (g + 1)) := by rw [hu]; ring
        linarith
      have h6 := mul_le_mul_of_nonneg_right (by linarith : 1 - l ≤ M)
        (by positivity : 0 ≤ u ^ 2 / g ^ 2)
      have h7 := mul_le_mul_of_nonneg_left hbig.le (sub_nonneg.2 hl1)
      rcases hl1.eq_or_lt with h8 | h8
      · -- `l = 1`
        have h9 : 0 < M * (u ^ 2 / g ^ 2) := by positivity
        rw [h8] at h5
        linarith
      · have h9 := mul_lt_mul_of_pos_left hbig (sub_pos.2 h8)
        linarith

/-- `1 < s`, `p = (s - 1) / s`, for `R0 ≤ 2`. -/
theorem quick_low (hδ : 0 < δ) (ha : 0 ≤ a) (haδ : a ≤ δ) (ha1 : a ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {n y : ℝ} (hg1 : 1 < g) (hg2 : g ^ 2 ≤ 2) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθu : g ^ 2 - 1 ≤ θ) :
    2 - 2 * g + (g ^ 2 - 1) / g ^ 2 * (1 - ((1 + δ) * θ + δ * n))
      - ((g ^ 2 - 1) * supply δ a w θ n y / ((1 + a) * θ)
        - (g ^ 2 - 1) * ((1 + δ) * θ + δ * n)) < 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = g ^ 2 - 1 := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  have hu0 : 0 < u := by
    have := mul_pos (sub_pos.2 hg1) (by linarith : 0 < 1 + g)
    rw [hu]; linarith
  obtain ⟨q, hq⟩ : ∃ q, q = u / g ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hug : u = q * g ^ 2 := by rw [hq]; field_simp
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + δ) * θ + δ * n := ⟨_, rfl⟩
  have hden : 0 < (1 + a) * θ := by positivity
  -- the two extreme values of `w`
  have k1 : 0 < D ^ 2 + (1 + a) * θ * q * (1 / 2 - D) := by
    obtain ⟨c, hc⟩ : ∃ c, c = (1 + a) * θ * q := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    have c1 : c ≤ 1 := by
      have h1 : (1 + a) * θ ≤ 2 * 1 := mul_le_mul (by linarith) hθ1 hθ.le (by norm_num)
      have h2 := mul_le_mul h1 hq1 hq0.le (by norm_num)
      rw [hc]; linarith
    have h1 : D ^ 2 + c * (1 / 2 - D) = (D - c / 2) ^ 2 + c * (2 - c) / 4 := by ring
    rw [← hc, h1]
    have : 0 < 2 - c := by linarith
    positivity
  have k0 : 0 < D ^ 2 + (δ * n ^ 2 + (δ - a) * (n * θ)) + (1 + a) * θ * q * (1 / 2 - D) := by
    obtain ⟨d, hd⟩ : ∃ d, d = θ + n := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = δ - a - (1 + a) * q * δ := ⟨_, rfl⟩
    have hq2 : (1 + a) * q ≤ 1 := by
      have := mul_le_mul (by linarith : 1 + a ≤ 2) hq1 hq0.le (by norm_num)
      linarith
    have c2 : c ^ 2 ≤ δ ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · have := mul_le_mul_of_nonneg_right hq2 hδ.le
        rw [hc]; linarith
      · have : 0 ≤ (1 + a) * q * δ := by positivity
        rw [hc]; linarith
    have h1 : D ^ 2 + (δ * n ^ 2 + (δ - a) * (n * θ)) + (1 + a) * θ * q * (1 / 2 - D)
        = (δ * d + c * θ / (2 * δ)) ^ 2 + δ * d ^ 2 + θ ^ 2 * (1 / 4 - c ^ 2 / (4 * δ ^ 2))
          + ((1 + a) * (θ ^ 2 * (1 - q)) - θ ^ 2 / 4) + (1 + a) * θ * q / 2 := by
      have hn : n = d - θ := by rw [hd]; ring
      rw [hD, hn, hc]
      field_simp
      ring
    have h2 : 0 ≤ 1 / 4 - c ^ 2 / (4 * δ ^ 2) := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : 0 ≤ (1 + a) * (θ ^ 2 * (1 - q)) - θ ^ 2 / 4 := by
      have h4 : 1 * (θ ^ 2 * (1 / 2)) ≤ (1 + a) * (θ ^ 2 * (1 - q)) := by
        gcongr
        · linarith
        · linarith
      have := sq_nonneg θ
      linarith
    rw [h1]
    positivity
  have hW : 0 < supply δ a w θ n y + (1 + a) * θ * q * (1 / 2 - D) := by
    have h1 := mul_nonneg (sub_nonneg.2 hw1) k0.le
    have h2 := mul_nonneg hw0 k1.le
    have h3 : 0 ≤ w * (a * y ^ 2) := by positivity
    have h4 : supply δ a w θ n y + (1 + a) * θ * q * (1 / 2 - D)
        = (1 - w) * (D ^ 2 + (δ * n ^ 2 + (δ - a) * (n * θ)) + (1 + a) * θ * q * (1 / 2 - D))
          + w * (D ^ 2 + (1 + a) * θ * q * (1 / 2 - D)) + w * (a * y ^ 2) := by
      unfold supply; rw [hD]; ring
    rw [h4]
    rcases hw0.eq_or_lt with h | h
    · rw [← h] at h1 h2 h3 ⊢; linarith
    · have := mul_pos h k1
      linarith
  have h1 : u * (q * (D - 1 / 2)) < u * supply δ a w θ n y / ((1 + a) * θ) := by
    rw [lt_div_iff₀ hden]
    have := mul_pos hu0 hW
    linarith
  -- the part without `D`
  have h2 : 2 - 2 * g + q + u * q / 2 ≤ 0 := by
    have h3 : g ^ 2 * (2 - 2 * g + q + u * q / 2)
        = -((g - 1) ^ 2 * (2 * g + 1 - (g + 1) ^ 2 / 2)) := by
      have : g ^ 2 * q = u := by rw [hug]; ring
      have h4 : g ^ 2 * (2 - 2 * g + q + u * q / 2)
        = g ^ 2 * (2 - 2 * g) + g ^ 2 * q + u * (g ^ 2 * q) / 2 := by ring
      rw [h4, this, hu]; ring
    have h4 : 0 ≤ 2 * g + 1 - (g + 1) ^ 2 / 2 := by linarith
    have h5 : 0 ≤ (g - 1) ^ 2 * (2 * g + 1 - (g + 1) ^ 2 / 2) := by positivity
    exact nonpos_of_mul_nonpos_right (by linarith) (by positivity : 0 < g ^ 2)
  rw [← hu, ← hq, ← hD]
  have h3 : q * (1 - D) + u * D = q + u * (q * D) := by
    have : u = q + u * q := by linear_combination hug - q * hu
    linear_combination D * this
  linarith

end

end SIRS.VaccinatedStages
