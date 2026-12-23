module

public import SIRS.Unordered.Scalar

@[expose] public section

/-!
# Fewer immune people than at the equilibrium: the inequality for one city

Everything here is about real numbers. The mean duration of an infection is `1`. Notation:

* `s = x / x*`, and `z = z* (1 - q)` with `0 < q < 1`;
* `n = ν x*`, `δ z* = 1 + n`, so `D := n (s - 1) + (1 + n) q` is the drift `1 - (x' + J)`;
* `N = 1 - ℓ (s - 1) + (1 + n) q / δ` is the number of infected people, `ℓ = x*`;
* the slope of the storage function at `z` is `- c q / (1 - q)`.

`deficit c` is the lower bound of the plain-text proof for the loss in this city
(`verallgemeinerung/impfung-netz-langsam/SATZ.md`, (3)). The number `c` is `c₀` while `(1 + n) q ≤ 1` and
`1 - (1 - c₀) (1 - q) / (n q)` beyond that. (The plain-text proof uses `1` there, which makes the slope
jump.) `deficit_pos` is the result.

For `0 ≤ 1 - s < q` this is the step that the plain-text proof calls the most delicate one. The
argument here is shorter: `M₁ M₂` is concave in `1 - c₀`, so only `c₀ = 1` and `c₀ = 0` need a proof.
-/

namespace SIRS.VaccinatedNetwork

open Real

/-- The lower bound for the loss of a city with a deficit of immune people. -/
noncomputable def deficit (n q c s N : ℝ) : ℝ :=
  -((s - 1) / s + c * q / (1 - q)) * (1 - n * (s - 1) - (1 + n) * q) + log s
    + log (1 + c * q / (1 - q) * N)

/-- If `α, B ≥ 0`, the product `(1 - g α) (A + g B)` is concave in `g`. -/
theorem concave_product {α A B C g : ℝ} (hα : 0 ≤ α) (hB : 0 ≤ B) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (h0 : C ≤ A) (h1 : C ≤ (1 - α) * (A + B)) : C ≤ (1 - g * α) * (A + g * B) := by
  have e : (1 - g * α) * (A + g * B)
      = (1 - g) * A + g * ((1 - α) * (A + B)) + g * (1 - g) * (α * B) := by ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hg1)
  have h3 := mul_le_mul_of_nonneg_left h1 hg0
  have h4 := mul_nonneg (mul_nonneg hg0 (sub_nonneg.2 hg1)) (mul_nonneg hα hB)
  linarith

/-- `0 ≤ w ≤ q` and `(1 + n) q ≤ 1`. -/
theorem product_small {q w n g : ℝ} (hq1 : q < 1) (hw0 : 0 ≤ w) (hwq : w ≤ q)
    (hn : 0 ≤ n) (hnq : (1 + n) * q ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    1 - q ≤ (1 - g * q + (1 + n) * q * (g * w))
      * ((1 - q) + n * (q - w) ^ 2 + g * (q * (1 - w) - n * q * (q - w))) := by
  have hq0 : 0 ≤ q := hw0.trans hwq
  have hε : 0 ≤ q - w := sub_nonneg.2 hwq
  have hnε := mul_nonneg hn hε
  have h1 : n * (q - w) ≤ 1 - w := by nlinarith [mul_nonneg hn hw0]
  have hB : 0 ≤ q * (1 - w) - n * q * (q - w) := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 h1)]
  have hA : 1 - q ≤ (1 - q) + n * (q - w) ^ 2 := by nlinarith [mul_nonneg hnε hε]
  have e : 1 - g * q + (1 + n) * q * (g * w) = 1 - g * (q - (1 + n) * q * w) := by ring
  rw [e]
  rcases le_total 0 (q - (1 + n) * q * w) with hα | hα
  · refine concave_product hα hB hg0 hg1 hA ?_
    -- `g = 1`
    have e2 : (1 - (q - (1 + n) * q * w)) * ((1 - q) + n * (q - w) ^ 2
          + (q * (1 - w) - n * q * (q - w))) - (1 - q)
        = w * ((1 + n) * q ^ 2 * (1 - w) + n * (1 - q) * w
          - (w * (q - w) * (n * q) + w * (n * (q - w)) * (n * q))) := by ring
    have h2 : n * q ≤ 1 - q := by linarith
    have h3 : w * (q - w) * (n * q) ≤ q ^ 2 * (1 - w) := by
      have k1 : w * (q - w) * (n * q) ≤ w * (q - w) * (1 - q) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hw0 hε)
      have k2 : w * (q - w) ≤ q * q := mul_le_mul hwq (by linarith) hε hq0
      have k3 : w * (q - w) * (1 - q) ≤ q * q * (1 - w) :=
        mul_le_mul k2 (by linarith) (by linarith) (mul_nonneg hq0 hq0)
      linarith
    have h4 : w * (n * (q - w)) * (n * q) ≤ n * (1 - q) * w := by
      have k1 : w * (n * (q - w)) * (n * q) ≤ w * (n * (q - w)) * (1 - q) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hw0 hnε)
      have k2 := mul_le_mul_of_nonneg_left (by linarith : q - w ≤ 1)
        (mul_nonneg (mul_nonneg hw0 hn) (by linarith : 0 ≤ 1 - q))
      linarith
    have h5 : 0 ≤ n * q ^ 2 * (1 - w) := by
      have : 0 ≤ 1 - w := by linarith
      positivity
    have h6 := mul_nonneg hw0 (by linarith : 0 ≤ (1 + n) * q ^ 2 * (1 - w) + n * (1 - q) * w
          - (w * (q - w) * (n * q) + w * (n * (q - w)) * (n * q)))
    linarith
  · have h2 : 1 ≤ 1 - g * (q - (1 + n) * q * w) := by nlinarith
    have h3 := mul_nonneg hg0 hB
    have h4 := mul_le_mul h2 (by linarith : 1 - q ≤ (1 - q) + n * (q - w) ^ 2
      + g * (q * (1 - w) - n * q * (q - w))) (by linarith) (by linarith)
    linarith

/-- `0 ≤ w` and `1 ≤ (1 + n) q`, in the variables `y = (1 - q) / n` and `t = (q - w) / y`. -/
theorem product_large {n y t g : ℝ} (hn : 0 < n) (hy : 0 < y) (ht : 0 ≤ t)
    (hy1 : (1 + n) * y ≤ 1) (hw : y * (n + t) ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    n ≤ (1 - g * (y - (1 - y * (n + t)))) * (n + t ^ 2 + g * (y * (n + t) * (1 - t))) := by
  have hnt : 0 < n + t := by linarith
  have hy2 : y ≤ 1 := by nlinarith [mul_pos hn hy]
  rcases le_total t 1 with h1 | h1
  · have hB : 0 ≤ y * (n + t) * (1 - t) := mul_nonneg (by positivity) (by linarith)
    have hA : n ≤ n + t ^ 2 := by nlinarith [sq_nonneg t]
    rcases le_total 0 (y - (1 - y * (n + t))) with hα | hα
    · refine concave_product hα hB hg0 hg1 hA ?_
      -- concave in `y`, so only `y = 0` and `y = 1 / (1 + n)` matter
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + n) * y := ⟨_, rfl⟩
      have hY0 : 0 ≤ Y := by rw [hY]; positivity
      have hyY : y = Y / (1 + n) := by rw [hY]; field_simp
      rw [← hY] at hy1
      have e : (1 - (y - (1 - y * (n + t)))) * (n + t ^ 2 + y * (n + t) * (1 - t)) - n
          = (1 - Y) * (n + 2 * t ^ 2)
            + Y * ((n ^ 2 * (1 - t) ^ 2 + n * ((1 - t) * (1 - t + t ^ 2)) + t * (1 - t))
              / (1 + n) ^ 2)
            + Y * (1 - Y) * ((1 + n + t) * ((n + t) * (1 - t)) / (1 + n) ^ 2) := by
        rw [hyY]
        field_simp
        ring
      have k1 : 0 ≤ 1 - t := by linarith
      have k2 : 0 ≤ 1 - Y := by linarith
      have k3 : 0 ≤ (1 - Y) * (n + 2 * t ^ 2)
            + Y * ((n ^ 2 * (1 - t) ^ 2 + n * ((1 - t) * (1 - t + t ^ 2)) + t * (1 - t))
              / (1 + n) ^ 2)
            + Y * (1 - Y) * ((1 + n + t) * ((n + t) * (1 - t)) / (1 + n) ^ 2) := by positivity
      linarith
    · have h2 : 1 ≤ 1 - g * (y - (1 - y * (n + t))) := by nlinarith
      have h3 := mul_nonneg hg0 hB
      nlinarith
  · -- `t ≥ 1`
    obtain ⟨p, hp⟩ : ∃ p, p = y * (n + t) := ⟨_, rfl⟩
    have hp0 : 0 ≤ p := by rw [hp]; positivity
    rw [← hp] at hw ⊢
    have hyp : y = p / (n + t) := by rw [hp]; field_simp
    have k1 : g * (y - (1 - p)) ≤ y := by
      rcases le_total 0 (y - (1 - p)) with h | h
      · nlinarith
      · nlinarith
    have k2 : 1 - 1 / (n + t) ≤ 1 - g * (y - (1 - p)) := by
      have : y ≤ 1 / (n + t) := by
        rw [hyp]; exact div_le_div_of_nonneg_right hw hnt.le
      linarith
    have k3 : n + t ^ 2 - t + 1 ≤ n + t ^ 2 + g * (p * (1 - t)) := by
      have : g * p ≤ 1 := by nlinarith
      nlinarith
    have k4 : 0 ≤ 1 - 1 / (n + t) := by
      rw [sub_nonneg, div_le_one hnt]; linarith
    have k5 : 0 ≤ n + t ^ 2 - t + 1 := by nlinarith
    refine le_trans ?_ (mul_le_mul k2 k3 k5 (k4.trans k2))
    have e : (1 - 1 / (n + t)) * (n + t ^ 2 - t + 1) - n
        = (n * (t * (t - 1)) + (t - 1) * (t ^ 2 - t + 1)) / (n + t) := by
      field_simp
      ring
    have k6 : 0 ≤ t - 1 := by linarith
    have k7 : 0 ≤ t ^ 2 - t + 1 := by nlinarith
    have : 0 ≤ (n * (t * (t - 1)) + (t - 1) * (t ^ 2 - t + 1)) / (n + t) := by positivity
    linarith

/-- The logarithms are replaced by `log X ≥ 1 - 1 / X`. -/
theorem deficit_pos_of_product {n q c s N : ℝ} (hq1 : q < 1) (hs : 0 < s)
    (hM : 0 < (1 - q) + c * q * N)
    (h : 1 - q < ((1 - q) + c * q * N)
        * (1 + (s - 1) * (n * (s - 1) + (1 + n) * q)
          - s * (c * q / (1 - q)) * (1 - n * (s - 1) - (1 + n) * q)) ∨
      (1 - q ≤ ((1 - q) + c * q * N)
        * (1 + (s - 1) * (n * (s - 1) + (1 + n) * q)
          - s * (c * q / (1 - q)) * (1 - n * (s - 1) - (1 + n) * q)) ∧
        s * (1 + c * q / (1 - q) * N) ≠ 1)) : 0 < deficit n q c s N := by
  have hζ : 0 < 1 - q := by linarith
  obtain ⟨M, hMdef⟩ : ∃ M, M = (1 - q) + c * q * N := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = 1 + (s - 1) * (n * (s - 1) + (1 + n) * q)
          - s * (c * q / (1 - q)) * (1 - n * (s - 1) - (1 + n) * q) := ⟨_, rfl⟩
  rw [← hMdef] at hM h
  rw [← hM'] at h
  have e1 : 1 + c * q / (1 - q) * N = M / (1 - q) := by rw [hMdef]; field_simp
  have hX : 0 < s * (M / (1 - q)) := by positivity
  have e2 : deficit n q c s N
      = (M' - (1 - q) / M) / s
        + (log (s * (M / (1 - q))) - (1 - 1 / (s * (M / (1 - q))))) := by
    unfold deficit
    rw [e1, log_mul hs.ne' (div_pos hM hζ).ne', hM']
    field_simp
    ring
  rw [e2]
  have h1 : ∀ X : ℝ, 0 < X → 1 - 1 / X ≤ log X := fun X hX => by
    have := log_le_sub_one_of_pos (inv_pos.2 hX)
    rw [log_inv] at this
    rw [one_div]
    linarith
  rcases h with h | ⟨h, hne⟩
  · have h2 : 0 < (M' - (1 - q) / M) / s := by
      refine div_pos (sub_pos.2 ?_) hs
      rw [div_lt_iff₀ hM]
      linarith
    linarith [h1 _ hX]
  · have h2 : 0 ≤ (M' - (1 - q) / M) / s := by
      refine div_nonneg (sub_nonneg.2 ?_) hs.le
      rw [div_le_iff₀ hM]
      linarith
    rw [e1] at hne
    have h3 := log_lt_sub_one_of_pos (inv_pos.2 hX) (inv_ne_one.2 hne)
    rw [log_inv] at h3
    rw [one_div]
    linarith

/-- The numbers of a city with `ν ≤ 1` that enter here. `ℓ = x*`, `R = 1 / x*` in the old units. -/
structure DeficitData (δ n ℓ R c₀ : ℝ) : Prop where
  δ_pos : 0 < δ
  n_nonneg : 0 ≤ n
  ℓ_pos : 0 < ℓ
  R_pos : 0 < R
  c₀_pos : 0 < c₀
  c₀_le : c₀ ≤ 1
  /-- the definition of `c₀` -/
  c₀_eq : c₀ * ℓ * R = 1 + n
  /-- `g₀ ≤ K` in the plain-text proof -/
  gap_le : 1 - c₀ ≤ c₀ / δ + 1 / R
  /-- `x* (ν + δ) ≤ x* (1 + δ)` -/
  c₀_le' : c₀ + (1 + n) / R ≤ 1 + n

namespace DeficitData

variable {δ n ℓ R c₀ : ℝ}

/-- `c₀ (N - 1)` for `w = 1 - s ≥ 0`. -/
theorem gain_eq (h : DeficitData δ n ℓ R c₀) (q w : ℝ) :
    c₀ * (ℓ * w + (1 + n) * q / δ) = (1 + n) * (w / R + c₀ / δ * q) := by
  have h1 : c₀ * ℓ = (1 + n) / R := by rw [eq_div_iff h.R_pos.ne']; exact h.c₀_eq
  calc c₀ * (ℓ * w + (1 + n) * q / δ) = c₀ * ℓ * w + (1 + n) * (c₀ / δ * q) := by ring
    _ = _ := by rw [h1]; ring

/-- `0 ≤ w < q`: the first factor, for every `c ≥ c₀`. -/
theorem factor_gt (h : DeficitData δ n ℓ R c₀) {q w c : ℝ} (hw0 : 0 ≤ w) (hwq : w < q)
    (hc : c₀ ≤ c) :
    1 - (1 - c) * q + (1 + n) * q * ((1 - c₀) * w)
      < (1 - q) + c * q * (1 + ℓ * w + (1 + n) * q / δ) := by
  have hq : 0 < q := hw0.trans_lt hwq
  have hδ := h.δ_pos
  have hR := h.R_pos
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have h1 : 0 < c₀ / δ := div_pos h.c₀_pos hδ
  have h2 : (1 - c₀) * w < w / R + c₀ / δ * q := by
    have k1 := mul_le_mul_of_nonneg_right h.gap_le hw0
    have k2 := mul_lt_mul_of_pos_left hwq h1
    have k3 : 1 / R * w = w / R := by ring
    linarith
  have h3 : 0 ≤ ℓ * w + (1 + n) * q / δ := by positivity
  have h4 := mul_le_mul_of_nonneg_right hc h3
  rw [h.gain_eq] at h4
  have h5 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < (1 + n) * q)
  have h6 := mul_le_mul_of_nonneg_left h4 hq.le
  linarith

/-- `w = 1 - s ≥ q`, for every `c` between `c₀` and `1`. -/
theorem deficit_pos_of_ge (h : DeficitData δ n ℓ R c₀) {q s c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hs : 0 < s) (hsq : s ≤ 1 - q) (hc : c₀ ≤ c) (hc1 : c ≤ 1) :
    0 < deficit n q c s (1 - ℓ * (s - 1) + (1 + n) * q / δ) := by
  have hδ := h.δ_pos
  have hR := h.R_pos
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have hc0 := h.c₀_pos.trans_le hc
  have hζ : 0 < 1 - q := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 1 - ℓ * (s - 1) + (1 + n) * q / δ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (1 - q) + c * q * N := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - c := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by linarith
  -- `G = c₀ (ℓ + (1 + n) / δ)`
  obtain ⟨G, hG⟩ : ∃ G, G = c₀ * (ℓ * 1 + (1 + n) * 1 / δ) := ⟨_, rfl⟩
  have hG1 : g ≤ G := by
    rw [hG, h.gain_eq]
    have k1 := h.gap_le
    have k2 : 0 < 1 / R + c₀ / δ := by have := h.c₀_pos; positivity
    nlinarith
  have hG0 : g ^ 2 < G := by
    have k1 : 0 < G := by rw [hG]; have := h.c₀_pos; positivity
    rcases hg0.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using k1
    · nlinarith
  have hMG : 1 - g * q + q ^ 2 * G ≤ M := by
    have k1 : q * (ℓ * 1 + (1 + n) * 1 / δ) ≤ N - 1 := by
      rw [hN]
      have := mul_le_mul_of_nonneg_left (by linarith : q ≤ 1 - s) hℓ.le
      have e : q * (ℓ * 1 + (1 + n) * 1 / δ) = ℓ * q + (1 + n) * q / δ := by ring
      rw [e]
      linarith
    have k2 : 0 ≤ ℓ * 1 + (1 + n) * 1 / δ := by positivity
    have k3 := mul_le_mul_of_nonneg_right hc (mul_nonneg hq0.le k2)
    have k4 := mul_le_mul_of_nonneg_left k1 hc0.le
    have k5 := mul_le_mul_of_nonneg_left (k3.trans k4) hq0.le
    rw [hM, hG, hg]
    linarith
  have hM0 : 0 < M := by
    have : 0 < 1 - g * q := by nlinarith
    have : 0 ≤ q ^ 2 * G := mul_nonneg (sq_nonneg q) ((sq_nonneg g).trans hG0.le)
    linarith
  have hprod : 1 < (1 + g * q) * M := by
    have k1 := mul_le_mul_of_nonneg_left hMG (by positivity : 0 ≤ 1 + g * q)
    have k2 := mul_pos (pow_pos hq0 2) (sub_pos.2 hG0)
    have k3 : 0 ≤ g * q * (q ^ 2 * G) := by
      have : 0 ≤ G := (sq_nonneg g).trans hG0.le
      positivity
    linarith
  have hlog : 1 - 1 / M ≤ log M := by
    have := log_le_sub_one_of_pos (inv_pos.2 hM0)
    rw [log_inv] at this
    rw [one_div]
    linarith
  have hg1 : 1 / M < 1 + g * q := by rwa [div_lt_iff₀ hM0]
  have hh := hfun_nonneg (div_pos hζ hs)
  -- the remaining term
  have hη : 0 ≤ n * ((1 - q - s) * ((1 - s) / s - c * q / (1 - q))) := by
    refine mul_nonneg hn (mul_nonneg (by linarith) (sub_nonneg.2 ?_))
    rw [div_le_div_iff₀ hζ hs]
    have k1 : c * q ≤ 1 - s := by nlinarith
    exact mul_le_mul k1 hsq hs.le (by linarith)
  have e : deficit n q c s N = hfun ((1 - q) / s) + g * q
      + n * ((1 - q - s) * ((1 - s) / s - c * q / (1 - q))) + log M := by
    have e1 : 1 + c * q / (1 - q) * N = M / (1 - q) := by rw [hM]; field_simp
    unfold deficit hfun
    rw [e1, log_div hM0.ne' hζ.ne', log_div hζ.ne' hs.ne', hg]
    field_simp
    ring
  rw [← hN, e]
  linarith

/-- `0 ≤ 1 - s < q` and `(1 + n) q ≤ 1`: **the most delicate case.** -/
theorem deficit_pos_small (h : DeficitData δ n ℓ R c₀) {q s : ℝ} (hq1 : q < 1) (hs1 : s ≤ 1)
    (hsq : 1 - q < s) (hb : (1 + n) * q ≤ 1) :
    0 < deficit n q c₀ s (1 - ℓ * (s - 1) + (1 + n) * q / δ) := by
  have hn := h.n_nonneg
  have hζ : 0 < 1 - q := by linarith
  have hs : 0 < s := hζ.trans hsq
  have hc := h.c₀_pos
  have h1 := h.factor_gt (w := 1 - s) (by linarith) (by linarith : 1 - s < q) le_rfl
  have hN : 1 - ℓ * (s - 1) + (1 + n) * q / δ = 1 + ℓ * (1 - s) + (1 + n) * q / δ := by ring
  rw [hN]
  have h2 := product_small (g := 1 - c₀) hq1 (by linarith : 0 ≤ 1 - s) (by linarith : 1 - s ≤ q)
    hn hb (by linarith [h.c₀_le]) (by linarith)
  -- the second factor
  have h3 : (1 - q) + n * (q - (1 - s)) ^ 2
        + (1 - c₀) * (q * (1 - (1 - s)) - n * q * (q - (1 - s)))
      ≤ 1 + (s - 1) * (n * (s - 1) + (1 + n) * q)
          - s * (c₀ * q / (1 - q)) * (1 - n * (s - 1) - (1 + n) * q) := by
    have e : 1 + (s - 1) * (n * (s - 1) + (1 + n) * q)
          - s * (c₀ * q / (1 - q)) * (1 - n * (s - 1) - (1 + n) * q)
        = (1 - q) + n * (q - (1 - s)) ^ 2
          + (1 - c₀) * (q * (1 - (1 - s)) - n * q * (q - (1 - s)))
          + n * (q - (1 - s)) ^ 2 * (c₀ * q / (1 - q)) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ n * (q - (1 - s)) ^ 2 * (c₀ * q / (1 - q)) := by
      have : 0 < q := by linarith
      positivity
    linarith
  have h4 : 0 < 1 - (1 - c₀) * q + (1 + n) * q * ((1 - c₀) * (1 - s)) := by
    have k1 := h.c₀_le
    have : 0 ≤ (1 + n) * q * ((1 - c₀) * (1 - s)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have h5 : 0 < (1 - q) + n * (q - (1 - s)) ^ 2
        + (1 - c₀) * (q * (1 - (1 - s)) - n * q * (q - (1 - s))) := by
    by_contra! h6
    have := mul_nonpos_of_nonneg_of_nonpos h4.le h6
    linarith
  refine deficit_pos_of_product hq1 hs (h4.trans h1) (Or.inl ?_)
  exact h2.trans_lt (mul_lt_mul h1 h3 h5 (h4.trans h1).le)

/-- `0 ≤ 1 - s < q` and `1 ≤ (1 + n) q`. -/
theorem deficit_pos_large (h : DeficitData δ n ℓ R c₀) {q s : ℝ} (hn : 0 < n) (hq1 : q < 1)
    (hs1 : s ≤ 1) (hsq : 1 - q < s) (hb : 1 ≤ (1 + n) * q) :
    0 < deficit n q (1 - (1 - c₀) * (1 - q) / (n * q)) s
      (1 - ℓ * (s - 1) + (1 + n) * q / δ) := by
  have hζ : 0 < 1 - q := by linarith
  have hs : 0 < s := hζ.trans hsq
  have hq0 : 0 < q := by linarith
  have hc := h.c₀_pos
  have hc1 := h.c₀_le
  obtain ⟨c, hcdef⟩ : ∃ c, c = 1 - (1 - c₀) * (1 - q) / (n * q) := ⟨_, rfl⟩
  have hcc : c₀ ≤ c := by
    have k1 : (1 - q) / (n * q) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have k2 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 - c₀)
    rw [hcdef, mul_div_assoc]
    linarith
  have h1 := h.factor_gt (w := 1 - s) (by linarith) (by linarith : 1 - s < q) hcc
  have hN : 1 - ℓ * (s - 1) + (1 + n) * q / δ = 1 + ℓ * (1 - s) + (1 + n) * q / δ := by ring
  rw [hN, ← hcdef]
  -- the variables of `product_large`
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - q) / n := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hqy : q = 1 - n * y := by rw [hy]; field_simp; ring
  obtain ⟨t, ht⟩ : ∃ t, t = (q - (1 - s)) / y := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) hy0.le
  have hst : 1 - s = 1 - y * (n + t) := by
    have : y * t = q - (1 - s) := by rw [ht]; field_simp
    linarith
  have h2 := product_large (g := 1 - c₀) hn hy0 ht0 (by nlinarith) (by linarith) (by linarith)
    (by linarith)
  have hg : (1 - c) * q = (1 - c₀) * y := by
    rw [hcdef, hy]; field_simp; ring
  -- the first factor
  have h3 : 1 - (1 - c₀) * (y - (1 - y * (n + t)))
      ≤ 1 - (1 - c) * q + (1 + n) * q * ((1 - c₀) * (1 - s)) := by
    rw [hg, ← hst]
    have := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (by linarith : 0 ≤ 1 - c₀) (by linarith : 0 ≤ 1 - s))
    linarith
  -- the second factor
  have h4 : 1 + (s - 1) * (n * (s - 1) + (1 + n) * q)
          - s * (c * q / (1 - q)) * (1 - n * (s - 1) - (1 + n) * q)
        = y * (n + t ^ 2 + (1 - c₀) * (y * (n + t) * (1 - t))) := by
    have k1 : c * q = q - (1 - c₀) * y := by linarith
    have k2 : s = y * (n + t) := by linarith
    rw [k1, k2, hqy]
    field_simp
    ring
  have h5 : 0 < 1 - (1 - c₀) * (y - (1 - y * (n + t))) := by
    have k1 : y ≤ 1 := by nlinarith [mul_pos hn hy0]
    have k2 : y - (1 - y * (n + t)) ≤ 1 := by linarith
    nlinarith
  have h6 : 0 < n + t ^ 2 + (1 - c₀) * (y * (n + t) * (1 - t)) := by
    by_contra! h7
    have := mul_nonpos_of_nonneg_of_nonpos h5.le h7
    linarith
  have h7 := h5.trans_le h3
  refine deficit_pos_of_product hq1 hs (h7.trans h1) (Or.inl ?_)
  rw [h4]
  have h8 := mul_lt_mul_of_pos_right (h3.trans_lt h1) (mul_pos hy0 h6)
  have h9 := mul_le_mul_of_nonneg_left h2 hy0.le
  have h10 : 1 - q = y * n := by linarith
  linarith

/-- `s > 1`, with the number `c₀`. -/
theorem deficit_pos_right (h : DeficitData δ n ℓ R c₀) {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hs1 : 1 < s) (hN : 0 < 1 - ℓ * (s - 1) + (1 + n) * q / δ) :
    0 < deficit n q c₀ s (1 - ℓ * (s - 1) + (1 + n) * q / δ) := by
  have hδ := h.δ_pos
  have hR := h.R_pos
  have hn := h.n_nonneg
  have hc := h.c₀_pos
  have hc1 := h.c₀_le
  have hζ : 0 < 1 - q := by linarith
  have hs : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s - 1 := ⟨_, rfl⟩
  have hu0 : 0 < u := by linarith
  have hsu : s = 1 + u := by linarith
  obtain ⟨N, hNdef⟩ : ∃ N, N = 1 - ℓ * (s - 1) + (1 + n) * q / δ := ⟨_, rfl⟩
  rw [← hNdef] at hN ⊢
  have hMζ : 1 - q ≤ (1 - q) + c₀ * q * N := by
    have : 0 ≤ c₀ * q * N := by positivity
    linarith
  obtain ⟨M', hM'⟩ : ∃ M', M' = 1 + (s - 1) * (n * (s - 1) + (1 + n) * q)
          - s * (c₀ * q / (1 - q)) * (1 - n * (s - 1) - (1 + n) * q) := ⟨_, rfl⟩
  -- a lower bound of the second factor
  have h1 : (1 - q) + (1 - c₀) * q + n * u ^ 2 + u * q * (1 + n - c₀)
      + (1 + u) * (c₀ * q) * (n * (u + q)) ≤ M' := by
    have e : M' = (1 - q) + (1 - c₀) * q + n * u ^ 2 + u * q * (1 + n - c₀)
        + (1 + u) * (c₀ * q) * (n * (u + q) * (1 / (1 - q))) := by
      rw [hM', hsu]
      field_simp
      ring
    rw [e]
    have k1 : 1 ≤ 1 / (1 - q) := by rw [le_div_iff₀ hζ]; linarith
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ n * (u + q))
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ (1 + u) * (c₀ * q))
    linarith
  have hc2 : c₀ * ℓ = (1 + n) / R := by rw [eq_div_iff hR.ne']; exact h.c₀_eq
  -- `Z' - X' ≥ 0`
  have h2 : 2 * (1 - q) ≤ (1 - q) - 1 + ((1 - q) + c₀ * q * N) + M' := by
    have k0 : c₀ * q * N = c₀ * q - q * u * ((1 + n) / R) + c₀ * q * ((1 + n) * q / δ) := by
      rw [← hc2, hNdef, hu]; ring
    have k1 : 0 ≤ c₀ * q * ((1 + n) * q / δ) := by positivity
    have k2 : 0 ≤ q * u * (1 + n - c₀ - (1 + n) / R) :=
      mul_nonneg (by positivity) (by linarith [h.c₀_le'])
    have k3 : 0 ≤ (1 + u) * (c₀ * q) * (n * (u + q)) := by positivity
    have k4 : 0 ≤ n * u ^ 2 := by positivity
    rw [k0]
    linarith
  have h3 : 1 - q ≤ M' := by
    have k1 : 0 ≤ (1 - c₀) * q := mul_nonneg (by linarith) hq0.le
    have k2 : 0 ≤ u * q * (1 + n - c₀) := mul_nonneg (by positivity) (by linarith)
    have k3 : 0 ≤ (1 + u) * (c₀ * q) * (n * (u + q)) := by positivity
    have k4 : 0 ≤ n * u ^ 2 := by positivity
    linarith
  refine deficit_pos_of_product hq1 hs (hζ.trans_le hMζ) (Or.inr ⟨?_, ?_⟩)
  · rw [← hM']
    -- `(1 - X') (ζ + Z') - ζ = Z' (1 - X') - ζ X'`
    generalize (1 - q) + c₀ * q * N = M at hMζ h2 ⊢
    have := mul_le_mul_of_nonneg_right hMζ (sub_nonneg.2 h3)
    nlinarith
  · have k1 : 0 ≤ c₀ * q / (1 - q) * N := by positivity
    have : 1 < s * (1 + c₀ * q / (1 - q) * N) := by nlinarith
    exact this.ne'

end DeficitData

/-- `s > 1` and `D ≥ 1`: nothing is needed about `c`. -/
theorem deficit_pos_of_drift {n q c s N : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 ≤ c) (hs1 : 1 < s)
    (hD : 1 ≤ n * (s - 1) + (1 + n) * q) (hN : 0 ≤ N) : 0 < deficit n q c s N := by
  have hζ : 0 < 1 - q := by linarith
  have h1 : 0 ≤ (s - 1) / s + c * q / (1 - q) :=
    add_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
  have h2 := mul_nonneg h1 (by linarith : 0 ≤ -(1 - n * (s - 1) - (1 + n) * q))
  have h3 := log_pos hs1
  have h4 : 0 ≤ log (1 + c * q / (1 - q) * N) := by
    refine log_nonneg ?_
    have : 0 ≤ c * q / (1 - q) * N := by positivity
    linarith
  unfold deficit
  linarith

/-- The number `c` at `z = z* (1 - q)`. -/
noncomputable def coeff (n c₀ q : ℝ) : ℝ :=
  if (1 + n) * q ≤ 1 then c₀ else 1 - (1 - c₀) * (1 - q) / (n * q)

/-- **The inequality for `z < z*`**, for all states and with a slope that does not jump. -/
theorem DeficitData.deficit_pos {δ n ℓ R c₀ : ℝ} (h : DeficitData δ n ℓ R c₀) {q s : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) (hN : 0 < 1 - ℓ * (s - 1) + (1 + n) * q / δ) :
    0 < deficit n q (coeff n c₀ q) s (1 - ℓ * (s - 1) + (1 + n) * q / δ) := by
  unfold coeff
  split_ifs with hb
  · rcases le_or_gt s (1 - q) with h1 | h1
    · exact h.deficit_pos_of_ge hq0 hq1 hs h1 le_rfl h.c₀_le
    · rcases le_or_gt s 1 with h2 | h2
      · exact h.deficit_pos_small hq1 h2 h1 hb
      · exact h.deficit_pos_right hq0 hq1 h2 hN
  · have hb' : 1 < (1 + n) * q := not_le.1 hb
    have hn : 0 < n := by nlinarith [h.n_nonneg]
    have hc1 := h.c₀_le
    have k0 : 0 ≤ (1 - q) / (n * q) := div_nonneg (by linarith) (by positivity)
    have k1 : (1 - q) / (n * q) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have k2 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 - c₀)
    have k3 := mul_nonneg (by linarith : 0 ≤ 1 - c₀) k0
    rw [← mul_div_assoc] at k2 k3
    rcases le_or_gt s (1 - q) with h1 | h1
    · exact h.deficit_pos_of_ge hq0 hq1 hs h1 (by linarith) (by linarith)
    · rcases le_or_gt s 1 with h2 | h2
      · exact h.deficit_pos_large hn hq1 h2 h1 hb'.le
      · refine deficit_pos_of_drift hq0 hq1 (by linarith [h.c₀_pos]) h2 ?_ hN.le
        have := mul_pos hn (sub_pos.2 h2)
        linarith

end SIRS.VaccinatedNetwork
