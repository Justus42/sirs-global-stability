module

public import SIRS.FatalNetwork.EndTopBelow
public import SIRS.FatalNetwork.EndTopSlow

@[expose] public section

/-!
# The end `μ = 1`

Section 8b of `verallgemeinerung/todesfaelle-netz/SATZ.md`. The notation is the one of
`SIRS/FatalNetwork/EndTop.lean`. The number `(ζ - s) * (g - (s - 1) / s)` is multiplied by `n - zs`.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X N A q R zs μ m : ℝ}

/-- Fast vaccination: the last term is nonnegative. -/
theorem one_fast_term (hs : 0 < s) (hζ : 0 < ζ) : 0 ≤ (ζ - s) * ((1 - 1 / ζ) - (s - 1) / s) := by
  have : (ζ - s) * ((1 - 1 / ζ) - (s - 1) / s) = (ζ - s) ^ 2 / (ζ * s) := by field_simp; ring
  rw [this]; positivity

/-- Fast vaccination, `ζ > 1`, `s < 1`, with the rest of the tangent bound. -/
theorem one_fast_tangent {w : ℝ} (hq : 0 < q) (hR : 0 < R) (hqw : q ^ 2 * (1 - w) = 1)
    (hRg : R ^ 2 * (1 - g) = 1) (hw0 : 0 ≤ w) (hw1 : w < 1) (hg0 : 0 < g) (hg1 : g < 1) (hgζ : g ≤ ζ - 1)
    (hs : s = 1 - w) (hn : ℓ ≤ n) (hℓ1 : 1 < ℓ) (hzs : 0 ≤ zs) (hzn : zs ≤ n) (hN0 : 0 ≤ N)
    (hN : N ≤ 1 + ℓ * w) :
    hfun (1 + g * N) - (g * N) ^ 2 / (2 * (1 + g * N))
      ≤ zs * bracket g q R + 2 * hfun q + 2 * ℓ * (1 - q) ^ 2 / q
        + (n - zs) * ((ζ - s) * (g - (s - 1) / s)) := by
  have h0 := bracket_ge hq hR hqw hRg hw0 hw1 hg0.le hg1
  have hℓ : 0 < ℓ := by linarith
  have h1 : g ^ 2 / 10 + 3 / 5 * (ℓ * (w * g)) ≤ n * (3 / 4 * g ^ 2 + w * g) := by
    have e1 : ℓ * (w * g) ≤ n * (w * g) := mul_le_mul_of_nonneg_right hn (by positivity)
    have e2 : 1 * g ^ 2 ≤ n * g ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg g)
    have e3 : 0 ≤ ℓ * (w * g) := by positivity
    have e4 : 0 ≤ g ^ 2 := sq_nonneg g
    linarith
  have h2 : g ^ 2 + w * g ≤ (ζ - s) * (g - (s - 1) / s) := by
    have h3 : w ≤ -((s - 1) / s) := by
      rw [← neg_div, le_div_iff₀ (by linarith), hs]; nlinarith
    have h4 : (g + w) * (g + w) ≤ (ζ - s) * (g - (s - 1) / s) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    nlinarith [mul_nonneg hw0 hg0.le, sq_nonneg w]
  have h3 : zs * (3 / 4 * g ^ 2 + w * g) ≤ zs * bracket g q R := by
    refine mul_le_mul_of_nonneg_left ?_ hzs
    nlinarith [mul_nonneg hw0 hg0.le, sq_nonneg w]
  have h4 : (n - zs) * (3 / 4 * g ^ 2 + w * g) ≤ (n - zs) * ((ζ - s) * (g - (s - 1) / s)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [sq_nonneg g]
  have h5 : g * N ≤ g + g * (ℓ * w) := by nlinarith
  have h6 := tangent_rest hg0 hg1 (by positivity : 0 ≤ ℓ * w) (by positivity) h5
  have h7 := hfun_nonneg hq
  have h8 : 0 ≤ 2 * ℓ * (1 - q) ^ 2 / q := by positivity
  have e : g * (ℓ * w) = ℓ * (w * g) := by ring
  rw [e] at h6
  linarith

/-- `m (V - f) ≤ (1 / 2 + 1 / (4 ℓ)) V²`. -/
theorem slopeF_quad {V : ℝ} (hm : 0 < m) (hℓ : 0 < ℓ) (hV1 : V ≤ 1) :
    ℓ * (m * (V - slopeF ℓ m)) ≤ (ℓ / 2 + 1 / 4) * V ^ 2 := by
  by_cases h : ℓ ≤ 1 / 2
  · have hf : slopeF ℓ m = m / (1 + m) := ite_eq_left (Or.inl h)
    have h1 : m * (V - slopeF ℓ m) ≤ V ^ 2 := by
      have h2 : 0 ≤ (1 + m) * V ^ 2 - m * (1 + m) * V + m ^ 2 := by
        rcases le_total m 3 with h3 | h3
        · have : 0 ≤ (3 - m) * m ^ 2 := mul_nonneg (by linarith) (sq_nonneg m)
          nlinarith [sq_nonneg (2 * V - m)]
        · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - V) (by linarith : 0 ≤ m - V - 1)]
      have e : V ^ 2 - m * (V - slopeF ℓ m) = ((1 + m) * V ^ 2 - m * (1 + m) * V + m ^ 2) / (1 + m) := by
        rw [hf]; field_simp; ring
      have : 0 ≤ V ^ 2 - m * (V - slopeF ℓ m) := by rw [e]; positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hℓ.le
    have h3 : 0 ≤ (1 / 4 - ℓ / 2) * V ^ 2 := mul_nonneg (by linarith) (sq_nonneg V)
    linarith
  · have h1 : m * (V - slopeF ℓ m) ≤ V ^ 2 / 2 := by
      by_cases h2 : m ≤ 1
      · have hf : slopeF ℓ m = m / (1 + m) := ite_eq_left (Or.inr h2)
        have h3 : m / 2 ≤ m / (1 + m) := div_le_div_of_nonneg_left hm.le (by linarith) (by linarith)
        have h4 : m * (V - m / (1 + m)) ≤ m * (V - m / 2) := mul_le_mul_of_nonneg_left (by linarith) hm.le
        rw [hf]
        nlinarith [sq_nonneg (V - m)]
      · have hf : slopeF ℓ m = 1 - 1 / (2 * m) := ite_eq_right (not_or.2 ⟨h, h2⟩)
        push Not at h2
        have e : m * (V - (1 - 1 / (2 * m))) = m * (V - 1) + 1 / 2 := by field_simp; ring
        rw [hf, e]
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - V) (by linarith : 0 ≤ m - 1), sq_nonneg (V - 1)]
    have h2 := mul_le_mul_of_nonneg_left h1 hℓ.le
    have : 0 ≤ V ^ 2 := sq_nonneg V
    linarith

/-- Slow vaccination, `ζ > 1`, `s ≥ 1`. -/
theorem one_slow_above (hq : 0 < q) (hq1 : q ≤ 1) (hs : s = 1 / q ^ 2) (hζ : 1 < ζ) (hℓ : 0 < ℓ) (hn : 0 ≤ n)
    (hnℓ : n < ℓ) (hℓs : ℓ * (s - 1) ≤ 1) (hg1 : g ≤ 1 - 1 / ζ) (hm : m = (1 + n) * (ζ - 1))
    (hg : g * (1 + ℓ) = slopeF ℓ m) (hzs : 0 ≤ zs) (hzn : zs ≤ n) :
    0 ≤ 2 * hfun q + 2 * ℓ * (1 - q) ^ 2 / q + (n - zs) * ((ζ - s) * (g - (s - 1) / s)) := by
  have hζ0 : 0 < ζ := by linarith
  have hs0 : 0 < s := by rw [hs]; positivity
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (by linarith) (by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = (s - 1) / s := ⟨_, rfl⟩
  have hyq : y = 1 - q ^ 2 := by rw [hy, hs]; field_simp
  have hy0 : 0 ≤ y := by rw [hyq]; nlinarith
  have hh := VaccinatedNetwork.sq_le_hfun hq hq1
  have hgain : (ℓ / 2 + 1 / 4) * y ^ 2 ≤ 2 * hfun q + 2 * ℓ * (1 - q) ^ 2 / q := by
    have h1 : y / 2 ≤ 1 - q := by rw [hyq]; nlinarith [sq_nonneg (1 - q)]
    have h2 : (y / 2) ^ 2 ≤ (1 - q) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 2 * ℓ * (1 - q) ^ 2 ≤ 2 * ℓ * (1 - q) ^ 2 / q := by
      rw [le_div_iff₀ hq]
      have : 0 ≤ 2 * ℓ * (1 - q) ^ 2 := by positivity
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * ℓ)
    linarith
  rw [← hy]
  rcases le_or_gt 0 ((ζ - s) * (g - y)) with h | h
  · have := mul_nonneg (by linarith : 0 ≤ n - zs) h
    have : 0 ≤ (ℓ / 2 + 1 / 4) * y ^ 2 := by positivity
    linarith
  -- the sign
  have h1 : s < ζ ∧ g < y := by
    rcases mul_neg_iff.1 h with h1 | h1
    · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exfalso
      have h2 : 1 / s < 1 / ζ := one_div_lt_one_div_of_lt hζ0 (by linarith [h1.1])
      have h3 : y = 1 - 1 / s := by rw [hy]; field_simp
      linarith [h1.2]
  obtain ⟨V, hV⟩ : ∃ V, V = y * (1 + ℓ) := ⟨_, rfl⟩
  have hV1 : V ≤ 1 := by
    have e : y * (1 + ℓ) * s = (s - 1) + ℓ * (s - 1) := by rw [hy]; field_simp
    have : V * s ≤ 1 * s := by rw [hV, e]; linarith
    exact le_of_mul_le_mul_right this hs0
  have h2 := slopeF_quad (m := m) hm0 hℓ hV1
  rw [← hg, hV] at h2
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have h3 : ℓ * (m * (y - g)) ≤ (ℓ / 2 + 1 / 4) * y ^ 2 * (1 + ℓ) := by
    have : ℓ * (m * (y - g)) * (1 + ℓ) ≤ (ℓ / 2 + 1 / 4) * y ^ 2 * (1 + ℓ) * (1 + ℓ) := by linarith
    exact le_of_mul_le_mul_right this h1ℓ
  have h4 : n * (ζ - 1) * (1 + ℓ) ≤ ℓ * m := by
    have : n * (ζ - 1) ≤ ℓ * (ζ - 1) := mul_le_mul_of_nonneg_right hnℓ.le (by linarith)
    rw [hm]; linarith
  have hyg : 0 < y - g := by linarith [h1.2]
  have h5 : n * (ζ - 1) * (y - g) ≤ (ℓ / 2 + 1 / 4) * y ^ 2 := by
    have : n * (ζ - 1) * (y - g) * (1 + ℓ) ≤ (ℓ / 2 + 1 / 4) * y ^ 2 * (1 + ℓ) := by
      have := mul_le_mul_of_nonneg_right h4 hyg.le
      linarith
    exact le_of_mul_le_mul_right this h1ℓ
  have hs1 : 1 ≤ s := by
    rw [hs, le_div_iff₀ (by positivity)]; nlinarith
  have h6 : (n - zs) * ((ζ - s) * (y - g)) ≤ n * ((ζ - 1) * (y - g)) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hyg.le)
      (mul_nonneg (by linarith [h1.1]) hyg.le) hn
  linarith

/-- Slow vaccination, `ζ < 1`. The slope is `-β` with `(1 + n) * (1 - ζ) / (1 + ℓ) ≤ β * ζ ≤ 1 - ζ`. -/
theorem one_slow_below {β : ℝ} (hq : 0 < q) (hs : s = 1 / q ^ 2) (hζ0 : 0 < ζ) (hζ : ζ < 1) (hℓ : 0 < ℓ)
    (hn : 0 ≤ n) (hnℓ : n < ℓ) (hβ1 : β * ζ ≤ 1 - ζ) (hβ0 : 0 < β)
    (hβ : (1 + n) * (1 - ζ) ≤ β * ζ * (1 + ℓ)) (hzs : 0 ≤ zs) (hzn : zs ≤ n) :
    0 ≤ 2 * hfun q + 2 * ℓ * (1 - q) ^ 2 / q + (n - zs) * ((ζ - s) * (-β - (s - 1) / s)) := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have hh := hfun_nonneg hq
  have h0 : 0 ≤ 2 * ℓ * (1 - q) ^ 2 / q := by positivity
  rcases le_or_gt 0 ((ζ - s) * (-β - (s - 1) / s)) with h | h
  · have := mul_nonneg (by linarith : 0 ≤ n - zs) h
    linarith
  -- the sign
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - s) / s := ⟨_, rfl⟩
  have hv' : (s - 1) / s = -v := by rw [hv]; ring
  have hvs : v * s = 1 - s := by rw [hv]; field_simp
  rw [hv'] at h ⊢
  obtain ⟨V, hV⟩ : ∃ V, V = (1 - ζ) / ζ := ⟨_, rfl⟩
  have hVζ : V * ζ = 1 - ζ := by rw [hV]; field_simp
  have hβV : β ≤ V := by
    have : β * ζ ≤ V * ζ := by linarith
    exact le_of_mul_le_mul_right this hζ0
  have h1 : ζ < s ∧ β < v := by
    rcases mul_neg_iff.1 h with h1 | h1
    · exfalso
      have h2 : V < v := by
        have h3 : 1 / ζ < 1 / s := one_div_lt_one_div_of_lt hs0 (by linarith [h1.1])
        have h4 : V = 1 / ζ - 1 := by rw [hV]; field_simp
        have h5 : v = 1 / s - 1 := by rw [hv]; field_simp
        linarith
      linarith [h1.2]
    · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hv0 : 0 < v := by linarith [h1.2]
  have hw0 : 0 < 1 - s := by rw [← hvs]; positivity
  -- the loss
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have h2 : (1 + n) * V ≤ β * (1 + ℓ) := by
    have : (1 + n) * V * ζ ≤ β * (1 + ℓ) * ζ := by
      have : (1 + n) * V * ζ = (1 + n) * (1 - ζ) := by rw [mul_assoc, hVζ]
      linarith
    exact le_of_mul_le_mul_right this hζ0
  have h3 : s - ζ = (V - v) * (ζ * s) := by linear_combination -s * hVζ + ζ * hvs
  have hVv : 0 < V - v := by
    have : 0 < (V - v) * (ζ * s) := by rw [← h3]; linarith [h1.1]
    exact (mul_pos_iff_of_pos_right (by positivity)).1 this
  have h4 : 4 * n * ((V - v) * (v - β)) ≤ ℓ * v ^ 2 := by
    have h5 : (V - v) * ((v - β) * (1 + ℓ)) ≤ (V - v) * (v * (1 + ℓ) - (1 + n) * V) :=
      mul_le_mul_of_nonneg_left (by linarith) hVv.le
    have h6 : 4 * (1 + n) * ((V - v) * (v * (1 + ℓ) - (1 + n) * V)) ≤ v ^ 2 * (ℓ - n) ^ 2 := by
      nlinarith [sq_nonneg (2 * (1 + n) * V - (2 + ℓ + n) * v)]
    have h7 : n * (ℓ - n) ^ 2 ≤ ℓ * ((1 + ℓ) * (1 + n)) := by
      have : (ℓ - n) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg hn (sub_nonneg.2 this), mul_nonneg hn hℓ.le]
    have h8 : 4 * n * ((V - v) * (v - β)) * ((1 + ℓ) * (1 + n)) ≤ ℓ * v ^ 2 * ((1 + ℓ) * (1 + n)) := by
      have a1 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * n * (1 + n))
      have a2 := mul_le_mul_of_nonneg_left h6 hn
      have a3 := mul_le_mul_of_nonneg_right h7 (sq_nonneg v)
      linarith
    exact le_of_mul_le_mul_right h8 (by positivity)
  have h5 : 4 * n * ((s - ζ) * (v - β)) ≤ ℓ * (1 - s) ^ 2 := by
    have e : 4 * n * ((s - ζ) * (v - β)) = 4 * n * ((V - v) * (v - β)) * (ζ * s) := by rw [h3]; ring
    have h6 : ζ * s ≤ s ^ 2 := by nlinarith [h1.1]
    have h7 : ℓ * v ^ 2 * (ζ * s) ≤ ℓ * v ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
    have h8 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ζ * s)
    have e2 : ℓ * v ^ 2 * s ^ 2 = ℓ * (v * s) ^ 2 := by ring
    rw [e2, hvs] at h7
    linarith
  have h6 : ℓ * ((1 - s) ^ 2 / 2) ≤ 2 * ℓ * (1 - q) ^ 2 / q := by
    have hq2 : q ^ 2 * (1 - (1 - s)) = 1 := by rw [hs]; field_simp; ring
    have hq1 : 1 ≤ q := by by_contra h7; push Not at h7; nlinarith
    have := mul_le_mul_of_nonneg_left (sq_div_ge hq1 hq2) hℓ.le
    calc _ ≤ _ := this
      _ = _ := by ring
  have h7 : (n - zs) * ((s - ζ) * (v - β)) ≤ n * ((s - ζ) * (v - β)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith [h1.1]) (by linarith [h1.2]))
  have h8 : 0 ≤ ℓ * (1 - s) ^ 2 := by positivity
  linarith

end SIRS.FatalNetwork
