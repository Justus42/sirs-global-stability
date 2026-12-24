module

public import SIRS.VaccinatedNetwork.City

@[expose] public section

/-!
# More immune people than at the equilibrium

Section 7 of `verallgemeinerung/impfung-netz-alle-raten/SATZ.md`, steps 2 and 3. The two stages of the infection
do not occur here any more, only the number `N` of infected people. For `Q = z - z* ≥ 0`, `N = 1 - ℓ (s - 1) - Q`
and a slope `g` of the storage function let

  `Ψ = h (1 / s) + (1 - 1 / s) * D + g * (1 - D - N) - (g N - log (1 + g N))`,  `D = n (s - 1) - δ Q`.

* `excess_pos_fast`: `Ψ > 0` for `g = Q / z` and `ν ≥ 1`.
* `excess_pos_slow`: `Ψ > 0` for `ν ≤ 1`, `s ≤ R` and `g = H p * δ Q / (1 + δ Q)`, `p = P / R`,
  `H = (ν + δ) / (1 + δ)`.
-/

namespace SIRS.VaccinatedNetwork

/-- The quantity `Ψ`. -/
noncomputable def excess (n δ g s Q N : ℝ) : ℝ :=
  hfun (1 / s) + (1 - 1 / s) * (n * (s - 1) - δ * Q) + g * (1 - (n * (s - 1) - δ * Q) - N)
    - (g * N - Real.log (1 + g * N))

/-- `2 x - log (1 + x)` grows at most like `2 x`. -/
theorem two_sub_log_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * x - Real.log (1 + x) + (y - x) ≤ 2 * y - Real.log (1 + y) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at h3
  have h4 : (1 + y) / (1 + x) - 1 ≤ y - x := by
    rw [div_sub_one h1.ne', div_le_iff₀ h1]
    nlinarith [mul_nonneg hx (sub_nonneg.2 hxy)]
  linarith

theorem two_mul_le_log {g : ℝ} (h0 : 0 ≤ g) (h1 : g < 1) :
    2 * g ≤ Real.log (1 + g) - Real.log (1 - g) := by
  have h2 : 0 < 1 - g := by linarith
  have h3 := Real.le_log_one_add_of_nonneg (x := 2 * g / (1 - g)) (by positivity)
  have h4 : 1 + 2 * g / (1 - g) = (1 + g) / (1 - g) := by field_simp; ring
  have h5 : 2 * (2 * g / (1 - g)) / (2 * g / (1 - g) + 2) = 2 * g := by field_simp; ring
  rwa [h4, h5, Real.log_div (by linarith) h2.ne'] at h3

/-- **Step 2**, vaccination at least as fast as recovery. -/
theorem excess_pos_fast {n δ ℓ s Q N : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hn : ℓ ≤ n) (hs : 0 < s)
    (hQ : 0 < Q) (hN : N = 1 - ℓ * (s - 1) - Q) (hN0 : 0 ≤ N) :
    0 < excess n δ (Q / ((1 + n) / δ + Q)) s Q N := by
  have hn0 : 0 < n := hℓ.trans_le hn
  have hzs : 0 < (1 + n) / δ := by positivity
  obtain ⟨g, hg⟩ : ∃ g, g = Q / ((1 + n) / δ + Q) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g < 1 := by rw [hg, div_lt_one (by positivity)]; linarith
  have h1g : 0 < 1 - g := by linarith
  -- `X = z / (z* s)`
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / ((1 - g) * s) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have hδQ : δ * Q = (1 + n) * (g / (1 - g)) := by
    have : 1 - g = (1 + n) / δ / ((1 + n) / δ + Q) := by rw [hg]; field_simp; ring
    rw [this, hg]; field_simp
  have hform : excess n δ g s Q N = hfun X + n * ((X - 1) ^ 2 / X)
      - Real.log (1 - g) - (2 * (g * N) - Real.log (1 + g * N)) := by
    have hlog : Real.log X = -Real.log (1 - g) - Real.log s := by
      rw [hX, one_div, Real.log_inv, Real.log_mul h1g.ne' hs.ne']; ring
    unfold excess hfun
    rw [hlog, hδQ, one_div, Real.log_inv, hX]
    field_simp
    ring
  rw [← hg, hform]
  have hlogg := two_mul_le_log hg0.le hg1
  have hhX := hfun_nonneg hX0
  have hsq : 0 ≤ n * ((X - 1) ^ 2 / X) := by positivity
  have hgN : 0 ≤ g * N := by positivity
  rcases lt_trichotomy N 1 with h | h | h
  · have h1 := two_sub_log_mono hgN (by nlinarith : g * N ≤ g)
    have h2 : 0 < g - g * N := by nlinarith
    linarith
  · have hs1 : s < 1 := by nlinarith
    have hX1 : X ≠ 1 := by
      have : (1 - g) * s < 1 := by nlinarith
      rw [hX]; exact ((one_lt_div (by positivity)).2 this).ne'
    have h1 := hfun_pos hX0 hX1
    rw [h, mul_one]
    linarith
  · have hs1 : s < 1 := by nlinarith
    have h1 : Real.log (1 + g) ≤ Real.log (1 + g * N) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have h2 : g * (N - 1) < g * (ℓ * (1 - s)) := mul_lt_mul_of_pos_left (by linarith) hg0
    have h3 : 4 * (g * (n * (1 - s))) ≤ n * ((X - 1) ^ 2 / X) := by
      have e1 : (X - 1) ^ 2 / X = (1 - (1 - g) * s) ^ 2 / ((1 - g) * s) := by rw [hX]; field_simp
      have e2 : 4 * (g * (1 - s)) ≤ (X - 1) ^ 2 / X := by
        rw [e1, le_div_iff₀ (by positivity)]
        have e3 : 1 - (1 - g) * s = g + (1 - g) * (1 - s) := by ring
        have e4 : 0 ≤ (g - (1 - g) * (1 - s)) ^ 2 := sq_nonneg _
        have e5 : 0 ≤ g * (1 - s) * (1 - g) * (1 - s) :=
          mul_nonneg (mul_nonneg (mul_nonneg hg0.le (by linarith)) h1g.le) (by linarith)
        rw [e3]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left e2 hn0.le]
    have h4 : g * (ℓ * (1 - s)) ≤ g * (n * (1 - s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by linarith)) hg0.le
    have h5 : 0 < g * (ℓ * (1 - s)) := mul_pos hg0 (mul_pos hℓ (by linarith))
    linarith

/-- `x - log (1 + x) ≤ x² / 2` -/
theorem sub_log_le_sq {x : ℝ} (hx : 0 ≤ x) : x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
  have h1 := Real.le_log_one_add_of_nonneg hx
  have h2 : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx 3]
  linarith

/-- The case `s > 1` of step 3, after `N` has been estimated. Here `y = 1 - 1 / s`, `th = δQ / (1 + δQ)`. -/
theorem slow_core {p th y n : ℝ} (hp1 : p < 1) (ht0 : 0 < th) (ht1 : th < 1) (hy0 : 0 < y)
    (hyp : y ≤ p) (hn0 : 0 ≤ n) (hn : n * p ≤ 1 - p) :
    0 < hfun (1 - y) + n * (y / (1 - y)) * (y - th * p)
      + th * ((p - y) * (th / (1 - th) - y / (1 - y))) - (p * th) ^ 2 / 2 := by
  have hp0 : 0 < p := hy0.trans_le hyp
  have hy1 : y < 1 := hyp.trans_lt hp1
  have h1y : 0 < 1 - y := by linarith
  have h1t : 0 < 1 - th := by linarith
  have hh := sq_lt_hfun h1y (by linarith)
  rw [sub_sub_cancel] at hh
  have hu : 0 < y / (1 - y) := by positivity
  rcases le_or_gt (th * p) y with h | h
  · -- the term with `n` helps; the rest is concave in `p`
    have h1 : 0 ≤ n * (y / (1 - y)) * (y - th * p) := by
      have : 0 ≤ y - th * p := by linarith
      positivity
    obtain ⟨W, hW⟩ : ∃ W, W = th / (1 - th) - y / (1 - y) := ⟨_, rfl⟩
    rw [← hW]
    -- the end `p = y`
    have f0 : 0 < hfun (1 - y) - (y * th) ^ 2 / 2 := by
      have : (y * th) ^ 2 ≤ y ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg y) (pow_le_one₀ ht0.le ht1.le)
      linarith
    -- the end `p = 1`
    have f1 : 0 < hfun (1 - y) + th * ((1 - y) * W) - th ^ 2 / 2 := by
      have k1 := sq_lt_hfun h1t (by linarith)
      rw [sub_sub_cancel] at k1
      have k2 := Real.log_le_sub_one_of_pos (div_pos h1y h1t)
      rw [Real.log_div h1y.ne' h1t.ne'] at k2
      have k3 : th * ((1 - y) * W) = (1 - y) / (1 - th) * th ^ 2 - th * y := by
        rw [hW]; field_simp
      have k4 : (1 - y) / (1 - th) * th ^ 2 = (1 - y) / (1 - th) - (1 - y) * (1 + th) := by
        field_simp; ring
      unfold hfun at k1 ⊢
      rw [k3, k4]
      linarith
    have k5 : 0 ≤ th ^ 2 / 2 * ((p - y) * ((1 - p) * (1 - y))) := by
      have : 0 ≤ p - y := by linarith
      have : 0 ≤ 1 - p := by linarith
      positivity
    have k6 : 0 < (1 - y) * (hfun (1 - y) + th * ((p - y) * W) - (p * th) ^ 2 / 2) := by
      have e1 : (1 - y) * (hfun (1 - y) + th * ((p - y) * W) - (p * th) ^ 2 / 2)
          = (1 - p) * (hfun (1 - y) - (y * th) ^ 2 / 2)
            + (p - y) * (hfun (1 - y) + th * ((1 - y) * W) - th ^ 2 / 2)
            + th ^ 2 / 2 * ((p - y) * ((1 - p) * (1 - y))) := by ring
      rw [e1]
      have e2 := mul_pos (sub_pos.2 hp1) f0
      have e3 := mul_nonneg (sub_nonneg.2 hyp) f1.le
      linarith
    have k7 := pos_of_mul_pos_right k6 h1y.le
    linarith
  · -- the worst case is `n = (1 - p) / p`
    have hyth : 0 < th * p - y := by linarith
    have h1 : n * (y / (1 - y)) * (th * p - y) * p ≤ (1 - p) * (y / (1 - y)) * (th * p - y) := by
      have := mul_le_mul_of_nonneg_right hn (mul_pos hu hyth).le
      linarith
    have huy : y ≤ y / (1 - y) := by rw [le_div_iff₀ h1y]; nlinarith
    -- the estimate, times `p`
    refine pos_of_mul_pos_right (a := p) ?_ hp0.le
    have e1 : (1 - p) * (y / (1 - y)) * (th * p - y) - p * th * ((p - y) * (th / (1 - th) - y / (1 - y)))
        = p * th * y - (1 - p) * (y / (1 - y)) * y - p * ((p - y) * (th ^ 2 / (1 - th))) := by
      field_simp; ring
    have e2 : (1 - p) * y * y ≤ (1 - p) * (y / (1 - y)) * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huy (by linarith)) hy0.le
    have e3 := mul_lt_mul_of_pos_left hh hp0
    -- a polynomial in `y` and `p th`
    have e4 : 0 ≤ p * (y ^ 2 / 2) + (1 - p) * y * y - p * th * y + p * ((p - y) * (th ^ 2 / (1 - th)))
        - p * ((p * th) ^ 2 / 2) := by
      have hq : th ^ 2 ≤ th ^ 2 / (1 - th) := by rw [le_div_iff₀ h1t]; nlinarith [sq_nonneg th]
      obtain ⟨j, hj⟩ : ∃ j, j = th ^ 2 / (1 - th) := ⟨_, rfl⟩
      have hj' : j * (1 - th) = th ^ 2 := by rw [hj]; field_simp
      have hj0 : 0 < j := by rw [hj]; positivity
      rw [← hj]
      -- `(p - y) j = p th ^ 2 + (th p - y) j`
      have k1 : (p - y) * j = p * th ^ 2 + (th * p - y) * j := by linear_combination p * hj'
      have k2 : 0 ≤ (th * p - y) * j := mul_nonneg hyth.le hj0.le
      have k3 : p * (y ^ 2 / 2) + (1 - p) * y * y - p * th * y + p * ((p - y) * j)
          - p * ((p * th) ^ 2 / 2)
          = p / 2 * (th * p - y) ^ 2 + (1 - p) * (y ^ 2 - (p * th) * y + (p * th) ^ 2)
            + p * ((th * p - y) * j) := by rw [k1]; ring
      rw [k3]
      have k4 : 0 ≤ y ^ 2 - (p * th) * y + (p * th) ^ 2 := by
        nlinarith [sq_nonneg (y - p * th), mul_pos (mul_pos hp0 ht0) hy0]
      have k5 : 0 ≤ (1 - p) * (y ^ 2 - (p * th) * y + (p * th) ^ 2) := mul_nonneg (by linarith) k4
      positivity
    linarith

/-- **Step 3**, vaccination at most as fast as recovery, `s ≤ R = 1 + P`. -/
theorem excess_pos_slow {ν δ P H ℓ n p s Q N : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ 1) (hδ : 0 < δ) (hP : 0 < P)
    (hH : H = (ν + δ) / (1 + δ)) (hℓ : ℓ = 1 / (H * P)) (hn : n = ν * ℓ) (hp : p = P / (1 + P))
    (hs : 0 < s) (hsR : s ≤ 1 + P) (hQ : 0 < Q) (hN : N = 1 - ℓ * (s - 1) - Q) (hN0 : 0 ≤ N) :
    0 < excess n δ (H * p * (δ * Q / (1 + δ * Q))) s Q N := by
  have hA : 0 < ν + δ := by linarith
  have hH0 : 0 < H := by rw [hH]; positivity
  have hH1 : H ≤ 1 := by rw [hH, div_le_one (by linarith)]; linarith
  have hR : 0 < 1 + P := by linarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one hR]; linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have hδQ : 0 < δ * Q := mul_pos hδ hQ
  obtain ⟨th, hth⟩ : ∃ th, th = δ * Q / (1 + δ * Q) := ⟨_, rfl⟩
  have ht0 : 0 < th := by rw [hth]; positivity
  have ht1 : th < 1 := by rw [hth, div_lt_one (by linarith)]; linarith
  have h1t : 0 < 1 - th := by linarith
  have hq : δ * Q = th / (1 - th) := by rw [hth]; field_simp; ring
  have hqt : th ≤ δ * Q := by rw [hq, le_div_iff₀ h1t]; nlinarith
  have hPp : (1 - p) * P = p := by rw [hp]; field_simp; ring
  have hgℓ : H * p * th * ℓ = (1 - p) * th := by
    have : H * ℓ * P = 1 := by rw [hℓ]; field_simp
    linear_combination -(H * th * ℓ) * hPp + (1 - p) * th * this
  have hnp : n * p ≤ 1 - p := by
    have h1 : n * P * (ν + δ) = ν * (1 + δ) := by rw [hn, hℓ, hH]; field_simp
    have h2 : n * P ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hA
      rw [h1]; nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
    linear_combination h3 - n * hPp
  -- the slope
  obtain ⟨g, hg⟩ : ∃ g, g = H * p * th := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hgp : g ≤ p * th := by
    rw [hg, mul_assoc]; exact mul_le_of_le_one_left (by positivity) hH1
  have hgN : 0 ≤ g * N := mul_nonneg hg0.le hN0
  rw [← hth, ← hg]
  have hφ := sub_log_le_sq hgN
  -- `g (1 - D - N)`
  have hmid : g * (1 - (n * (s - 1) - δ * Q) - N)
      = (1 - ν) * ((1 - p) * th) * (s - 1) + p * th * (1 + ν / δ) * (δ * Q) := by
    have e1 : H * (1 + δ) = ν + δ := by rw [hH]; field_simp
    have e2 : g * (1 - (n * (s - 1) - δ * Q) - N) = (1 - ν) * (g * ℓ) * (s - 1) + g * (1 + δ) * Q := by
      rw [hN, hn]; ring
    have e3 : g * (1 + δ) * Q = p * th * (1 + ν / δ) * (δ * Q) := by
      have e4 : (1 + ν / δ) * (δ * Q) = (ν + δ) * Q := by field_simp; ring
      rw [mul_assoc (p * th), e4, hg]
      linear_combination p * th * Q * e1
    rw [e2, e3, hg, hgℓ]
  have hlast : p * th * (δ * Q) ≤ p * th * (1 + ν / δ) * (δ * Q) := by
    have : 0 ≤ ν / δ := by positivity
    have := mul_nonneg (mul_nonneg (mul_pos hp0 ht0).le this) hδQ.le
    linarith
  unfold excess
  rw [hmid]
  rcases le_or_gt s 1 with hs1 | hs1
  · -- fewer susceptible people than at the equilibrium
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - s := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by linarith
    have hw1 : w < 1 := by linarith
    have k1 := sq_le_hfun_inv hs hs1
    rw [← hw] at k1
    have hinv : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    have k2 : w * th ≤ (1 - 1 / s) * (n * (s - 1) - δ * Q) := by
      have e1 : (1 - 1 / s) * (n * (s - 1) - δ * Q) = (n * w ^ 2 + w * (δ * Q)) * (1 / s) := by
        rw [hw]; field_simp; ring
      have e2 : 0 ≤ n * w ^ 2 + w * (δ * Q) := by positivity
      have e3 := mul_le_mul_of_nonneg_left hinv e2
      have e4 := mul_le_mul_of_nonneg_left hqt hw0
      have e5 : 0 ≤ n * w ^ 2 := by positivity
      rw [e1]; linarith
    have k3 : -(w * th) ≤ (1 - ν) * ((1 - p) * th) * (s - 1) := by
      have e1 : (1 - ν) * (1 - p) ≤ 1 :=
        (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
      have e2 := mul_le_mul_of_nonneg_right e1 (mul_nonneg hw0 ht0.le)
      have e3 : (1 - ν) * ((1 - p) * th) * (s - 1) = -((1 - ν) * (1 - p) * (w * th)) := by rw [hw]; ring
      rw [e3]; linarith
    have k4 : g * N ≤ th * (p + (1 - p) * w) := by
      have e1 : g * N ≤ g * (1 + ℓ * w) := mul_le_mul_of_nonneg_left (by rw [hN, hw]; linarith) hg0.le
      have e2 : g * (1 + ℓ * w) = g + (1 - p) * th * w := by
        rw [← hgℓ, ← hg]; ring
      rw [e2] at e1
      linarith
    have k5 : (g * N) ^ 2 ≤ th ^ 2 * (p + (1 - p) * w ^ 2) := by
      have e1 := pow_le_pow_left₀ hgN k4 2
      have e2 : 0 ≤ th ^ 2 * (p * (1 - p) * (1 - w) ^ 2) := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      linear_combination e1 + e2
    have k6 : p * th * th ≤ p * th * (δ * Q) := mul_le_mul_of_nonneg_left hqt (by positivity)
    have k7 : th ^ 2 * ((1 - p) * w ^ 2) ≤ w ^ 2 := by
      have e1 : th ^ 2 * (1 - p) ≤ 1 :=
        (mul_le_of_le_one_left (by linarith) (pow_le_one₀ ht0.le ht1.le)).trans (by linarith)
      have := mul_le_mul_of_nonneg_right e1 (sq_nonneg w)
      linarith
    have k8 : 0 < p * th ^ 2 := by positivity
    linarith
  · -- more susceptible people than at the equilibrium
    obtain ⟨y, hy⟩ : ∃ y, y = 1 - 1 / s := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [hy, sub_pos, div_lt_one hs]; exact hs1
    have hyp : y ≤ p := by
      have e1 : p = 1 - 1 / (1 + P) := by rw [hp]; field_simp; ring
      rw [hy, e1]
      linarith [one_div_le_one_div_of_le hs hsR]
    have hy1 : 0 < 1 - y := by linarith
    have hu : s - 1 = y / (1 - y) := by rw [hy]; field_simp; ring
    have h1s : 1 / s = 1 - y := by rw [hy]; ring
    have core := slow_core hp1 ht0 ht1 hy0 hyp hn0 hnp
    have k1 : g * N ≤ p * th := by
      have : N ≤ 1 := by rw [hN]; have := mul_pos hℓ0 (sub_pos.2 hs1); linarith
      exact (mul_le_of_le_one_right hg0.le this).trans hgp
    have k2 := pow_le_pow_left₀ hgN k1 2
    -- the two terms with `n`
    have k3 : n * H * p = ν * (1 - p) := by
      have : H * ℓ * P = 1 := by rw [hℓ]; field_simp
      rw [hn]
      linear_combination -(ν * H * ℓ) * hPp + ν * (1 - p) * this
    have hu0 : 0 < y / (1 - y) := by positivity
    have k4 : th * (ν * (1 - p)) * (y / (1 - y)) ≤ n * (y / (1 - y)) * (th * p) := by
      rw [← k3]
      have := mul_le_mul_of_nonneg_left hH1 (by positivity : 0 ≤ n * (y / (1 - y)) * (th * p))
      linarith
    rw [h1s, sub_sub_cancel, hu]
    have k5 : y / (1 - y) * y = y / (1 - y) - y := by field_simp; ring
    have k6 : δ * Q = th * (1 + δ * Q) := by rw [hq]; field_simp; ring
    have k7 : th * ((p - y) * (th / (1 - th) - y / (1 - y))) = p * th * (δ * Q) - (δ * Q) * y
        + (1 - p) * th * (y / (1 - y)) := by
      rw [← hq]; linear_combination th * k5 + y * k6
    rw [k7] at core
    linarith

end SIRS.VaccinatedNetwork
