module

public import SIRS.FatalNetwork.EndTopNumbers

@[expose] public section

/-!
# The end `μ * (1 + zs) = 1 + n`: fewer immune people than at the equilibrium

Section 8a of `verallgemeinerung/todesfaelle-netz/SATZ.md`, cases 4 and 5. The notation is the one of
`SIRS/FatalNetwork/EndTop.lean`. The slope is `-β`, and `a = β * ζ`, so `R ^ 2 = 1 - a`.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X N A q R zs μ β a u : ℝ}

/-- It is enough to look at `μ = 0`. -/
theorem below_reduce (hq : 0 < q) (hR : 0 < R) (hβ : 0 < β) (hRβ : 1 ≤ R ^ 2 * (1 + β)) (hn : 0 ≤ n)
    (hℓ : 0 < ℓ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (h : 0 ≤ n * bracket (-β) q R + 2 * hfun q + 2 * q * (R - 1) + log (1 + β * N)) :
    (1 - μ) * hfun (1 + β * N) ≤ n * bracket (-β) q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - -β * N) := by
  have h1 := mul_nonneg hn (bracket_nonneg (g := -β) hq hR (by linarith) (by linarith))
  have h2 : 0 ≤ 2 * μ * ℓ * (1 - q) ^ 2 / q := by positivity
  have h3 := mul_nonneg (by linarith : 0 ≤ 1 - μ) h
  have h4 : 0 ≤ μ * (n * bracket (-β) q R + 2 * hfun q) := by
    have := hfun_nonneg hq
    exact mul_nonneg hμ0.le (by linarith)
  rw [hfun_one_add]
  linarith

/-- `s ≤ 1`, so that `N ≥ 1`. -/
theorem below_left (hq : 0 < q) (hR : 0 < R) (hβ : 0 < β) (hRβ : 1 ≤ R ^ 2 * (1 + β)) (hn : 0 ≤ n)
    (hN : 1 ≤ N) : 0 ≤ n * bracket (-β) q R + 2 * hfun q + 2 * q * (R - 1) + log (1 + β * N) := by
  have h1 := mul_nonneg hn (bracket_nonneg (g := -β) hq hR (by linarith) (by linarith))
  have h2 := log_le_two_hfun hq hR
  have h3 : log (1 + β) ≤ log (1 + β * N) := log_le_log (by linarith) (by nlinarith)
  have h4 := log_nonneg hRβ
  rw [log_mul (by positivity) (by linarith), log_pow] at h4
  push_cast at h4
  linarith

/-- `s > 1`, slow vaccination, second branch. -/
theorem below_second (hq : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) (hR2 : R ^ 2 = 1 - a) (hβ : 0 < β) (hn : 0 < n)
    (haβ : a = β * ζ) (ha : n * a = (1 + n) * (1 - ζ) - 1) (hN : 0 ≤ N) :
    0 ≤ n * bracket (-β) q R + 2 * hfun q + 2 * q * (R - 1) + log (1 + β * N) := by
  have h1 : 0 ≤ log (1 + β * N) := log_nonneg (by have := mul_nonneg hβ.le hN; linarith)
  have h2 := hfun_nonneg hq
  have ha1 : 0 < 1 - a := by rw [← hR2]; positivity
  have h3 : n * β * (1 - a) = (1 + n) * a := by
    have h4 : ζ * (1 + n) = n * (1 - a) := by linarith
    rw [haβ] at h4 ⊢
    linear_combination -β * h4
  have h4 : 2 * (1 - R) * (1 - a) ≤ a := by
    have : 0 ≤ (1 - R) ^ 2 * (1 + 2 * R) := by positivity
    rw [← hR2]; nlinarith
  have h5 : (1 + n) * (2 * (1 - R)) ≤ n * β := by
    have : (1 + n) * (2 * (1 - R)) * (1 - a) ≤ n * β * (1 - a) := by
      rw [h3]; have := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + n); linarith
    exact le_of_mul_le_mul_right this ha1
  have h6 : n * bracket (-β) q R + 2 * q * (R - 1)
      = n * ((1 - q) ^ 2 * (1 + 2 * q) / q ^ 2) + (n * β / q ^ 2 - q * ((1 + n) * (2 * (1 - R)))) := by
    unfold bracket; field_simp; ring
  have h7 : 0 ≤ n * ((1 - q) ^ 2 * (1 + 2 * q) / q ^ 2) := by positivity
  have h8 : q * ((1 + n) * (2 * (1 - R))) ≤ q * (n * β) := mul_le_mul_of_nonneg_left h5 hq.le
  have h9 : q * (n * β) ≤ n * β / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : q * q ^ 2 ≤ 1 := by nlinarith [sq_nonneg q]
    have h0 : 0 ≤ n * β := by positivity
    nlinarith
  linarith

/-- `s > 1`, fast vaccination. -/
theorem below_fast (hq : 0 < q) (hR : 0 < R) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hR2 : R ^ 2 = ζ)
    (hβ : β = 1 / ζ - 1) (hℓ : 0 < ℓ) (hn : ℓ ≤ n) (hu : u = 1 / q ^ 2 - 1) (hu0 : 0 ≤ u) (hN0 : 0 ≤ N)
    (hN : 1 - ℓ * u ≤ N) :
    0 ≤ n * bracket (-β) q R + 2 * hfun q + 2 * q * (R - 1) + log (1 + β * N) := by
  have hn0 : 0 < n := by linarith
  have hβ0 : 0 < β := by
    have : 1 < 1 / ζ := by rw [lt_div_iff₀ hζ]; linarith
    rw [hβ]; linarith
  have hX : 0 < 1 + β * N := by positivity
  obtain ⟨p, hp⟩ : ∃ p, p = q * R := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp2 : p ^ 2 = q ^ 2 * ζ := by rw [hp, mul_pow, hR2]
  have hq1 : q ^ 2 ≤ 1 := by
    have h1 : 1 ≤ 1 / q ^ 2 := by linarith
    rwa [le_div_iff₀ (by positivity), one_mul] at h1
  have hpζ : p ^ 2 ≤ ζ := by rw [hp2]; nlinarith
  have hp1 : p < 1 := by by_contra h; push Not at h; nlinarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = n * ((1 - p) ^ 2 * (1 + 2 * p) / p ^ 2) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have h1 : n * bracket (-β) q R = Z := by
    have : bracket (-β) q R = 1 / p ^ 2 - 3 + 2 * p := by
      unfold bracket; rw [hp2, hp, hβ]; field_simp; ring
    rw [this, hZ]; field_simp; ring
  have h2 : 2 * hfun q + 2 * q * (R - 1) = 2 * hfun p + log ζ := by
    have : log ζ = 2 * log R := by rw [← hR2, log_pow]; norm_num
    rw [this, hp]; unfold hfun; rw [log_mul hq.ne' hR.ne']; ring
  have h3 : log ζ + log (1 + β * N) = log (ζ * (1 + β * N)) := (log_mul hζ.ne' hX.ne').symm
  have e : ζ * (1 + β * N) = ζ + (1 - ζ) * N := by rw [hβ]; field_simp
  rw [h1]
  suffices h : 0 ≤ Z + 2 * hfun p + log (ζ * (1 + β * N)) by linarith
  have hh := hfun_nonneg hp0
  obtain ⟨X', hX'⟩ : ∃ X', X' = ℓ * u * (1 - ζ) := ⟨_, rfl⟩
  have h4 : 1 - X' ≤ ζ * (1 + β * N) := by rw [e, hX']; nlinarith
  have h5 : 3 * X' ≤ Z := by
    have h6 : u = ζ / p ^ 2 - 1 := by rw [hu, hp2]; field_simp
    have h7 : X' ≤ n * (u * (1 - ζ)) := by
      rw [hX', mul_assoc]; exact mul_le_mul_of_nonneg_right hn (mul_nonneg hu0 (by linarith))
    have h8 : u * (1 - ζ) * 3 ≤ (1 - p) ^ 2 * (1 + 2 * p) / p ^ 2 := by
      rw [h6, le_div_iff₀ (by positivity)]
      have h9 : (ζ / p ^ 2 - 1) * (1 - ζ) * 3 * p ^ 2 = 3 * ((ζ - p ^ 2) * (1 - ζ)) := by field_simp
      rw [h9]
      have h10 : 4 * ((ζ - p ^ 2) * (1 - ζ)) ≤ (1 - p ^ 2) ^ 2 := by nlinarith [sq_nonneg (ζ - p ^ 2 - (1 - ζ))]
      have h11 : 3 * (1 - p ^ 2) ^ 2 ≤ 4 * ((1 - p) ^ 2 * (1 + 2 * p)) := by
        have e2 : 4 * ((1 - p) ^ 2 * (1 + 2 * p)) - 3 * (1 - p ^ 2) ^ 2
            = (1 - p) ^ 2 * ((1 - p) * (1 + 3 * p)) := by ring
        have : 0 ≤ (1 - p) ^ 2 * ((1 - p) * (1 + 3 * p)) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
        linarith
      linarith
    rw [hZ]
    have := mul_le_mul_of_nonneg_left h8 hn0.le
    linarith
  rcases le_or_gt X' (2 / 3) with h6 | h6
  · have h7 : 1 - 1 / (1 - X') ≤ log (ζ * (1 + β * N)) := by
      refine log_ge_of_mul (by positivity) ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]; linarith
    have hX0 : 0 ≤ X' := by
      rw [hX']; exact mul_nonneg (mul_nonneg hℓ.le hu0) (by linarith)
    have h8 : 1 / (1 - X') - 1 ≤ 3 * X' := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · have h7 : log (p ^ 2) ≤ log (ζ * (1 + β * N)) := by
      refine log_le_log (by positivity) (hpζ.trans ?_)
      rw [e]
      have : 0 ≤ (1 - ζ) * N := mul_nonneg (by linarith) hN0
      linarith
    rw [log_pow] at h7
    push_cast at h7
    unfold hfun at *
    linarith

/-- `s > 1`, slow vaccination, first branch. -/
theorem below_first (hq : 0 < q) (hq1 : q < 1) (hR : 0 < R) (hR2 : R ^ 2 = 1 - a) (hβ : 0 < β)
    (hRβ : 1 ≤ R ^ 2 * (1 + β)) (ha0 : 0 < a) (haℓ : a * (1 + ℓ - n) ≤ 1)
    (hab : a * (1 + ℓ) = (1 + n) * (1 - ζ)) (hn : 0 ≤ n) (hnℓ : n < ℓ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : μ * (1 + zs) = 1 + n) (hu : u = 1 / q ^ 2 - 1) (hN0 : 0 ≤ N)
    (hN : 1 - ℓ * u + zs * (1 - ζ - a) ≤ N) :
    (1 - μ) * hfun (1 + β * N) ≤ n * bracket (-β) q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - -β * N) := by
  have hℓ : 0 < ℓ := by linarith
  rcases le_or_gt 1 N with h | h
  · exact below_reduce hq hR hβ hRβ hn hℓ hμ0 hμ1 (below_left hq hR hβ hRβ hn h)
  obtain ⟨d, hd⟩ : ∃ d, d = 2 - 2 * R := ⟨_, rfl⟩
  have had : a = d * (1 - d / 4) := by rw [hd]; linarith
  have hR1 : R < 1 := by by_contra h1; push Not at h1; nlinarith
  have hd0 : 0 < d := by linarith
  have hd2 : d < 2 := by linarith
  have hu0 : 0 < u := by
    have : 1 < 1 / q ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  -- logarithms
  have h1 : d ≤ log (1 + β) := by
    have h2 := log_nonneg hRβ
    rw [log_mul (by positivity) (by linarith), log_pow] at h2
    push_cast at h2
    have := log_le_sub_one_of_pos hR
    linarith
  have h2 : N * d ≤ log (1 + β * N) := by
    have h3 := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1) (y := 1 + β) (by simp) (by simp; linarith)
      (by linarith : 0 ≤ 1 - N) hN0 (by ring)
    simp only [smul_eq_mul, log_one, mul_zero, zero_add] at h3
    have e : (1 - N) * 1 + N * (1 + β) = 1 + β * N := by ring
    rw [e] at h3
    exact (mul_le_mul_of_nonneg_left h1 hN0).trans h3
  have h3 : d ≤ β := by
    have := log_le_sub_one_of_pos (by linarith : 0 < 1 + β)
    linarith
  have h4 : d * u ≤ bracket (-β) q R := by
    have e : bracket (-β) q R = β * (1 / q ^ 2) - q * d + (1 - q) ^ 2 * (1 + 2 * q) / q ^ 2 := by
      rw [bracket, hd]; field_simp; ring
    have h5 : 0 ≤ (1 - q) ^ 2 * (1 + 2 * q) / q ^ 2 := by positivity
    have h6 : d * (1 / q ^ 2) ≤ β * (1 / q ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [e, hu]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hn
  -- the number `N`
  obtain ⟨j, hj⟩ : ∃ j, j = (1 - μ) / μ := ⟨_, rfl⟩
  have hj0 : 0 ≤ j := by rw [hj]; exact div_nonneg (by linarith) hμ0.le
  have hjμ : μ * (1 + j) = 1 := by rw [hj]; field_simp; ring
  have hzs : (1 + n) * j ≤ zs := by
    have : μ * ((1 + n) * j) ≤ μ * zs := by
      have h6 : μ * j = 1 - μ := by linarith
      have : μ * ((1 + n) * j) = (1 + n) * (1 - μ) := by rw [← h6]; ring
      rw [this]; nlinarith
    exact le_of_mul_le_mul_left this hμ0
  have hra : (1 + n) * (1 - ζ - a) = a * (ℓ - n) := by linarith
  have hra0 : 0 ≤ 1 - ζ - a := by
    have : 0 ≤ (1 + n) * (1 - ζ - a) := by rw [hra]; exact mul_nonneg ha0.le (by linarith)
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have hN' : 1 - ℓ * u + j * a * (ℓ - n) ≤ N := by
    have := mul_le_mul_of_nonneg_right hzs hra0
    have e : (1 + n) * j * (1 - ζ - a) = j * a * (ℓ - n) := by linear_combination j * hra
    linarith
  -- the claim for a suitable `l ≤ ℓ - n`
  suffices h6 : 0 ≤ 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q + (1 - μ) * d * (N - q) + n * (d * u) by
    rw [hfun_one_add]
    have h7 : (1 - μ) * (N * d) ≤ (1 - μ) * log (1 + β * N) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e : 2 * q * (R - 1) = -(q * d) := by rw [hd]; ring
    rw [e]; linarith
  have hμd : (1 - μ) * d ≤ d := by nlinarith
  have hμd0 : 0 ≤ (1 - μ) * d := mul_nonneg (by linarith) hd0.le
  have hh := hfun_nonneg hq
  have key : ∀ l, 0 ≤ l → l ≤ ℓ - n → 0 ≤ 1 - l * u + j * a * l →
      1 - l * u + j * a * l ≤ N + n * u →
      0 ≤ 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q + (1 - μ) * d * (N - q) + n * (d * u) := by
    intro l hl hl1 hl2 hl3
    have h6 := corner hq hq1 hμ0 hj0 hjμ hd0 hd2 hl (by rw [← had]; nlinarith) hu (by rw [← had]; exact hl2)
    rw [← had] at h6
    have h7 : 2 * μ * l * (1 - q) ^ 2 / q ≤ 2 * μ * ℓ * (1 - q) ^ 2 / q := by
      refine div_le_div_of_nonneg_right ?_ hq.le
      have : 2 * μ * (1 - q) ^ 2 * l ≤ 2 * μ * (1 - q) ^ 2 * ℓ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h8 : (1 - μ) * d * (1 - q - l * u + j * a * l) ≤ (1 - μ) * d * (N + n * u - q) :=
      mul_le_mul_of_nonneg_left (by linarith) hμd0
    have h9 : (1 - μ) * d * (n * u) ≤ d * (n * u) := mul_le_mul_of_nonneg_right hμd (by positivity)
    linarith
  rcases le_or_gt 0 (1 - (ℓ - n) * u + j * a * (ℓ - n)) with h6 | h6
  · exact key (ℓ - n) (by linarith) le_rfl h6 (by linarith)
  rcases le_or_gt 1 (n * u) with h7 | h7
  · have h8 : (1 - μ) * d * -q ≤ (1 - μ) * d * (N - q) := mul_le_mul_of_nonneg_left (by linarith) hμd0
    have h9 : (1 - μ) * d * q ≤ d * 1 := mul_le_mul hμd hq1.le hq.le hd0.le
    have h10 : d * 1 ≤ d * (n * u) := mul_le_mul_of_nonneg_left h7 hd0.le
    have h11 : 0 ≤ 2 * μ * ℓ * (1 - q) ^ 2 / q := by positivity
    linarith
  · have hv : 0 < u - j * a := by
      by_contra h8
      push Not at h8
      nlinarith
    refine key (1 / (u - j * a)) (by positivity) ?_ ?_ ?_
    · rw [div_le_iff₀ hv]; linarith
    · have : 1 - 1 / (u - j * a) * u + j * a * (1 / (u - j * a)) = 0 := by field_simp; ring
      rw [this]
    · have : 1 - 1 / (u - j * a) * u + j * a * (1 / (u - j * a)) = 0 := by field_simp; ring
      rw [this]; positivity

end SIRS.FatalNetwork
