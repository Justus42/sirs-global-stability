module

public import SIRS.FatalNetwork.EndTopFast

@[expose] public section

/-!
# The end `μ * (1 + zs) = 1 + n`: slow vaccination, more immune and fewer susceptible people

Section 8a of `verallgemeinerung/todesfaelle-netz/SATZ.md`, case 3. The notation is the one of
`SIRS/FatalNetwork/EndTop.lean`, and `m = (1 + n) * (ζ - 1)`, `w = 1 - s`.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X N A q R zs μ m w : ℝ}

/-- `2 (1 - q)² / q ≥ w² / 2`. -/
theorem sq_div_ge (hq : 1 ≤ q) (hqw : q ^ 2 * (1 - w) = 1) : w ^ 2 / 2 ≤ 2 * (1 - q) ^ 2 / q := by
  have hq0 : 0 < q := by linarith
  have h1 : w * q ^ 2 = (q - 1) * (q + 1) := by linarith
  rw [div_le_div_iff₀ two_pos hq0]
  have h2 : w ^ 2 * q * q ^ 3 ≤ 2 * (1 - q) ^ 2 * 2 * q ^ 3 := by
    have e : w ^ 2 * q * q ^ 3 = (w * q ^ 2) ^ 2 := by ring
    rw [e, h1]
    have h3 : (q + 1) ^ 2 ≤ 4 * q ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hq) (sq_nonneg q)]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (q - 1))
    linarith
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- What remains after the terms with `q` are estimated. Here `B` is a lower bound of
`(1 + n) * (2 * (R - 1) - g)`. -/
theorem top_slow_left_reduce {B : ℝ} (hq : 1 ≤ q) (hR : 1 ≤ R) (hqw : q ^ 2 * (1 - w) = 1) (hw0 : 0 ≤ w)
    (hg0 : 0 < g) (hn : 0 ≤ n) (hℓ : 0 < ℓ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hB0 : 0 ≤ 2 * (R - 1) - g) (hB : B ≤ (1 + n) * (2 * (R - 1) - g))
    (h : 0 ≤ μ * (ℓ * w ^ 2 / 2)
      + (1 - μ) * (B + g * n * w + g * (1 - N) - (g * N) ^ 2 / 2)) :
    (1 - μ) * ((g * N) ^ 2 / 2) ≤ n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N) := by
  have hq0 : 0 < q := by linarith
  have h1 := hfun_nonneg hq0
  have h2 : μ * (ℓ * w ^ 2 / 2) ≤ 2 * μ * ℓ * (1 - q) ^ 2 / q := by
    have := mul_le_mul_of_nonneg_left (sq_div_ge hq hqw) (by positivity : 0 ≤ μ * ℓ)
    calc μ * (ℓ * w ^ 2 / 2) = μ * ℓ * (w ^ 2 / 2) := by ring
      _ ≤ μ * ℓ * (2 * (1 - q) ^ 2 / q) := this
      _ = _ := by ring
  have h3 : bracket g q R = (1 - w) - 3 + 2 * q - g * (1 - w) + 2 * q * (R - 1) := by
    have h4 : (1 - g) / q ^ 2 = (1 - g) * (1 - w) := by
      rw [div_eq_iff (by positivity)]; linear_combination -(1 - g) * hqw
    rw [bracket, h4]; ring
  have h5 : 0 ≤ (1 - w) - 3 + 2 * q := by
    have h6 : 1 - w = 1 / q ^ 2 := by rw [eq_div_iff (by positivity)]; linarith
    have h7 : 1 / q ^ 2 - 3 + 2 * q = (1 - q) ^ 2 * (1 + 2 * q) / q ^ 2 := by field_simp; ring
    rw [h6, h7]; positivity
  have h8 : 2 * (R - 1) ≤ 2 * q * (R - 1) := by nlinarith
  have h9 : n * (2 * (R - 1) - g + g * w) ≤ n * bracket g q R := by
    refine mul_le_mul_of_nonneg_left ?_ hn
    rw [h3]; linarith
  have h10 : (1 - μ) * (2 * (R - 1)) ≤ (1 - μ) * (2 * q * (R - 1)) :=
    mul_le_mul_of_nonneg_left h8 (by linarith)
  have h11 : (1 - μ) * B ≤ (1 - μ) * ((1 + n) * (2 * (R - 1) - g)) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have h12 : 0 ≤ μ * (n * (2 * (R - 1) - g + g * w)) := by positivity
  linarith

/-- The case `N ≤ 1`, and the case `N > 1` with a number `C` that measures how much the term with
`(1 - μ) / μ` gives. -/
theorem top_slow_left_finish {B C K : ℝ} (hw0 : 0 ≤ w) (hg0 : 0 < g) (hn : 0 ≤ n) (hℓ : 0 < ℓ) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hN0 : 0 ≤ N) (hK0 : 0 ≤ K) (hzs : (1 + n) * (1 - μ) ≤ zs * μ)
    (hK : (1 + n) * (ζ - 1 - ζ * g) = g * K) (hN : N ≤ 1 + ℓ * w - zs * (ζ - 1 - ζ * g))
    (hC : C ^ 2 ≤ 2 * ℓ * K) (hB1 : g ^ 2 / 2 ≤ B)
    (hB2 : (g * (1 + ℓ * w)) ^ 2 / 2 + g * ℓ * w ≤ B + g * n * w + C * (g * w)) :
    0 ≤ μ * (ℓ * w ^ 2 / 2) + (1 - μ) * (B + g * n * w + g * (1 - N) - (g * N) ^ 2 / 2) := by
  have h1μ : 0 ≤ 1 - μ := by linarith
  rcases le_or_gt N 1 with h | h
  · have h1 : (g * N) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h2 : 0 ≤ g * (1 - N) := mul_nonneg hg0.le (by linarith)
    have h3 : 0 ≤ g * n * w := by positivity
    have h4 : 0 ≤ (1 - μ) * (B + g * n * w + g * (1 - N) - (g * N) ^ 2 / 2) :=
      mul_nonneg h1μ (by linarith)
    positivity
  · have h0 : 0 ≤ ζ - 1 - ζ * g := by
      have : 0 ≤ (1 + n) * (ζ - 1 - ζ * g) := by rw [hK]; positivity
      exact nonneg_of_mul_nonneg_right this (by linarith)
    have h0' : 0 ≤ zs * μ := le_trans (mul_nonneg (by linarith) h1μ) hzs
    have h0'' : 0 ≤ zs := nonneg_of_mul_nonneg_left h0' hμ0
    have h1 : N ≤ 1 + ℓ * w := by
      have : 0 ≤ zs * (ζ - 1 - ζ * g) := mul_nonneg h0'' h0
      linarith
    have h2 : (g * N) ^ 2 ≤ (g * (1 + ℓ * w)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hg0.le) 2
    have h3 : (1 - μ) * (g * K) ≤ μ * (zs * (ζ - 1 - ζ * g)) := by
      rw [← hK]
      have := mul_le_mul_of_nonneg_right hzs h0
      linarith
    -- the square
    have h4 : 0 ≤ μ * (μ * (ℓ * w ^ 2 / 2)) + (1 - μ) * ((1 - μ) * (g ^ 2 * K))
        - μ * (1 - μ) * (C * (g * w)) := by
      have e : 2 * ℓ * (μ * (μ * (ℓ * w ^ 2 / 2)) + (1 - μ) * ((1 - μ) * (g ^ 2 * K))
          - μ * (1 - μ) * (C * (g * w)))
          = (μ * ℓ * w - (1 - μ) * g * C) ^ 2 + (1 - μ) ^ 2 * g ^ 2 * (2 * ℓ * K - C ^ 2) := by ring
      have h5 : 0 ≤ (1 - μ) ^ 2 * g ^ 2 * (2 * ℓ * K - C ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      have h6 : 0 ≤ 2 * ℓ * (μ * (μ * (ℓ * w ^ 2 / 2)) + (1 - μ) * ((1 - μ) * (g ^ 2 * K))
          - μ * (1 - μ) * (C * (g * w))) := by rw [e]; positivity
      exact nonneg_of_mul_nonneg_right h6 (by positivity)
    have h7 : (1 - μ) * ((1 - μ) * (g ^ 2 * K)) ≤ μ * ((1 - μ) * (g * (zs * (ζ - 1 - ζ * g)))) := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg h1μ hg0.le)
      linarith
    have h8 : (1 - μ) * (g * (zs * (ζ - 1 - ζ * g) - ℓ * w)) ≤ (1 - μ) * (g * (1 - N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hg0.le) h1μ
    have h9 : 0 ≤ (1 - μ) * (B + g * n * w + C * (g * w) - (g * (1 + ℓ * w)) ^ 2 / 2 - g * ℓ * w) :=
      mul_nonneg h1μ (by linarith)
    have h10 : (1 - μ) * ((g * N) ^ 2 / 2) ≤ (1 - μ) * ((g * (1 + ℓ * w)) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) h1μ
    have h11 : 0 ≤ μ * (μ * (ℓ * w ^ 2 / 2)
        + (1 - μ) * (B + g * n * w + g * (1 - N) - (g * N) ^ 2 / 2)) := by
      have a1 := mul_le_mul_of_nonneg_left h8 hμ0.le
      have a2 := mul_nonneg hμ0.le h9
      have a3 := mul_le_mul_of_nonneg_left h10 hμ0.le
      linarith
    exact nonneg_of_mul_nonneg_right h11 hμ0

/-- `2 (R - 1) - g ≥ g (√ζ - 1)`. -/
theorem root_ge {σ : ℝ} (hg0 : 0 < g) (hσ0 : 0 < σ) (hσ : σ ^ 2 = ζ) (hR : 1 ≤ R) (hR2 : R ^ 2 = 1 + g * ζ)
    (hRσ : R ≤ σ) : g * (σ - 1) ≤ 2 * (R - 1) - g := by
  have h1 : g * σ ^ 2 ≤ 2 * (R - 1) * R := by rw [hσ]; nlinarith [sq_nonneg (R - 1)]
  have h2 : g * σ * R ≤ 2 * (R - 1) * R := by
    have : g * σ * R ≤ g * σ * σ := mul_le_mul_of_nonneg_left hRσ (by positivity)
    linarith
  have h3 := le_of_mul_le_mul_right h2 (by linarith)
  linarith

/-- Case 3 with `f = m / (1 + m)`. -/
theorem top_slow_left_theta {σ : ℝ} (hq : 1 ≤ q) (hR : 1 ≤ R) (hqw : q ^ 2 * (1 - w) = 1)
    (hw0 : 0 ≤ w) (hw1 : w < 1) (hg0 : 0 < g) (hn : 0 ≤ n) (hnℓ : n < ℓ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hm0 : 0 < m) (hN0 : 0 ≤ N) (hN : N ≤ 1 + ℓ * w - zs * (ζ - 1 - ζ * g)) (hσ1 : 1 < σ)
    (hP0 : 0 ≤ 2 * (R - 1) - g) (hB : g * ((1 + n) * (σ - 1)) ≤ (1 + n) * (2 * (R - 1) - g))
    (hmσ : m = (1 + n) * (σ - 1) * (σ + 1)) (hσm : σ ^ 2 ≤ 1 + m) (hzs : (1 + n) * (1 - μ) ≤ zs * μ)
    (hbζ : (1 + n) * (ζ - 1 - ζ * g) = m - g * (1 + n) - g * m)
    (hg : g * (1 + ℓ) = m / (1 + m)) :
    (1 - μ) * ((g * N) ^ 2 / 2) ≤ n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N) := by
  have hℓ : 0 < ℓ := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = m / (1 + m) := ⟨_, rfl⟩
  rw [← hθ] at hg
  have hθm : θ * (1 + m) = m := by rw [hθ]; field_simp
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hθm' : θ ≤ m := by nlinarith
  refine top_slow_left_reduce (B := g * (θ / 2)) hq hR hqw hw0 hg0 hn hℓ hμ0 hμ1 hP0 ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hg0.le) hB
    have h1 : σ + 1 ≤ 2 * (1 + m) := by
      nlinarith
    have h2 : 0 < (1 + n) * (σ - 1) := mul_pos (by linarith) (by linarith)
    have h3 : m ≤ (1 + n) * (σ - 1) * (2 * (1 + m)) := by
      rw [hmσ]; rw [hmσ] at h1; exact mul_le_mul_of_nonneg_left h1 h2.le
    have h4 : θ / 2 * (2 * (1 + m)) ≤ (1 + n) * (σ - 1) * (2 * (1 + m)) := by linarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  · have hK : (1 + n) * (ζ - 1 - ζ * g) = g * (ℓ - n + ℓ * m) := by
      rw [hbζ]
      have : m = g * (1 + ℓ) * (1 + m) := by rw [hg]; linarith
      linear_combination this
    have hg1 : g ≤ θ := by nlinarith
    have hgℓ : g * ℓ ≤ θ := by nlinarith
    refine top_slow_left_finish (C := ℓ - n + ℓ * θ) hw0 hg0 hn hℓ hμ0 hμ1 hN0 ?_ hzs hK hN ?_ ?_ ?_
    · have : 0 ≤ ℓ * m := by positivity
      linarith
    · have h1 : 0 ≤ ℓ * θ := by positivity
      have h2 : ℓ * θ ≤ ℓ * m := mul_le_mul_of_nonneg_left hθm' hℓ.le
      have h3 : ℓ * θ ≤ ℓ := by nlinarith
      have h4 : (ℓ - n + ℓ * θ) * (ℓ - n + ℓ * θ) ≤ 2 * ℓ * (ℓ - n + ℓ * m) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      rw [sq]; exact h4
    · nlinarith
    · have h1 : g * ℓ * w * (g * ℓ * w) ≤ g * ℓ * w * θ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg (mul_nonneg hg0.le hℓ.le) (by linarith : 0 ≤ 1 - w)]
      have h2 : g * θ = g ^ 2 * (1 + ℓ) := by rw [← hg]; ring
      have h3 : 0 ≤ g * ℓ * (w * (θ - g) + g * (1 - w)) := by
        have : 0 ≤ w * (θ - g) := mul_nonneg hw0 (by linarith)
        have : 0 ≤ g * (1 - w) := mul_nonneg hg0.le (by linarith)
        positivity
      nlinarith

/-- Case 3 with `f = 1 - 1 / (2 * m)`. -/
theorem top_slow_left_second {σ : ℝ} (hq : 1 ≤ q) (hR : 1 ≤ R) (hqw : q ^ 2 * (1 - w) = 1)
    (hw0 : 0 ≤ w) (hg0 : 0 < g) (hn : 0 ≤ n) (hnℓ : n < ℓ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hm0 : 0 < m) (hN0 : 0 ≤ N) (hN : N ≤ 1 + ℓ * w - zs * (ζ - 1 - ζ * g)) (hσ1 : 1 < σ)
    (hP0 : 0 ≤ 2 * (R - 1) - g) (hB : g * ((1 + n) * (σ - 1)) ≤ (1 + n) * (2 * (R - 1) - g))
    (hmσ : m = (1 + n) * (σ - 1) * (σ + 1)) (hzs : (1 + n) * (1 - μ) ≤ zs * μ)
    (hbζ : (1 + n) * (ζ - 1 - ζ * g) = m - g * (1 + n) - g * m)
    (hg : g * (1 + ℓ) = 1 - 1 / (2 * m)) (hℓ2 : 1 / 2 < ℓ) (hm1 : 1 < m) :
    (1 - μ) * ((g * N) ^ 2 / 2) ≤ n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N) := by
  have hℓ : 0 < ℓ := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = 1 - 1 / (2 * m) := ⟨_, rfl⟩
  rw [← hf] at hg
  have hfm : f * m = m - 1 / 2 := by rw [hf]; field_simp
  have hf1 : f < 1 := by nlinarith
  have hf2 : 1 / 2 < f := by nlinarith
  have hg1 : g ≤ 2 / 3 := by nlinarith
  refine top_slow_left_reduce (B := g * (41 / 100)) hq hR hqw hw0 hg0 hn hℓ hμ0 hμ1 hP0 ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hg0.le) hB
    rcases le_total σ (141 / 100) with h1 | h1
    · have h2 : 41 / 100 * (σ + 1) ≤ (1 + n) * (σ - 1) * (σ + 1) := by rw [← hmσ]; linarith
      exact le_of_mul_le_mul_right h2 (by linarith)
    · nlinarith
  · have hK : (1 + n) * (ζ - 1 - ζ * g) = g * ((m - g * (1 + n) - g * m) / g) := by
      rw [hbζ]; field_simp
    obtain ⟨K, hKd⟩ : ∃ K, K = (m - g * (1 + n) - g * m) / g := ⟨_, rfl⟩
    rw [← hKd] at hK
    have hK1 : ℓ - n + 732 / 1000 * ℓ ≤ K := by
      have h1 : f * K = m * (1 + ℓ) - f * (1 + n) - f * m := by
        rw [← hg, hKd]; field_simp
      have h2 : f * (ℓ - n + 732 / 1000 * ℓ) ≤ f * K := by
        rw [h1, hfm]
        have h3 : 0 ≤ m + 1 - 3732 / 1000 * f := by
          have : 0 ≤ m * (m + 1 - 3732 / 1000 * f) := by
            have e : m * (m + 1 - 3732 / 1000 * f) = m ^ 2 + m - 3732 / 1000 * (f * m) := by ring
            rw [e, hfm]
            nlinarith [sq_nonneg (m - 1366 / 1000)]
          exact nonneg_of_mul_nonneg_right this hm0
        have h4 : 0 < m - 1732 / 1000 * f := by nlinarith
        nlinarith
      exact le_of_mul_le_mul_left h2 (by linarith)
    refine top_slow_left_finish (C := ℓ - n + 86 / 100 * ℓ) hw0 hg0 hn hℓ hμ0 hμ1 hN0 ?_ hzs hK hN ?_ ?_ ?_
    · linarith
    · have h1 : 2 * ℓ * (ℓ - n + 732 / 1000 * ℓ) ≤ 2 * ℓ * K := mul_le_mul_of_nonneg_left hK1 (by positivity)
      nlinarith [mul_nonneg hn (by linarith : 0 ≤ ℓ - n)]
    · nlinarith
    · have h1 : g * ℓ * w ≤ g * ℓ := by nlinarith [mul_pos hg0 hℓ]
      have h2 : g + g * ℓ / 2 ≤ 834 / 1000 := by
        have h3 : (g + g * ℓ / 2) * 1 ≤ 834 / 1000 := by nlinarith
        linarith
      have h4 : g * ℓ * w * (g + g * ℓ * w / 2) ≤ g * ℓ * w * (834 / 1000) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : 0 ≤ g * ℓ * w := by positivity
      nlinarith

/-- Case 3. -/
theorem top_slow_left (hq : 1 ≤ q) (hR : 1 ≤ R) (hR2 : R ^ 2 = 1 + g * ζ) (hqw : q ^ 2 * (1 - w) = 1)
    (hw0 : 0 ≤ w) (hw1 : w < 1) (hζ : 1 < ζ) (hg0 : 0 < g) (hgζ : g * ζ ≤ ζ - 1) (hn : 0 ≤ n) (hnℓ : n < ℓ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : μ * (1 + zs) = 1 + n) (hm : m = (1 + n) * (ζ - 1))
    (hg : g * (1 + ℓ) = slopeF ℓ m) (hN0 : 0 ≤ N) (hN : N ≤ 1 + ℓ * w - zs * (ζ - 1 - ζ * g)) :
    (1 - μ) * ((g * N) ^ 2 / 2) ≤ n * bracket g q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - g * N) := by
  have hℓ : 0 < ℓ := by linarith
  have hζ0 : 0 < ζ := by linarith
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (by linarith) (by linarith)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √ζ := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact sqrt_pos.2 hζ0
  have hσ2 : σ ^ 2 = ζ := by rw [hσ]; exact sq_sqrt hζ0.le
  have hσ1 : 1 < σ := by by_contra h; push Not at h; nlinarith
  have hRσ : R ≤ σ := (sq_le_sq₀ (by linarith) hσ0.le).1 (by rw [hR2, hσ2]; linarith)
  have hP := root_ge hg0 hσ0 hσ2 hR hR2 hRσ
  have hP0 : 0 ≤ 2 * (R - 1) - g := le_trans (mul_nonneg hg0.le (by linarith)) hP
  have hB : g * ((1 + n) * (σ - 1)) ≤ (1 + n) * (2 * (R - 1) - g) := by
    have := mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ 1 + n)
    linarith
  have hmσ : m = (1 + n) * (σ - 1) * (σ + 1) := by rw [hm, ← hσ2]; ring
  have hzs : (1 + n) * (1 - μ) ≤ zs * μ := by nlinarith
  have hbζ : (1 + n) * (ζ - 1 - ζ * g) = m - g * (1 + n) - g * m := by rw [hm]; ring
  by_cases h : ℓ ≤ 1 / 2 ∨ m ≤ 1
  · rw [slopeF, ite_eq_left h] at hg
    exact top_slow_left_theta hq hR hqw hw0 hw1 hg0 hn hnℓ hμ0 hμ1 hm0 hN0 hN hσ1 hP0 hB hmσ
        (by rw [hσ2, hm]; nlinarith) hzs hbζ hg
  · rw [slopeF, ite_eq_right h] at hg
    push Not at h
    exact top_slow_left_second hq hR hqw hw0 hg0 hn hnℓ hμ0 hμ1 hm0 hN0 hN hσ1 hP0 hB hmσ
        hzs hbζ hg h.1 h.2

end SIRS.FatalNetwork
