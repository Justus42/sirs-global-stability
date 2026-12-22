module

public import SIRS.Demography.LyapunovV

@[expose] public section

/-!
# The inequalities behind the function `V`, for ratios

`p`, `u`, `q` are the ratios of the susceptible, the immune and `P = x + y + t * z` to their values at the
equilibrium. `ratioE` is what one city contributes to `-V'`, divided by a positive constant. The three
theorems `ratioE_*` say that it is positive except at `p = u = q = 1`, in the three cases that occur.
-/

open Real

namespace SIRS.Unified

/-- The contribution of one city to `-V'`, as a function of the ratios. -/
noncomputable def ratioE (R χ l k ξ A B p u q : ℝ) : ℝ :=
  log p - u + u / p + R * (q - 1) ^ 2 / q + (1 - 1 / q) * (χ * (u - 1) + l * (p - 1))
    + k * (1 - 1 / u) * ((1 - ξ) * u - q + ξ * p) + A * hfun p + B * hfun (1 / p)

/-- The common end of all cases. -/
theorem eq_one_of_bound {E θ K b u q : ℝ} (hθ : 0 < θ) (hK : 0 < K) (hb : 0 < b) (hq : 0 < q)
    (h : θ * (hfun (1 / q) + 2 * hfun (1 / b)) + K * (u - q * b) ^ 2 ≤ E) :
    0 ≤ E ∧ (E = 0 → q * b ^ 2 = 1 ∧ u = 1 ∧ q = 1) := by
  have h1 := hfun_nonneg (one_div_pos.2 hq)
  have h2 := hfun_nonneg (one_div_pos.2 hb)
  have h3 : 0 ≤ K * (u - q * b) ^ 2 := by positivity
  have h4 : 0 ≤ θ * (hfun (1 / q) + 2 * hfun (1 / b)) := by positivity
  refine ⟨by linarith, fun h0 => ?_⟩
  have h5 : hfun (1 / q) + 2 * hfun (1 / b) = 0 :=
    (mul_eq_zero.1 (by linarith)).resolve_left hθ.ne'
  have h6 : (u - q * b) ^ 2 = 0 := (mul_eq_zero.1 (by linarith)).resolve_left hK.ne'
  have hq1 : q = 1 := by
    by_contra hne
    have := hfun_pos (one_div_pos.2 hq) fun h => hne ((div_eq_one_iff_eq hq.ne').1 h).symm
    linarith
  have hb1 : b = 1 := by
    by_contra hne
    have := hfun_pos (one_div_pos.2 hb) fun h => hne ((div_eq_one_iff_eq hb.ne').1 h).symm
    linarith
  subst hq1 hb1
  have : u - 1 * 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h6
  exact ⟨by norm_num, by linarith, rfl⟩

theorem log_mul_sq {b q : ℝ} (hb : 0 < b) (hq : 0 < q) : log (q * b ^ 2) = log q + 2 * log b := by
  rw [log_mul hq.ne' (pow_pos hb 2).ne', log_pow]; norm_num

theorem hfun_one_div (r : ℝ) : hfun (1 / r) = 1 / r - 1 + log r := by
  unfold hfun; rw [one_div, log_inv]; ring

/-- The basic computation, with `p = q * b ^ 2`. -/
theorem basic_identity (χ : ℝ) {b u q : ℝ} (hb : 0 < b) (hu : 0 < u) (hq : 0 < q) :
    log (q * b ^ 2) - u + u / (q * b ^ 2) + (q - 1) ^ 2 / q + χ * (1 - 1 / q) * (u - q * b ^ 2)
        + (1 - 1 / u) * ((1 - χ) * u - q + χ * (q * b ^ 2))
      = hfun (1 / q) + 2 * hfun (1 / b) + χ * (1 - b) ^ 2
        + (q - χ * (q * b ^ 2)) / (u * q ^ 2 * b ^ 2) * (u - q * b) ^ 2 := by
  rw [log_mul_sq hb hq, hfun_one_div, hfun_one_div]
  field_simp
  ring

/-- The product that couples `p` and `q`. -/
theorem product_identity {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    (1 - 1 / q) * (q * b ^ 2 - 1) = hfun (q * b ^ 2) - hfun (b ^ 2) + hfun (1 / q) := by
  rw [hfun_one_div]
  unfold hfun
  rw [log_mul_sq hb hq, log_pow]
  field_simp
  push_cast
  ring

/-- An inequality without parameters. -/
theorem core_nonneg {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    0 ≤ 2 * hfun (1 / q) + hfun (q * b ^ 2) + 2 * hfun (1 / b) + (1 - b) ^ 2 - hfun (b ^ 2) := by
  obtain ⟨c, hc, hcb⟩ : ∃ c, 0 < c ∧ c ^ 2 = q * b :=
    ⟨√(q * b), sqrt_pos.2 (mul_pos hq hb), sq_sqrt (mul_pos hq hb).le⟩
  have hq' : q = c ^ 2 / b := by rw [hcb]; field_simp
  have hlog : log q = 2 * log c - log b := by
    rw [hq', log_div (pow_pos hc 2).ne' hb.ne', log_pow]; norm_num
  have key : 2 * hfun (1 / q) + hfun (q * b ^ 2) + 2 * hfun (1 / b) + (1 - b) ^ 2 - hfun (b ^ 2)
      = hfun (1 / b) + 2 * hfun (1 / c) + b * (c ^ 2 - 1) ^ 2 / c ^ 2
        + (b - c) ^ 2 / (b * c ^ 2) := by
    rw [hfun_one_div, hfun_one_div, hfun_one_div]
    unfold hfun
    rw [log_mul_sq hb hq, log_pow, hlog, hq']
    field_simp
    push_cast
    ring
  rw [key]
  have h1 := hfun_nonneg (one_div_pos.2 hb)
  have h2 := hfun_nonneg (one_div_pos.2 hc)
  positivity

theorem exists_sqrt_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : ∃ b, 0 < b ∧ p = q * b ^ 2 :=
  ⟨√(p / q), sqrt_pos.2 (div_pos hp hq), by rw [sq_sqrt (div_pos hp hq).le]; field_simp⟩

/-- Case II a and II b: vaccination slower than recovery. Here `l + χ` is written `m`. -/
theorem ratioE_slow {R χ m A B p u q : ℝ} (hp : 0 < p) (hu : 0 < u) (hq : 0 < q) (hR : 1 ≤ R)
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hχ : χ * p < q) (hm : m ≤ χ) (hm1 : -1 < m) (hA0 : 0 ≤ A)
    (hA : -m ≤ A) (hB : 0 ≤ B) :
    0 ≤ ratioE R χ (m - χ) 1 χ A B p u q ∧
      (ratioE R χ (m - χ) 1 χ A B p u q = 0 → p = 1 ∧ u = 1 ∧ q = 1) := by
  obtain ⟨b, hb, rfl⟩ := exists_sqrt_ratio hp hq
  have hK : 0 < (q - χ * (q * b ^ 2)) / (u * q ^ 2 * b ^ 2) :=
    div_pos (by linarith) (by positivity)
  have hq1 := hfun_nonneg (one_div_pos.2 hq)
  have hb1 := hfun_nonneg (one_div_pos.2 hb)
  have hb2 := hfun_nonneg (pow_pos hb 2)
  have hp1 := hfun_nonneg hp
  have hBp := mul_nonneg hB (hfun_nonneg (one_div_pos.2 hp))
  have hsq : 0 ≤ (R - 1) * ((q - 1) ^ 2 / q) := mul_nonneg (by linarith) (by positivity)
  have key : ratioE R χ (m - χ) 1 χ A B (q * b ^ 2) u q
      = hfun (1 / q) + 2 * hfun (1 / b) + χ * (1 - b) ^ 2
        + (q - χ * (q * b ^ 2)) / (u * q ^ 2 * b ^ 2) * (u - q * b) ^ 2
        + (R - 1) * ((q - 1) ^ 2 / q)
        + m * (hfun (q * b ^ 2) - hfun (b ^ 2) + hfun (1 / q))
        + A * hfun (q * b ^ 2) + B * hfun (1 / (q * b ^ 2)) := by
    rw [← basic_identity χ hb hu hq, ← product_identity hb hq, ratioE]
    ring
  rcases le_or_gt 0 m with h0 | h0
  · refine eq_one_of_bound (θ := 1 - m) (by linarith) hK hb hq ?_
    rw [key]
    have h1 := mul_nonneg h0 (core_nonneg hb hq)
    have h2 := mul_le_mul_of_nonneg_right hm (sq_nonneg (1 - b))
    have h3 := mul_nonneg hA0 hp1
    linarith
  · refine eq_one_of_bound (θ := 1 + m) (by linarith) hK hb hq ?_
    rw [key]
    have h1 := mul_nonneg (neg_nonneg.2 h0.le) hb2
    have h2 := mul_nonneg hχ0 (sq_nonneg (1 - b))
    have h3 := mul_nonneg (by linarith : 0 ≤ A + m) hp1
    have h4 := mul_nonneg (neg_nonneg.2 h0.le) hb1
    linarith

/-- Case II c: the size `P` of the city does not depend on the infection. -/
theorem ratioE_autonomous {R χ σ A B p u q : ℝ} (hp : 0 < p) (hu : 0 < u) (hq : 0 < q)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hR : 1 + 2 / σ ≤ R) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1)
    (hdom : σ * u + χ * p ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ ratioE R 0 0 1 χ A B p u q ∧
      (ratioE R 0 0 1 χ A B p u q = 0 → p = 1 ∧ u = 1 ∧ q = 1) := by
  obtain ⟨b, hb, rfl⟩ := exists_sqrt_ratio hp hq
  have hAp := mul_nonneg hA (hfun_nonneg hp)
  have hBp := mul_nonneg hB (hfun_nonneg (one_div_pos.2 hp))
  have hσu : 0 < σ * u := mul_pos hσ hu
  have hσi : 1 ≤ 1 / σ := (one_le_div hσ).2 hσ1
  have key : ratioE R 0 0 1 χ A B (q * b ^ 2) u q
      = hfun (1 / q) + 2 * hfun (1 / b) + χ * (1 - b) ^ 2
        + (q - χ * (q * b ^ 2)) / (u * q ^ 2 * b ^ 2) * (u - q * b) ^ 2
        + (R - 1) * ((q - 1) ^ 2 / q) - χ * (1 - 1 / q) * (u - q * b ^ 2)
        + A * hfun (q * b ^ 2) + B * hfun (1 / (q * b ^ 2)) := by
    rw [← basic_identity χ hb hu hq, ratioE]
    ring
  -- the square, with a coefficient that does not depend on `u`
  have hK : σ / (q ^ 2 * b ^ 2) ≤ (q - χ * (q * b ^ 2)) / (u * q ^ 2 * b ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (q - χ * (q * b ^ 2) - σ * u) * (q ^ 2 * b ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hKs := mul_le_mul_of_nonneg_right hK (sq_nonneg (u - q * b))
  have hχb : χ * b ^ 2 ≤ 1 := by
    have : χ * b ^ 2 * q ≤ 1 * q := by linarith
    exact le_of_mul_le_mul_right this hq
  have hRs : 2 / σ * ((q - 1) ^ 2 / q) ≤ (R - 1) * ((q - 1) ^ 2 / q) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hhalf : σ / (q ^ 2 * b ^ 2) * (u - q * b) ^ 2
      = 2 * (σ / (2 * (q ^ 2 * b ^ 2)) * (u - q * b) ^ 2) := by field_simp
  refine eq_one_of_bound (θ := 1) (K := σ / (2 * (q ^ 2 * b ^ 2))) one_pos (by positivity) hb hq ?_
  rw [key]
  -- the bad term
  suffices hbad : χ * (1 - 1 / q) * (u - q * b ^ 2) ≤ χ * (1 - b) ^ 2
      + σ / (2 * (q ^ 2 * b ^ 2)) * (u - q * b) ^ 2 + 2 / σ * ((q - 1) ^ 2 / q) by
    linarith
  have hs1 : 0 ≤ σ / (2 * (q ^ 2 * b ^ 2)) * (u - q * b) ^ 2 := by positivity
  have hs2 : 0 ≤ χ * (1 - b) ^ 2 := by positivity
  rcases le_or_gt q 2 with h2 | h2
  · have e1 : χ * (1 - 1 / q) * (u - q * b ^ 2)
        = χ * (q - 1) * ((u - q * b) / q) + χ * (q - 1) * (b * (1 - b)) := by
      field_simp
      ring
    have e2 : χ * (q - 1) * ((u - q * b) / q)
        ≤ σ / (2 * (q ^ 2 * b ^ 2)) * (u - q * b) ^ 2 + 1 / (2 * σ) * (q - 1) ^ 2 := by
      have h3 : 0 ≤ (σ * ((u - q * b) / (q * b)) - χ * b * (q - 1)) ^ 2 / (2 * σ) := by positivity
      have h4 : (σ * ((u - q * b) / (q * b)) - χ * b * (q - 1)) ^ 2 / (2 * σ)
          = σ / (2 * (q ^ 2 * b ^ 2)) * (u - q * b) ^ 2 - χ * (q - 1) * ((u - q * b) / q)
            + χ * (χ * b ^ 2) / (2 * σ) * (q - 1) ^ 2 := by
        field_simp
        ring
      have h5 : χ * (χ * b ^ 2) / (2 * σ) ≤ 1 / (2 * σ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hχb hχ0
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (q - 1))
      linarith
    have e3 : χ * (q - 1) * (b * (1 - b)) ≤ χ * (1 - b) ^ 2 + 1 / 4 * (q - 1) ^ 2 := by
      have h3 := mul_nonneg hχ0 (sq_nonneg ((1 - b) - b * (q - 1) / 2))
      have h4 := mul_le_mul_of_nonneg_right hχb (sq_nonneg (q - 1))
      linarith
    have e4 : (1 / (2 * σ) + 1 / 4) * (q - 1) ^ 2 ≤ 2 / σ * ((q - 1) ^ 2 / q) := by
      have h3 : (q - 1) ^ 2 / 2 ≤ (q - 1) ^ 2 / q :=
        div_le_div_of_nonneg_left (sq_nonneg _) hq h2
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / σ)
      have h5 : 1 / (2 * σ) + 1 / 4 ≤ 1 / σ := by
        have : 1 / (2 * σ) = 1 / σ / 2 := by field_simp
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (q - 1))
      have h7 : 2 / σ * ((q - 1) ^ 2 / 2) = 1 / σ * (q - 1) ^ 2 := by ring
      linarith
    linarith
  · have h3 : 0 < 1 - 1 / q := by
      have := (div_lt_one hq).2 (by linarith : 1 < q)
      linarith
    have h4 : u ≤ q / σ := by
      rw [le_div_iff₀ hσ]
      have := mul_nonneg hχ0 hp.le
      linarith
    have h5 : χ * (1 - 1 / q) * (u - q * b ^ 2) ≤ (1 - 1 / q) * (q / σ) := by
      have h6 : u - q * b ^ 2 ≤ q / σ := by linarith
      have h7 : χ * (1 - 1 / q) * (u - q * b ^ 2) ≤ χ * (1 - 1 / q) * (q / σ) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg hχ0 h3.le)
      have h8 : χ * ((1 - 1 / q) * (q / σ)) ≤ 1 * ((1 - 1 / q) * (q / σ)) :=
        mul_le_mul_of_nonneg_right hχ1.le (by positivity)
      linarith
    have h6 : (1 - 1 / q) * (q / σ) ≤ 2 / σ * ((q - 1) ^ 2 / q) := by
      have h7 : 2 / σ * ((q - 1) ^ 2 / q) - (1 - 1 / q) * (q / σ)
          = (q - 1) * (q - 2) / (σ * q) := by
        field_simp
        ring
      have h8 : 0 ≤ (q - 1) * (q - 2) / (σ * q) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    linarith

/-- Case I: vaccination at least as fast as recovery. The constants are `k = 1 - s`, `k * ξ = -s`. -/
theorem ratioE_fast {R s l A B p u q : ℝ} (hp : 0 < p) (hu : 0 < u) (hq : 0 < q) (hR : 1 - s ≤ R)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hl0 : 0 ≤ l) (hl : l < 1 - s) (hA : s + l ≤ A) (hB : 0 ≤ B) :
    0 ≤ ratioE R 0 (-l) (1 - s) (-s / (1 - s)) A B p u q ∧
      (ratioE R 0 (-l) (1 - s) (-s / (1 - s)) A B p u q = 0 → p = 1 ∧ u = 1 ∧ q = 1) := by
  obtain ⟨b, hb, rfl⟩ := exists_sqrt_ratio hp hq
  have hs2 : 0 < 1 - s := by linarith
  have hq1 := hfun_nonneg (one_div_pos.2 hq)
  have hb1 := hfun_nonneg (one_div_pos.2 hb)
  have hb2 := mul_nonneg hl0 (hfun_nonneg (pow_pos hb 2))
  have hAp := mul_nonneg (sub_nonneg.2 hA) (hfun_nonneg hp)
  have hBp := mul_nonneg hB (hfun_nonneg (one_div_pos.2 hp))
  have hsq : 0 ≤ (R - (1 - s)) * ((q - 1) ^ 2 / q) := mul_nonneg (by linarith) (by positivity)
  have hup : 0 ≤ s * (u - q * b ^ 2) ^ 2 / (u * (q * b ^ 2)) := by positivity
  have key : ratioE R 0 (-l) (1 - s) (-s / (1 - s)) A B (q * b ^ 2) u q
      = (1 - s) * (hfun (1 / q) + 2 * hfun (1 / b))
        + (1 - s) / (u * q * b ^ 2) * (u - q * b) ^ 2
        + s * (u - q * b ^ 2) ^ 2 / (u * (q * b ^ 2))
        + (R - (1 - s)) * ((q - 1) ^ 2 / q)
        - l * (hfun (q * b ^ 2) - hfun (b ^ 2) + hfun (1 / q))
        + (A - s) * hfun (q * b ^ 2) + B * hfun (1 / (q * b ^ 2)) := by
    rw [← product_identity hb hq, ratioE]
    have : hfun (q * b ^ 2) = q * b ^ 2 - 1 - (log q + 2 * log b) := by
      rw [← log_mul_sq hb hq]; rfl
    rw [this, log_mul_sq hb hq, hfun_one_div q, hfun_one_div b]
    field_simp
    ring
  refine eq_one_of_bound (θ := 1 - s - l) (K := (1 - s) / (u * q * b ^ 2)) (by linarith)
    (by positivity) hb hq ?_
  rw [key]
  have := mul_nonneg hl0 hb1
  linarith

end SIRS.Unified
