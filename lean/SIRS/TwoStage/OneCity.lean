module

public import SIRS.Latency.LyapunovV

@[expose] public section

/-!
# Two infectious stages: the inequalities for one city

Only real numbers, no model. `X, A, Y, Z` are the fractions at the equilibrium, `s, ε, v, u` are the
ratios of `x, a, y, z` to them, and `M = A + Y`. The number `θ` is between `0` and `1`; it is
defined from the rates in `SIRS/TwoStage/LyapunovV.lean`. With `h r = r - 1 - log r`:

* `kernel_ge`: what the infection term gives in addition to its old value `h R`;
* `coupling_lt`, `cityLoss_pos`: the inequality for one city if `0 < θ`;
* `slack_pos`: the inequality that is used if `θ = 0` and the second stage does not infect.
-/

open Set Filter Topology

namespace SIRS.TwoStage

open Latency (two_log_lt sq_lt_hfun hfun_mean_le)

/-- One infection term of `V'`. For `m = 1` it is `h R`. -/
noncomputable def kernel (m R : ℝ) : ℝ := hfun R - (1 - 1 / m) * (R - 1)

theorem kernel_ge {m R : ℝ} (hm : 0 < m) (hR : 0 < R) : 1 - 1 / m - Real.log m ≤ kernel m R := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hR hm)
  rw [Real.log_div hR.ne' hm.ne'] at h1
  unfold kernel hfun
  have h2 : (1 - 1 / m) * (R - 1) = R - 1 - R / m + 1 / m := by field_simp; ring
  rw [h2]
  linarith

/-- What the return from immunity contributes in one city. -/
noncomputable def immuneLoss (x s u : ℝ) : ℝ :=
  (1 - x) * (hfun (u / s) + hfun (1 / u)) + x * hfun (1 / s)

theorem immuneLoss_nonneg {x s u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hs : 0 < s) (hu : 0 < u) :
    0 ≤ immuneLoss x s u :=
  add_nonneg (mul_nonneg (sub_nonneg.2 hx1) (add_nonneg (hfun_nonneg (div_pos hu hs))
    (hfun_nonneg (one_div_pos.2 hu)))) (mul_nonneg hx0 (hfun_nonneg (one_div_pos.2 hs)))

theorem immuneLoss_pos {x s u : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : 0 < s) (hu : 0 < u)
    (hne : ¬(s = 1 ∧ u = 1)) : 0 < immuneLoss x s u := by
  have t1 := mul_nonneg (sub_nonneg.2 hx1.le) (hfun_nonneg (div_pos hu hs))
  have t2 := mul_nonneg (sub_nonneg.2 hx1.le) (hfun_nonneg (one_div_pos.2 hu))
  have t3 := mul_nonneg hx0.le (hfun_nonneg (one_div_pos.2 hs))
  unfold immuneLoss
  by_cases hs1 : s = 1
  · have := mul_pos (sub_pos.2 hx1) (hfun_pos (one_div_pos.2 hu) fun h =>
      hne ⟨hs1, by simpa using h⟩)
    linarith
  · have := mul_pos hx0 (hfun_pos (one_div_pos.2 hs) fun h => hs1 (by simpa using h))
    linarith

/-- The key estimate. `ρ = ε / v` and `τ = v / u` compare the ratios of the first stage, the second
stage and the immune. -/
theorem coupling_lt {A M θ ρ τ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM : 0 < M) (hA : θ * M ≤ A)
    (hρ : 0 < ρ) (hτ0 : 0 < τ) (hm : 0 < 1 + (A * (ρ * τ - 1) + (M - A) * (τ - 1)))
    (hpos : 0 < (ρ - 1) * (τ - 1)) :
    θ * M * ((ρ - 1) * (τ - 1)) < hfun (1 + θ * (ρ - 1))
      + hfun (1 + (A * (ρ * τ - 1) + (M - A) * (τ - 1))) := by
  set m := 1 + (A * (ρ * τ - 1) + (M - A) * (τ - 1)) with hmdef
  rcases mul_pos_iff.1 hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- both larger than `1`
    obtain ⟨t, ht⟩ : ∃ t, t = θ * (ρ - 1) := ⟨_, rfl⟩
    have t0 : 0 < t := ht ▸ mul_pos hθ0 h1
    have t1 : 0 < 1 + t := by linarith
    have h3 := two_log_lt (r := 1 + t) (by linarith)
    have h4 := Real.log_le_sub_one_of_pos (div_pos hm t1)
    rw [Real.log_div hm.ne' t1.ne'] at h4
    have h5 : 1 + M * t + M * (τ - 1) * (1 + t) ≤ m := by
      have h6 := mul_le_mul_of_nonneg_right hA (mul_pos h1 hτ0).le
      have h7 : m = 1 + A * ((ρ - 1) * τ) + M * (τ - 1) := by rw [hmdef]; ring
      have h8 : θ * M * ((ρ - 1) * τ) = M * t * τ := by rw [ht]; ring
      rw [h8] at h6
      rw [h7]
      linarith
    -- `m - m / (1 + t) = m * t / (1 + t)`
    have h9 : m - m / (1 + t) = m * (t / (1 + t)) := by field_simp; ring
    have h10 := mul_le_mul_of_nonneg_right h5 (div_pos t0 t1).le
    have h11 : (1 + M * t + M * (τ - 1) * (1 + t)) * (t / (1 + t))
        = 1 - (1 + t)⁻¹ + M * t * (t / (1 + t)) + M * (τ - 1) * t := by field_simp; ring
    have h12 := mul_pos (mul_pos hM t0) (div_pos t0 t1)
    have h13 : θ * M * ((ρ - 1) * (τ - 1)) = M * (τ - 1) * t := by rw [ht]; ring
    rw [h13, ← ht]
    unfold hfun
    linarith
  · -- both smaller than `1`
    have hτ : 0 < 1 - τ := by linarith
    have hρ' : 0 < 1 - ρ := by linarith
    have p1 : 0 < θ * (1 - ρ) := mul_pos hθ0 hρ'
    have p2 : θ * (1 - ρ) < 1 := by
      have := mul_lt_mul_of_pos_right hθ1 hρ'
      linarith
    have h3 := sq_lt_hfun p1 p2
    obtain ⟨r, hr⟩ : ∃ r, r = 1 - m := ⟨_, rfl⟩
    have hA0 : 0 < A := (mul_pos hθ0 hM).trans_le hA
    have h4 : M * (1 - τ) ≤ r := by
      have h5 : r - M * (1 - τ) = A * (τ * (1 - ρ)) := by rw [hr, hmdef]; ring
      have h6 := mul_pos hA0 (mul_pos hτ0 hρ')
      linarith
    have h5 := sq_lt_hfun ((mul_pos hM hτ).trans_le h4) (by linarith)
    have h6 : 1 - r = m := by rw [hr]; ring
    rw [h6] at h5
    have h7 := pow_le_pow_left₀ (mul_pos hM hτ).le h4 2
    have h8 := two_mul_le_add_sq (θ * (1 - ρ)) (M * (1 - τ))
    have h9 : θ * M * ((ρ - 1) * (τ - 1)) = θ * (1 - ρ) * (M * (1 - τ)) := by ring
    have h10 : 1 + θ * (ρ - 1) = 1 - θ * (1 - ρ) := by ring
    rw [h9, h10]
    linarith

section City

variable {X A Y Z s ε v u : ℝ} (hX : 0 < X) (hA : 0 < A) (hY : 0 < Y) (hZ : 0 < Z)
  (hs : 0 < s) (hε : 0 < ε) (hv : 0 < v) (hu : 0 < u) (h1 : X + A + Y + Z = 1)
  (h2 : X * s + A * ε + Y * v + Z * u = 1)

include hX hA hY hZ hs hε hv hu h1 h2

/-- **The inequality for one city** if `0 < θ`. -/
theorem cityLoss_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθA : θ * (A + Y) ≤ A)
    (hne : ¬(s = 1 ∧ ε = 1 ∧ v = 1 ∧ u = 1)) :
    0 < hfun (1 + θ * (ε / v - 1)) + (immuneLoss (X * s) s u
      - θ * (A + Y) * ((ε / v - 1) * (v / u - 1))) := by
  have x0 : 0 < X * s := mul_pos hX hs
  have x1 : X * s < 1 := by linarith [mul_pos hA hε, mul_pos hY hv, mul_pos hZ hu]
  have hM : 0 < A + Y := add_pos hA hY
  have hmix : 0 < 1 + θ * (ε / v - 1) := by
    have := mul_pos hθ0 (div_pos hε hv)
    linarith
  have t0 := hfun_nonneg hmix
  have t1 := immuneLoss_nonneg x0.le x1.le hs hu
  rcases le_or_gt ((ε / v - 1) * (v / u - 1)) 0 with h | h
  · have h3 := mul_nonneg (mul_pos hθ0 hM).le (neg_nonneg.2 h)
    by_cases hρ : ε / v = 1
    · have := immuneLoss_pos x0 x1 hs hu fun ⟨hs1, hu1⟩ => hne <| by
        have hev : ε = v := (div_eq_one_iff_eq hv.ne').1 hρ
        have hε1 : ε = 1 := by
          rw [hs1, hu1, ← hev] at h2
          have h4 : (A + Y) * (ε - 1) = 0 := by linarith
          linarith [(mul_eq_zero.1 h4).resolve_left hM.ne']
        exact ⟨hs1, hε1, hev ▸ hε1, hu1⟩
      linarith
    · have := hfun_pos hmix fun h' => hρ (by
        have h4 : θ * (ε / v - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 h4).resolve_left hθ0.ne'])
      linarith
  · -- the mean value of `1 / u` and `1 / s`
    have hmean : (1 - X * s) * (1 / u) + X * s * (1 / s)
        = 1 + (A * (ε / v * (v / u) - 1) + (A + Y - A) * (v / u - 1)) := by
      have h3 : 1 - X * s = A * ε + Y * v + Z * u := by linarith
      rw [h3]
      field_simp
      linear_combination u * h1
    have hm : 0 < (1 - X * s) * (1 / u) + X * s * (1 / s) :=
      add_pos (mul_pos (by linarith) (one_div_pos.2 hu)) (mul_pos x0 (one_div_pos.2 hs))
    have h3 := hfun_mean_le x0.le x1.le (one_div_pos.2 hu) (one_div_pos.2 hs) hm
    rw [hmean] at h3 hm
    have h4 := coupling_lt hθ0 hθ1 hM hθA (div_pos hε hv) (div_pos hv hu) hm h
    have h5 := mul_nonneg (by linarith : 0 ≤ 1 - X * s) (hfun_nonneg (div_pos hu hs))
    unfold immuneLoss
    linarith

/-- If `θ = 0` and the second stage infects, the terms without `θ` suffice. -/
theorem cityLoss_pos' {q D : ℝ} (hq : 0 < q) (hD : 0 < D)
    (hne : ¬(s = 1 ∧ ε = 1 ∧ v = 1 ∧ u = 1)) :
    0 < q * hfun (ε / v) + D * immuneLoss (X * s) s u := by
  have x0 : 0 < X * s := mul_pos hX hs
  have x1 : X * s < 1 := by linarith [mul_pos hA hε, mul_pos hY hv, mul_pos hZ hu]
  have t0 := mul_nonneg hq.le (hfun_nonneg (div_pos hε hv))
  have t1 := mul_nonneg hD.le (immuneLoss_nonneg x0.le x1.le hs hu)
  by_cases hρ : ε / v = 1
  · have := mul_pos hD (immuneLoss_pos x0 x1 hs hu fun ⟨hs1, hu1⟩ => hne <| by
      have hev : ε = v := (div_eq_one_iff_eq hv.ne').1 hρ
      have hε1 : ε = 1 := by
        rw [hs1, hu1, ← hev] at h2
        have h4 : (A + Y) * (ε - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 h4).resolve_left (add_pos hA hY).ne']
      exact ⟨hs1, hε1, hev ▸ hε1, hu1⟩)
    linarith
  · have := mul_pos hq (hfun_pos (div_pos hε hv) hρ)
    linarith

end City

/-- `X ^ 2 * (s - 1) ^ 2` is at most four times the term `x * h (1 / s)`, `x = X * s`. -/
theorem sq_le_hfun {X s : ℝ} (hX0 : 0 < X) (hX1 : X ≤ 1) (hs : 0 < s) (hXs : X * s ≤ 1) :
    (X * (s - 1)) ^ 2 ≤ 4 * (X * s * hfun (1 / s)) := by
  obtain ⟨p, hp0, rfl⟩ : ∃ p, 0 < p ∧ s = p ^ 2 :=
    ⟨√s, Real.sqrt_pos.2 hs, (Real.sq_sqrt hs.le).symm⟩
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hp0)
  rw [Real.log_inv] at h1
  have h2 : p ^ 2 * hfun (1 / p ^ 2) = 1 - p ^ 2 + 2 * (p ^ 2 * Real.log p) := by
    unfold hfun
    rw [one_div, Real.log_inv, Real.log_pow]
    field_simp
    push_cast
    ring
  have h3 : (p - 1) ^ 2 ≤ p ^ 2 * hfun (1 / p ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg p)
    have h5 : p ^ 2 * (p⁻¹ - 1) = p - p ^ 2 := by field_simp
    rw [h5] at h4
    rw [h2]
    linarith
  have h6 : X * (p + 1) ^ 2 ≤ 4 := by
    have h7 := mul_nonneg hX0.le (sq_nonneg (p - 1))
    linarith
  calc (X * (p ^ 2 - 1)) ^ 2 = X * (X * (p + 1) ^ 2 * (p - 1) ^ 2) := by ring
    _ ≤ X * (4 * (p ^ 2 * hfun (1 / p ^ 2))) := mul_le_mul_of_nonneg_left
        (mul_le_mul h6 h3 (sq_nonneg _) (by norm_num)) hX0.le
    _ = _ := by ring

/-- The change of a small additional multiple of `G (y)`; `Δ` measures the distance of `s` and `u`
from `1`. -/
theorem extra_le {A M ε v Δ : ℝ} (hA : 0 < A) (hAM : A ≤ M) (hε : 0 < ε) (hv : 0 < v)
    (h : A * (ε - v) = M * (1 - v) - Δ) :
    A * M * ((1 - 1 / v) * (ε - v)) ≤ 4 * Δ ^ 2 := by
  have hM : 0 < M := hA.trans_le hAM
  have h1 : v * (A * M * ((1 - 1 / v) * (ε - v))) = -(M * (v - 1)) ^ 2 - M * (v - 1) * Δ := by
    have h2 : v * (A * M * ((1 - 1 / v) * (ε - v))) = M * (v - 1) * (A * (ε - v)) := by
      field_simp
    rw [h2, h]
    ring
  rcases le_or_gt (1 / 2) v with hv2 | hv2
  · have h2 : v * (A * M * ((1 - 1 / v) * (ε - v))) ≤ Δ ^ 2 / 4 := by
      have h3 := sq_nonneg (M * (v - 1) + Δ / 2)
      rw [h1]
      linarith
    by_contra! h4
    have h5 := mul_le_mul_of_nonneg_right hv2 ((by positivity : 0 ≤ 4 * Δ ^ 2).trans h4.le)
    linarith [sq_nonneg Δ]
  · rcases le_or_gt (A * M * ((1 - 1 / v) * (ε - v))) 0 with h2 | h2
    · exact h2.trans (by positivity)
    · -- then `Δ` is large
      have h3 := mul_pos hv h2
      rw [h1] at h3
      have h4 : 0 < M * (1 - v) * (Δ - M * (1 - v)) := by linarith
      have h5 : M * (1 - v) < Δ := by
        have := pos_of_mul_pos_right h4 (mul_pos hM (by linarith)).le
        linarith
      have h6 : M / 2 < Δ := by
        have := mul_pos hM (by linarith : 0 < 1 / 2 - v)
        linarith
      have h7 : (1 - 1 / v) * (ε - v) ≤ 1 := by
        have h8 : (1 - 1 / v) * (ε - v) = 1 - v - (1 - v) * (ε / v) := by field_simp; ring
        have h9 := mul_pos (by linarith : 0 < 1 - v) (div_pos hε hv)
        linarith
      have h10 := mul_le_mul_of_nonneg_left h7 (mul_pos hA hM).le
      have h11 := mul_le_mul_of_nonneg_right hAM hM.le
      have h12 := pow_le_pow_left₀ (by linarith : 0 ≤ M / 2) h6.le 2
      linarith

/-- **The inequality for one city** if `θ = 0`, with a small additional multiple of `G (y)`. -/
theorem slack_pos {X A Y Z s ε v u : ℝ} (hX : 0 < X) (hA : 0 < A) (hY : 0 < Y) (hZ : 0 < Z)
    (hs : 0 < s) (hε : 0 < ε) (hv : 0 < v) (hu : 0 < u) (h1 : X + A + Y + Z = 1)
    (h2 : X * s + A * ε + Y * v + Z * u = 1) (hne : ¬(s = 1 ∧ ε = 1 ∧ v = 1 ∧ u = 1)) :
    0 < immuneLoss (X * s) s u - A * (A + Y) / 64 * ((1 - 1 / v) * (ε - v)) := by
  have x0 : 0 < X * s := mul_pos hX hs
  have z0 : 0 < Z * u := mul_pos hZ hu
  have a0 := mul_pos hA hε
  have y0 := mul_pos hY hv
  have x1 : X * s < 1 := by linarith
  have hAM : A ≤ A + Y := by linarith
  have h3 := extra_le (Δ := X * (s - 1) + Z * (u - 1)) hA hAM hε hv (by linarith)
  by_cases hsu : s = 1 ∧ u = 1
  · obtain ⟨rfl, rfl⟩ := hsu
    have h4 : A * (ε - v) = (A + Y) * (1 - v) := by linarith
    have hv1 : v ≠ 1 := fun h => hne ⟨rfl, by
      rw [h, sub_self, mul_zero] at h4
      linarith [(mul_eq_zero.1 h4).resolve_left hA.ne'], h, rfl⟩
    have h5 : A * (A + Y) / 64 * ((1 - 1 / v) * (ε - v))
        = -((A + Y) ^ 2 * (v - 1) ^ 2 / (64 * v)) := by
      have h6 : A * (A + Y) / 64 * ((1 - 1 / v) * (ε - v))
          = (A + Y) / 64 * (1 - 1 / v) * (A * (ε - v)) := by ring
      rw [h6, h4]
      field_simp
      ring
    have h7 : 0 < (A + Y) ^ 2 * (v - 1) ^ 2 / (64 * v) := by
      have := sub_ne_zero.2 hv1
      positivity
    have h8 := immuneLoss_nonneg x0.le x1.le hs hu
    rw [h5]
    linarith
  · have h4 := immuneLoss_pos x0 x1 hs hu hsu
    have h5 := sq_le_hfun hX (by linarith) hs x1.le
    have h6 := sq_le_hfun hZ (by linarith) hu (by linarith)
    have h7 : X * s * hfun (1 / s) + Z * u * hfun (1 / u) ≤ immuneLoss (X * s) s u := by
      have h8 := mul_le_mul_of_nonneg_right (by linarith : Z * u ≤ 1 - X * s)
        (hfun_nonneg (one_div_pos.2 hu))
      have h9 := mul_nonneg (by linarith : 0 ≤ 1 - X * s) (hfun_nonneg (div_pos hu hs))
      unfold immuneLoss
      linarith
    have h10 := sq_nonneg (X * (s - 1) - Z * (u - 1))
    linarith

end SIRS.TwoStage
