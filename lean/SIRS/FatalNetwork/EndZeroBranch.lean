module

public import SIRS.FatalNetwork.EndZeroBelow

@[expose] public section

/-!
# The inequality for one city without natural deaths, slow vaccination, fewer immune people

Section 7 of `verallgemeinerung/todesfaelle-netz/SATZ.md`, parts 7d and 7e. Here `r = 1 - ζ` and `a = β * ζ`,
where `-β` is the slope. In the first branch `a = c * r` with `c = (1 + n) / (1 + ℓ)`, in the second one
`a = ((1 + n) * r - 1) / n`.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X : ℝ}

/-- The number `M` of `core_neg_pos` in the first branch. Here `k = 1 - c` and `e = s - ζ`. -/
theorem first_branch_M {c r k : ℝ} (hζ0 : 0 < ζ) (hr : r = 1 - ζ) (hk : k = 1 - c) :
    1 + (s - 1) * (n * (s - 1) + (1 + n) * (1 - ζ))
        - s * (c * r / ζ) * (1 - (n * (s - 1) + (1 + n) * (1 - ζ)))
      = ζ * (1 + k * r) + k * (1 - n) * r * (s - ζ) + n * (s - ζ) ^ 2 * (1 + c * r / ζ) := by
  subst hr hk
  field_simp
  ring

/-- Part (iii): more susceptible people than at the equilibrium. -/
theorem first_branch_right {c r : ℝ} (hζ0 : 0 < ζ) (hr0 : 0 < r) (hr : r = 1 - ζ) (hn0 : 0 ≤ n)
    (hc0 : 0 < c) (hc1 : c < 1) (hc : c * (1 + ℓ) = 1 + n) (hs : 1 < s) (hX : 0 ≤ X)
    (hX1 : c * r / ζ * (1 - ℓ * (s - 1)) ≤ X) : 0 < core n s ζ (-(c * r / ζ)) + log (1 + X) := by
  refine core_neg_pos (by linarith) hX (first_branch_M (k := 1 - c) hζ0 hr rfl).symm ?_
    (Or.inr (by nlinarith : 1 < s * (1 + X)).ne')
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - c := ⟨_, rfl⟩
  rw [← hk]
  obtain ⟨u, hu⟩ : ∃ u, u = s - 1 := ⟨_, rfl⟩
  have hs' : s = 1 + u := by linarith
  have hζ' : ζ = 1 - r := by linarith
  have hu0 : 0 < u := by linarith
  have hk0 : 0 < k := by linarith
  have hk1 : k < 1 := by linarith
  set M := ζ * (1 + k * r) + k * (1 - n) * r * (s - ζ) + n * (s - ζ) ^ 2 * (1 + c * r / ζ) with hM
  have h1 : ζ + k * r * (1 + u) + n * u * (u + r) ≤ M := by
    have h2 : 0 ≤ n * (s - ζ) ^ 2 * (c * r / ζ) := by positivity
    have h3 : M - n * (s - ζ) ^ 2 * (c * r / ζ) - (ζ + k * r * (1 + u) + n * u * (u + r))
        = n * (u + r) * (r * (1 - k)) := by rw [hM, hs', hζ']; ring
    have h4 : 0 ≤ n * (u + r) * (r * (1 - k)) :=
      mul_nonneg (by positivity) (mul_nonneg hr0.le (by linarith))
    linarith
  have h2 : ζ + c * r * (1 - ℓ * u) ≤ ζ * (1 + X) := by
    have h3 := mul_le_mul_of_nonneg_left hX1 hζ0.le
    have h4 : ζ * (c * r / ζ * (1 - ℓ * (s - 1))) = c * r * (1 - ℓ * u) := by rw [hu]; field_simp
    linarith
  have hZ : 0 ≤ M - ζ := by
    have : 0 ≤ k * r * (1 + u) + n * u * (u + r) := by positivity
    linarith
  have h5 : ζ * (M - ζ) ≤ ζ * (1 + X) * (M - ζ) := by
    have : 0 ≤ ζ * X * (M - ζ) := by positivity
    linarith
  have h6 : ζ * (k * r + c * ℓ * r * u) ≤ ζ * (M - ζ) := by
    refine mul_le_mul_of_nonneg_left ?_ hζ0.le
    have h7 : c * ℓ = k + n := by rw [hk]; linarith
    rw [h7]
    have : 0 ≤ n * u ^ 2 := by positivity
    nlinarith
  have h8 : ζ * 1 ≤ ζ * (M * (1 + X)) := by
    have h9 := mul_le_mul_of_nonneg_left h2 hζ0.le
    have h10 : ζ * (ζ + c * r * (1 - ℓ * u)) = ζ * 1 - ζ * (k * r + c * ℓ * r * u) := by
      rw [hk, hζ']; ring
    linarith
  exact le_of_mul_le_mul_left h8 hζ0

/-- Part (i): `s ≤ ζ`. -/
theorem first_branch_left {c r : ℝ} (hζ0 : 0 < ζ) (hr0 : 0 < r) (hr : r = 1 - ζ) (hn0 : 0 ≤ n)
    (hc0 : 0 < c) (hc1 : c < 1) (hc : c * (1 + ℓ) = 1 + n) (hs0 : 0 < s) (hs : s ≤ ζ) (hX : 0 ≤ X)
    (hX1 : c * r / ζ * (1 - ℓ * (s - 1)) ≤ X) : 0 < core n s ζ (-(c * r / ζ)) + log (1 + X) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - c := ⟨_, rfl⟩
  have hk0 : 0 < k := by linarith
  have hX0 : 0 < 1 + X := by linarith
  have e : core n s ζ (-(c * r / ζ)) = ζ / s - 1 + log s + k * r
      + n * (ζ - s) * ((1 - s) / s - c * r / ζ) := by
    unfold core
    rw [hfun_inv_eq, hk, hr]
    field_simp
    ring
  have h1 := log_le_sub_one_of_pos (div_pos hζ0 hs0)
  rw [log_div hζ0.ne' hs0.ne'] at h1
  have h2 : 0 ≤ (1 - s) / s - c * r / ζ := by
    rw [sub_nonneg, div_le_div_iff₀ hζ0 hs0]
    have h3 : c * r * s ≤ 1 * r * ζ := mul_le_mul (mul_le_mul_of_nonneg_right hc1.le hr0.le) hs hs0.le
      (by positivity)
    nlinarith
  have h3 : 0 ≤ n * (ζ - s) * ((1 - s) / s - c * r / ζ) :=
    mul_nonneg (mul_nonneg hn0 (by linarith)) h2
  have h4 : 1 - k * r + (k + n) * r ^ 2 ≤ ζ * (1 + X) := by
    have h5 := mul_le_mul_of_nonneg_left hX1 hζ0.le
    have h6 : ζ * (c * r / ζ * (1 - ℓ * (s - 1))) = c * r + c * ℓ * r * (1 - s) := by field_simp; ring
    have h7 : c * ℓ = k + n := by rw [hk]; linarith
    rw [h6, h7] at h5
    have h8 : (k + n) * r * r ≤ (k + n) * r * (1 - s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h5 : 1 - (1 + k * r) < log (ζ * (1 + X)) := by
    refine log_ge_of_mul_lt (by positivity) ?_
    have h6 : (1 + k * r) * (1 - k * r + (k + n) * r ^ 2) ≤ (1 + k * r) * (ζ * (1 + X)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h7 : (1 + k * r) * (1 - k * r + (k + n) * r ^ 2)
        = 1 + (k * (1 - k) + n) * r ^ 2 + k * r * ((k + n) * r ^ 2) := by ring
    have h8 : 0 < k * (1 - k) := mul_pos hk0 (by linarith)
    have h9 : 0 < (k * (1 - k) + n) * r ^ 2 := by positivity
    have h10 : 0 ≤ k * r * ((k + n) * r ^ 2) := by positivity
    linarith
  rw [log_mul hζ0.ne' hX0.ne'] at h5
  rw [e]
  linarith

/-- The polynomial inequality of part (ii). Here `o = f * k`. -/
theorem first_branch_poly {r o k : ℝ} (hζ0 : 0 < ζ) (hr0 : 0 < r) (hr : ζ + r = 1) (ho0 : 0 < o) (hok : o ≤ k)
    (hk1 : k < 1) :
    0 < k * r ^ 2 * (ζ + r * o) + ζ ^ 2 * (1 - k * r / 4) + ζ * k * r * (ζ + r * o) - ζ * o
      + ζ * o * k * r * (ζ + r * o) := by
  have hr1 : r < 1 := by linarith
  have ho1 : o < 1 := by linarith
  have hs0 : 0 < ζ + r * o := by positivity
  have h2 : 0 < ζ ^ 2 * (1 - o) - ζ ^ 2 * o * r / 4 + o ^ 2 * r ^ 2 + ζ ^ 2 * o ^ 2 * r := by
    rcases le_total o (3 / 4) with h | h
    · have h3 : ζ ^ 2 * (o * r) ≤ ζ ^ 2 * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      have h4 : ζ ^ 2 * (1 / 4) ≤ ζ ^ 2 * (1 - o) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h5 : 0 < o ^ 2 * r ^ 2 := by positivity
      have h6 : 0 < ζ ^ 2 * o ^ 2 * r := by positivity
      linarith
    · have h3 : 0 ≤ ζ ^ 2 * (1 - o) := mul_nonneg (sq_nonneg _) (by linarith)
      have h4 : 0 < o * r * (o * r + ζ ^ 2 * o - ζ ^ 2 / 4) := by
        refine mul_pos (by positivity) ?_
        nlinarith [mul_pos ho0 hr0, sq_nonneg ζ]
      linarith
  have h3 : 0 < ζ * r ^ 2 * o ^ 3 := by positivity
  have hζ' : ζ = 1 - r := by linarith
  have e : k * r ^ 2 * (ζ + r * o) + ζ ^ 2 * (1 - k * r / 4) + ζ * k * r * (ζ + r * o) - ζ * o
      + ζ * o * k * r * (ζ + r * o)
      = (k - o) * (r * (ζ + r * o) + ζ * r * o * (ζ + r * o) - ζ ^ 2 * r / 4)
        + (ζ ^ 2 * (1 - o) - ζ ^ 2 * o * r / 4 + o ^ 2 * r ^ 2 + ζ ^ 2 * o ^ 2 * r)
        + ζ * r ^ 2 * o ^ 3 := by
    rw [hζ']; ring
  have h4 : 0 ≤ (k - o) * (r * (ζ + r * o) + ζ * r * o * (ζ + r * o) - ζ ^ 2 * r / 4) := by
    refine mul_nonneg (by linarith) ?_
    have h5 : 0 ≤ ζ * r * o * (ζ + r * o) := by positivity
    have h6 : ζ ^ 2 * r ≤ r * (ζ + r * o) := by
      have : ζ ^ 2 ≤ ζ := by nlinarith
      nlinarith [mul_pos hr0 (mul_pos hr0 ho0)]
    nlinarith [mul_pos hζ0 hr0]
  rw [e]
  linarith

/-- The loss in the last case of part (ii). -/
theorem first_branch_loss_le {r k o q e d : ℝ} (hζ0 : 0 < ζ) (hr0 : 0 < r) (hk0 : 0 < k) (hk1 : k < 1)
    (hn0 : 0 ≤ n) (hb : n * k * r ≤ ζ) (ho0 : 0 < o) (ho : o * r = e) (hq0 : 0 ≤ q)
    (hq : q * ζ = n * k * r) (hd : d = n * e * (k * r - e)) :
    d ≤ q * ζ * (r * (o * (1 - o))) ∧ d ≤ ζ * (k * r) / 4 := by
  have hd1 : d ≤ q * ζ * (r * (o * (1 - o))) := by
    have h1 : d * k = q * ζ * (r * (o * (k - o))) := by rw [hd, hq, ← ho]; ring
    have h2 : q * ζ * (r * (o * (k - o))) ≤ q * ζ * (r * (o * (1 - o))) * k := by
      have h3 : 0 ≤ q * ζ * (r * (o * (o * (1 - k)))) := by
        have : 0 ≤ 1 - k := by linarith
        positivity
      nlinarith
    exact le_of_mul_le_mul_right (h1.le.trans h2) hk0
  have hd2 : d ≤ ζ * (k * r) / 4 := by
    have h1 : n * e * (k * r - e) * (4 * (k * r)) ≤ n * k * r * (k * r) * (k * r) := by
      have : 0 ≤ n * (k * r) * (k * r - 2 * e) ^ 2 := by positivity
      nlinarith
    have h2 : n * k * r * (k * r) * (k * r) ≤ ζ * (k * r) * (k * r) := by
      have := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (k * r) * (k * r))
      linarith
    have h3 : d * (4 * (k * r)) ≤ ζ * (k * r) / 4 * (4 * (k * r)) := by rw [hd]; linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  exact ⟨hd1, hd2⟩

/-- The product in the last case of part (ii). -/
theorem first_branch_product {r k o q d : ℝ} (hζ0 : 0 < ζ) (hr0 : 0 < r) (hr : r = 1 - ζ) (hk0 : 0 < k)
    (hk1 : k < 1) (hs0 : 0 < s) (hkrs : k * r * s < r) (ho0 : 0 < o) (hok : o < k) (hsr : s = ζ + r * o)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd1 : d ≤ q * ζ * (r * (o * (1 - o)))) (hd2 : d ≤ ζ * (k * r) / 4) :
    ζ < (1 - k * r * s + q * ζ * (r * (1 - o))) * (ζ + k * r * s - d) := by
  have hr1 : r < 1 := by linarith
  have hw : 1 - s = r * (1 - o) := by rw [hsr, hr]; ring
  have hpoly := first_branch_poly hζ0 hr0 (by linarith) ho0 hok.le hk1
  rw [← hsr] at hpoly
  have ho1 : 0 < 1 - o := by linarith
  -- the product minus `ζ`
  have e2 : (1 - k * r * s + q * ζ * (r * (1 - o))) * (ζ + k * r * s - d) - ζ
      = k * r * s * (r - k * r * s) - (1 - k * r * s) * d
        + q * ζ * (r * (1 - o)) * (ζ + k * r * s - d) := by rw [hr]; ring
  have h1 : (1 - k * r * s) * d ≤ (1 - k * r * s) * (q * ζ * (r * (o * (1 - o)))) :=
    mul_le_mul_of_nonneg_left hd1 (by linarith)
  have h2 : q * ζ * (r * (1 - o)) * (ζ + k * r * s - ζ * (k * r) / 4)
      ≤ q * ζ * (r * (1 - o)) * (ζ + k * r * s - d) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : k * r * s * (r * (r * (1 - o))) ≤ k * r * s * (r - k * r * s) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : r * (1 - o) ≤ 1 - k * s := by
      have : k * s = k - k * (r * (1 - o)) := by rw [← hw]; ring
      nlinarith [mul_pos hr0 ho1]
    nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B = ζ + k * r * s - ζ * (k * r) / 4 - (1 - k * r * s) * o := ⟨_, rfl⟩
  have h4 : 0 < r * (1 - o) * (k * r ^ 2 * s + q * (ζ * B)) := by
    refine mul_pos (by positivity) ?_
    rcases le_or_gt 0 B with h5 | h5
    · have : 0 < k * r ^ 2 * s := by positivity
      positivity
    · have h6 : ζ * B ≤ q * (ζ * B) := by
        have : ζ * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hζ0.le h5.le
        nlinarith
      have h7 : k * r ^ 2 * s + ζ * B = k * r ^ 2 * s + ζ ^ 2 * (1 - k * r / 4) + ζ * k * r * s - ζ * o
          + ζ * o * k * r * s := by rw [hB]; ring
      linarith
  have h5 : r * (1 - o) * (k * r ^ 2 * s + q * (ζ * B))
      = k * r * s * (r * (r * (1 - o))) - (1 - k * r * s) * (q * ζ * (r * (o * (1 - o))))
        + q * ζ * (r * (1 - o)) * (ζ + k * r * s - ζ * (k * r) / 4) := by rw [hB]; ring
  linarith

theorem first_branch_loss {r k e : ℝ} (hζ0 : 0 < ζ) (hr0 : 0 < r) (hr : r = 1 - ζ) (hk0 : 0 < k)
    (hk1 : k < 1) (hn0 : 0 ≤ n) (hb : n * k * r ≤ ζ) (hs0 : 0 < s) (he : e = s - ζ) (hkrs : k * r * s < r)
    (he0 : 0 < e) (h : e < k * r) :
    0 ≤ ζ + k * r * s + n * e * (e - k * r) ∧
      ζ < (1 - k * r * s + n * k * r * (1 - s)) * (ζ + k * r * s + n * e * (e - k * r)) := by
  obtain ⟨o, ho⟩ : ∃ o, o * r = e := ⟨e / r, by field_simp⟩
  have ho0 : 0 < o := by
    by_contra h1
    push Not at h1
    nlinarith
  have hok : o < k := by
    by_contra h1
    push Not at h1
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q * ζ = n * k * r := ⟨n * k * r / ζ, by field_simp⟩
  have hq0 : 0 ≤ q := by
    by_contra h1
    push Not at h1
    have : 0 ≤ n * k * r := by positivity
    nlinarith
  have hq1 : q ≤ 1 := by
    by_contra h1
    push Not at h1
    nlinarith
  have hsr : s = ζ + r * o := by linarith
  have hw : 1 - s = r * (1 - o) := by rw [hsr, hr]; ring
  obtain ⟨d, hd⟩ : ∃ d, d = n * e * (k * r - e) := ⟨_, rfl⟩
  obtain ⟨hd1, hd2⟩ := first_branch_loss_le hζ0 hr0 hk0 hk1 hn0 hb ho0 ho hq0 hq hd
  have hLd : ζ + k * r * s + n * e * (e - k * r) = ζ + k * r * s - d := by rw [hd]; ring
  have hkr : k * r < 1 := by nlinarith
  have e1 : n * k * r * (1 - s) = q * ζ * (r * (1 - o)) := by rw [← hq, hw]
  rw [hLd, e1]
  refine ⟨?_, first_branch_product hζ0 hr0 hr hk0 hk1 hs0 hkrs ho0 hok hsr hq0 hq1 hd1 hd2⟩
  have h1 : 0 ≤ k * r * s := by positivity
  nlinarith

/-- Part (ii): `ζ < s ≤ 1`. The hypothesis `hb` is (13), which says that the first branch is valid. -/
theorem first_branch_mid {c r : ℝ} (hζ0 : 0 < ζ) (hr0 : 0 < r) (hr : r = 1 - ζ) (hn0 : 0 ≤ n)
    (hc0 : 0 < c) (hc1 : c < 1) (hc : c * (1 + ℓ) = 1 + n) (hb : n * (1 - c) * r ≤ ζ) (hs : ζ < s) (hs1 : s ≤ 1)
    (hX : 0 ≤ X) (hX1 : c * r / ζ * (1 - ℓ * (s - 1)) ≤ X) :
    0 < core n s ζ (-(c * r / ζ)) + log (1 + X) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - c := ⟨_, rfl⟩
  have hk0 : 0 < k := by linarith
  have hk1 : k < 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hX0 : 0 < 1 + X := by linarith
  rw [← hk] at hb
  obtain ⟨e, he⟩ : ∃ e, e = s - ζ := ⟨_, rfl⟩
  have he0 : 0 < e := by linarith
  set M := 1 + (s - 1) * (n * (s - 1) + (1 + n) * (1 - ζ))
        - s * (c * r / ζ) * (1 - (n * (s - 1) + (1 + n) * (1 - ζ))) with hM
  -- the two factors
  have hE : 1 - k * r * s + n * k * r * (1 - s) ≤ ζ * (1 + X) := by
    have h5 := mul_le_mul_of_nonneg_left hX1 hζ0.le
    have h6 : ζ * (c * r / ζ * (1 - ℓ * (s - 1))) = c * r + c * ℓ * r * (1 - s) := by field_simp; ring
    have h7 : c * ℓ = k + n := by rw [hk]; linarith
    rw [h6, h7] at h5
    have h8 : 0 ≤ n * (1 - k) * r * (1 - s) :=
      mul_nonneg (mul_nonneg (mul_nonneg hn0 (by linarith)) hr0.le) (by linarith)
    have h9 : c = 1 - k := by linarith
    rw [h9] at h5
    nlinarith
  have hL : ζ + k * r * s + n * e * (e - k * r) ≤ M := by
    have h1 : M = ζ + k * r * s + n * e * (e - k * r) + n * e ^ 2 * (c * r / ζ) := by
      rw [hM, first_branch_M hζ0 hr hk, he]; ring
    have h2 : 0 ≤ n * e ^ 2 * (c * r / ζ) := by positivity
    linarith
  have hkrs : k * r * s ≤ r := by
    have h1 : k * s ≤ 1 := by nlinarith
    nlinarith
  have hr1 : r < 1 := by linarith
  have hE0 : 0 < 1 - k * r * s + n * k * r * (1 - s) := by
    have : 0 ≤ n * k * r * (1 - s) := mul_nonneg (by positivity) (by linarith)
    linarith
  -- it is enough to compare the two lower bounds
  have main : ∀ L, 0 ≤ L → L ≤ M → ζ < (1 - k * r * s + n * k * r * (1 - s)) * L →
      0 < core n s ζ (-(c * r / ζ)) + log (1 + X) := fun L hL0 hLM h => by
    have h1 : ζ < ζ * (1 + X) * M := h.trans_le (mul_le_mul hE hLM hL0 (by positivity))
    have h2 : 1 < M * (1 + X) := by
      have : ζ * 1 < ζ * (M * (1 + X)) := by linarith
      exact lt_of_mul_lt_mul_left this hζ0.le
    exact core_neg_pos hs0 hX hM h2.le (Or.inl h2)
  rcases eq_or_lt_of_le hs1 with rfl | hs2
  · have hX' : 0 < X := lt_of_lt_of_le (by simp only [sub_self, mul_zero, sub_zero, mul_one]; positivity) hX1
    have h1 : ζ ≤ ζ * (1 + X) * M := by
      have h2 : ζ + k * r * 1 ≤ M := by
        have : 0 ≤ n * e * (e - k * r) := by
          have : 0 ≤ e - k * r := by rw [he, ← hr]; nlinarith
          positivity
        linarith
      have h3 : 1 - k * r * 1 ≤ ζ * (1 + X) := by
        have : n * k * r * (1 - 1) = 0 := by ring
        linarith
      have h4 : (1 - k * r * 1) * (ζ + k * r * 1) ≤ ζ * (1 + X) * M :=
        mul_le_mul h3 h2 (by positivity) (by positivity)
      have h5 : (1 - k * r * 1) * (ζ + k * r * 1) = ζ + k * r * (r - k * r) := by rw [hr]; ring
      have h6 : 0 ≤ k * r * (r - k * r) := mul_nonneg (by positivity) (by linarith)
      linarith
    refine core_neg_pos hs0 hX hM ?_ (Or.inr (by linarith : 1 < 1 * (1 + X)).ne')
    have : ζ * 1 ≤ ζ * (M * (1 + X)) := by linarith
    exact le_of_mul_le_mul_left this hζ0
  have hkrs' : k * r * s < r := by
    have h1 : k * s < 1 := by nlinarith
    nlinarith
  rcases le_or_gt (k * r) e with h | h
  · refine main (ζ + k * r * s) (by positivity) ?_ ?_
    · have : 0 ≤ n * e * (e - k * r) := mul_nonneg (by positivity) (by linarith)
      linarith
    · have h1 : (1 - k * r * s) * (ζ + k * r * s) ≤ (1 - k * r * s + n * k * r * (1 - s)) * (ζ + k * r * s) := by
        have : 0 ≤ n * k * r * (1 - s) := mul_nonneg (by positivity) (by linarith)
        have : 0 ≤ n * k * r * (1 - s) * (ζ + k * r * s) := by positivity
        linarith
      have h2 : (1 - k * r * s) * (ζ + k * r * s) = ζ + k * r * s * (r - k * r * s) := by rw [hr]; ring
      have h3 : 0 < k * r * s * (r - k * r * s) := mul_pos (by positivity) (by linarith)
      linarith
  · obtain ⟨h1, h2⟩ := first_branch_loss hζ0 hr0 hr hk0 hk1 hn0 hb hs0 (by linarith) hkrs' he0 h
    exact main _ h1 hL h2

end SIRS.FatalNetwork
