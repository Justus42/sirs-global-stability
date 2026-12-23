module

public import SIRS.VaccinatedNetwork.Excess

@[expose] public section

/-!
# The kernel inequality without vaccination, more immune people than at the equilibrium

Notation of `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md`, section 5, with `p = 1 / ζ ≤ 1`, `t = s / ζ` and
`m = M / ζ`. In contrast to the hand proof, `m` stays free and `p` is eliminated first. Then all cases reduce to
`log x ≥ 1 - 1 / x`.
-/

namespace SIRS.VaccinatedNetwork.Kernel

open Real

theorem hfun_inv {t : ℝ} : hfun (1 / t) = log t + 1 / t - 1 := by
  unfold hfun; rw [one_div, log_inv]; ring

theorem eq_one_of_hfun_inv {t : ℝ} (ht : 0 < t) (h : hfun (1 / t) ≤ 0) : t = 1 := by
  by_contra h1
  have : (1 / t : ℝ) ≠ 1 := fun h2 => h1 (by rw [div_eq_iff ht.ne', one_mul] at h2; exact h2.symm)
  exact absurd (hfun_pos (one_div_pos.2 ht) this) (not_lt.2 h)

theorem log_ge_of_one_le {t : ℝ} (ht : 1 ≤ t) : 2 * (t - 1) ≤ (t + 1) * log t := by
  have h1 : 0 < t + 1 := by linarith
  have h := two_mul_le_log (g := (t - 1) / (t + 1)) (div_nonneg (by linarith) h1.le)
    ((div_lt_one h1).2 (by linarith))
  have h3 : 1 + (t - 1) / (t + 1) = t * (2 / (t + 1)) := by field_simp; ring
  have h4 : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  have h5 : 0 < 2 / (t + 1) := by positivity
  rw [h3, h4, log_mul (by linarith) h5.ne', add_sub_cancel_right, mul_div_assoc', div_le_iff₀ h1] at h
  linarith

/-- The case of a large `m`. -/
theorem large {t β k m : ℝ} (ht : 0 < t) (hβ : 0 < β) (hk0 : 0 < k) (hk1 : k ≤ 1) (hkβ : k * β ≤ 1)
    (hm : 1 + β ≤ m) (htm : t ≤ m) :
    0 ≤ hfun (1 / t) + k * ((m - (1 + β)) * (m - t - β) / m) ∧
      (hfun (1 / t) + k * ((m - (1 + β)) * (m - t - β) / m) = 0 → t = 1) := by
  have hm0 : 0 < m := by linarith
  have hh := hfun_nonneg (one_div_pos.2 ht)
  rcases le_or_gt (t + β) m with h | h
  · have h1 : 0 ≤ k * ((m - (1 + β)) * (m - t - β) / m) :=
      mul_nonneg hk0.le (div_nonneg (mul_nonneg (by linarith) (by linarith)) hm0.le)
    exact ⟨by linarith, fun h2 => eq_one_of_hfun_inv ht (by linarith)⟩
  -- now `t > 1`
  obtain ⟨j, hj⟩ : ∃ j, j = t + β - m := ⟨_, rfl⟩
  have hj0 : 0 < j := by linarith
  have hjt : 0 ≤ t - 1 - j := by linarith
  have ht1 : 1 < t := by linarith
  suffices h2 : k * (j * (t - 1 - j)) < t * hfun (1 / t) by
    have h3 : t * hfun (1 / t) ≤ m * hfun (1 / t) := mul_le_mul_of_nonneg_right htm hh
    have h4 : k * ((m - (1 + β)) * (m - t - β) / m) = -(k * (j * (t - 1 - j))) / m := by
      rw [hj]; ring
    have h5 : 0 < hfun (1 / t) + k * ((m - (1 + β)) * (m - t - β) / m) := by
      rw [h4]
      have : hfun (1 / t) + -(k * (j * (t - 1 - j))) / m
          = (m * hfun (1 / t) - k * (j * (t - 1 - j))) / m := by field_simp; ring
      rw [this]
      exact div_pos (by linarith) hm0
    exact ⟨h5.le, fun h => absurd h h5.ne'⟩
  have e : t * hfun (1 / t) = t * log t + 1 - t := by rw [hfun_inv]; field_simp
  rw [e]
  rcases lt_or_ge t 3 with h3 | h3
  · have h4 := log_ge_of_one_le ht1.le
    have h5 : k * (j * (t - 1 - j)) ≤ 1 * (j * (t - 1 - j)) :=
      mul_le_mul_of_nonneg_right hk1 (mul_nonneg hj0.le hjt)
    have h6 := sq_nonneg (t - 1 - 2 * j)
    have h7 : (t - 1) ^ 2 * (t + 1) < (t - 1) ^ 2 * 4 :=
      mul_lt_mul_of_pos_left (by linarith) (by have : 0 < t - 1 := by linarith
                                               positivity)
    have h8 := mul_le_mul_of_nonneg_left h4 ht.le
    have h9 : 0 < (t + 1) * (t * log t + 1 - t - j * (t - 1 - j)) := by
      have h10 := mul_nonneg (by linarith : 0 ≤ t + 1) h6
      linarith
    have := pos_of_mul_pos_right h9 (by linarith)
    linarith
  · have h4 : 1 < log 3 := by
      rw [lt_log_iff_exp_lt (by norm_num)]; exact exp_one_lt_three
    have h5 : log 3 + (1 - 3 / t) ≤ log t := by
      have := one_sub_inv_le_log_of_pos (div_pos ht three_pos)
      rw [log_div ht.ne' three_ne_zero, inv_div] at this
      linarith
    have h6 : t * (2 - 3 / t) < t * log t := mul_lt_mul_of_pos_left (by linarith) ht
    have h7 : t * (2 - 3 / t) = 2 * t - 3 := by field_simp
    have h8 : k * (j * (t - 1 - j)) ≤ t - 2 := by
      rcases le_total j 1 with h9 | h9
      · have h10 : k * (j * (t - 1 - j)) ≤ 1 * (j * (t - 1 - j)) :=
          mul_le_mul_of_nonneg_right hk1 (mul_nonneg hj0.le hjt)
        have h11 := mul_nonneg (sub_nonneg.2 h9) (by linarith : 0 ≤ t - 2 - j)
        linarith
      · have h10 : k * j ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hk0.le).trans hkβ
        have h11 := mul_le_mul_of_nonneg_right h10 hjt
        linarith
    linarith

/-- `β ≤ 1`. -/
theorem immune_large_small {t p β m : ℝ} (ht : 0 < t) (hp : 0 < p) (hp1 : p ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (htm : t ≤ m) :
    0 ≤ log t - log p + 1 / t - 1 - (1 + β) - t - β + m + (1 + β) * (t + p - 1 + β) / m ∧
      (log t - log p + 1 / t - 1 - (1 + β) - t - β + m + (1 + β) * (t + p - 1 + β) / m = 0 →
        t = 1 ∧ p = 1) := by
  have hm0 : 0 < m := ht.trans_le htm
  rcases le_total (1 + β) m with h | h
  · obtain ⟨h1, h2⟩ := large ht hβ one_pos le_rfl (by linarith) h htm
    have h3 : 0 ≤ -log p - (1 - p) := by linarith [log_le_sub_one_of_pos hp]
    have h4 : 0 ≤ (1 - p) * (m - (1 + β)) / m :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hm0.le
    have e : log t - log p + 1 / t - 1 - (1 + β) - t - β + m + (1 + β) * (t + p - 1 + β) / m
        = (hfun (1 / t) + 1 * ((m - (1 + β)) * (m - t - β) / m)) + (-log p - (1 - p))
          + (1 - p) * (m - (1 + β)) / m := by
      rw [hfun_inv]; field_simp; ring
    rw [e]
    refine ⟨by linarith, fun h5 => ⟨h2 (by linarith), ?_⟩⟩
    by_contra h6
    linarith [log_lt_sub_one_of_pos hp h6]
  · obtain ⟨v, hv⟩ : ∃ v, v = m / (1 + β) := ⟨_, rfl⟩
    have hd : 0 < 1 + β := by linarith
    have hmv : m = (1 + β) * v := by rw [hv]; field_simp
    have hv0 : 0 < v := hv ▸ div_pos hm0 hd
    have hv1 : v ≤ 1 := hv ▸ (div_le_one hd).2 h
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = t / v := ⟨_, rfl⟩
    have hτ0 : 0 < τ := hτ ▸ div_pos ht hv0
    have htv : t = τ * v := by rw [hτ]; field_simp
    have hτβ : τ ≤ 1 + β := by
      rw [hτ, div_le_iff₀ hv0]; linarith
    have hpv : 0 < p / v := div_pos hp hv0
    have h1 := hfun_nonneg hpv
    have h2 := hfun_nonneg (one_div_pos.2 hτ0)
    have h3 : 0 ≤ (1 / τ - 1) * (1 - τ * v) + β * (1 - v) := by
      rcases le_total τ 1 with h4 | h4
      · have h5 : 1 ≤ 1 / τ := (one_le_div hτ0).2 h4
        have h6 : τ * v ≤ 1 := (mul_le_of_le_one_left hv0.le h4).trans hv1
        exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hβ.le (by linarith))
      · have h5 : (τ - 1) * (1 - v) ≤ β * (1 - v) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h6 : (1 / τ - 1) * (1 - τ * v) + (τ - 1) * (1 - v) = (τ - 1) ^ 2 / τ := by
          field_simp; ring
        have h7 : 0 ≤ (τ - 1) ^ 2 / τ := by positivity
        linarith
    have h4 : 0 ≤ (1 - v) / v * ((1 / τ - 1) * (1 - τ * v) + β * (1 - v)) :=
      mul_nonneg (div_nonneg (by linarith) hv0.le) h3
    have e : log t - log p + 1 / t - 1 - (1 + β) - t - β + m + (1 + β) * (t + p - 1 + β) / m
        = hfun (p / v) + hfun (1 / τ) + (1 - v) / v * ((1 / τ - 1) * (1 - τ * v) + β * (1 - v)) := by
      rw [hfun_inv, hfun, log_div hp.ne' hv0.ne', hmv, htv, log_mul hτ0.ne' hv0.ne']
      field_simp
      ring
    rw [e]
    refine ⟨by linarith, fun h5 => ?_⟩
    have h6 : τ = 1 := eq_one_of_hfun_inv hτ0 (by linarith)
    have h7 : (1 - v) / v * ((1 / τ - 1) * (1 - τ * v) + β * (1 - v)) = 0 := by linarith
    have h8 : v = 1 := by
      rw [h6] at h7
      have h8 : β * (1 - v) ^ 2 / v = 0 := by rw [← h7]; ring
      rw [div_eq_zero_iff] at h8
      have h9 := (mul_eq_zero.1 (h8.resolve_right hv0.ne')).resolve_left hβ.ne'
      linarith [(pow_eq_zero_iff two_ne_zero).1 h9]
    refine ⟨by rw [htv, h6, h8, one_mul], ?_⟩
    by_contra h9
    rw [h8, div_one] at h1 h5
    linarith [hfun_pos hp h9]

/-- `1 ≤ β`, with `k = 1 / β`. -/
theorem immune_large_large {t p β k m : ℝ} (ht : 0 < t) (hp : 0 < p) (hp1 : p ≤ 1) (hβ : 1 ≤ β)
    (hk : k * β = 1) (htm : t ≤ m) :
    0 ≤ log t - log p + 1 / t - 1 + k * (-(1 + β) - t - β + m + (1 + β) * (t + β * p) / m) ∧
      (log t - log p + 1 / t - 1 + k * (-(1 + β) - t - β + m + (1 + β) * (t + β * p) / m) = 0 →
        t = 1 ∧ p = 1) := by
  have hm0 : 0 < m := ht.trans_le htm
  have hβ0 : 0 < β := by linarith
  have hk0 : 0 < k := pos_of_mul_pos_left (by linarith : 0 < k * β) hβ0.le
  have hkβ : k = 1 / β := by rw [eq_div_iff hβ0.ne', hk]
  have hk1 : k ≤ 1 := by rw [hkβ]; exact (div_le_one hβ0).2 hβ
  rcases le_total (1 + β) m with h | h
  · obtain ⟨h1, h2⟩ := large ht hβ0 hk0 hk1 hk.le h htm
    have h3 : 0 ≤ -log p - (1 - p) := by linarith [log_le_sub_one_of_pos hp]
    have h4 : 0 ≤ (1 - p) * (m - (1 + β)) / m :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hm0.le
    have e : log t - log p + 1 / t - 1 + k * (-(1 + β) - t - β + m + (1 + β) * (t + β * p) / m)
        = (hfun (1 / t) + k * ((m - (1 + β)) * (m - t - β) / m)) + (-log p - (1 - p))
          + (1 - p) * (m - (1 + β)) / m := by
      rw [hfun_inv, hkβ]; field_simp; ring
    rw [e]
    refine ⟨by linarith, fun h5 => ⟨h2 (by linarith), ?_⟩⟩
    by_contra h6
    linarith [log_lt_sub_one_of_pos hp h6]
  · obtain ⟨v, hv⟩ : ∃ v, v = m / (1 + β) := ⟨_, rfl⟩
    have hd : 0 < 1 + β := by linarith
    have hmv : m = (1 + β) * v := by rw [hv]; field_simp
    have hv0 : 0 < v := hv ▸ div_pos hm0 hd
    have hv1 : v ≤ 1 := hv ▸ (div_le_one hd).2 h
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = t / v := ⟨_, rfl⟩
    have hτ0 : 0 < τ := hτ ▸ div_pos ht hv0
    have htv : t = τ * v := by rw [hτ]; field_simp
    have hpv : 0 < p / v := div_pos hp hv0
    have h1 := hfun_nonneg hpv
    have h2 := hfun_nonneg (one_div_pos.2 hτ0)
    have e : log t - log p + 1 / t - 1 + k * (-(1 + β) - t - β + m + (1 + β) * (t + β * p) / m)
        = hfun (p / v) + (hfun (1 / τ) + (1 - v) * (1 / (τ * v) - 1 - k * (1 - τ))) := by
      rw [hfun_inv, hfun, log_div hp.ne' hv0.ne', hmv, htv, log_mul hτ0.ne' hv0.ne', hkβ]
      field_simp
      ring
    have h3 : 0 ≤ hfun (1 / τ) + (1 - v) * (1 / (τ * v) - 1 - k * (1 - τ)) ∧
        (hfun (1 / τ) + (1 - v) * (1 / (τ * v) - 1 - k * (1 - τ)) = 0 → τ = 1) := by
      rcases le_total τ 1 with h4 | h4
      · have h5 : k * (1 - τ) ≤ 1 * (1 - τ) := mul_le_mul_of_nonneg_right hk1 (by linarith)
        have h6 : 1 / τ ≤ 1 / (τ * v) :=
          one_div_le_one_div_of_le (mul_pos hτ0 hv0) (mul_le_of_le_one_right hτ0.le hv1)
        have h7 : 2 - τ ≤ 1 / τ := by
          rw [le_div_iff₀ hτ0]; linarith [sq_nonneg (τ - 1)]
        have h8 : 0 ≤ (1 - v) * (1 / (τ * v) - 1 - k * (1 - τ)) :=
          mul_nonneg (by linarith) (by linarith)
        exact ⟨by linarith, fun h => eq_one_of_hfun_inv hτ0 (by linarith)⟩
      · have h5 : 0 ≤ (1 - v) * (k * (τ - 1)) :=
          mul_nonneg (by linarith) (mul_nonneg hk0.le (by linarith))
        obtain ⟨g, hg⟩ : ∃ g, g = √τ := ⟨_, rfl⟩
        have hg0 : 0 < g := hg ▸ sqrt_pos.2 hτ0
        have hgτ : τ = g * g := by rw [hg, mul_self_sqrt hτ0.le]
        have h6 : hfun (1 / τ) + (1 - v) * (1 / (τ * v) - 1)
            = 2 * hfun (1 / g) + (1 - g * v) ^ 2 / (g ^ 2 * v) := by
          rw [hfun_inv, hfun_inv, hgτ, log_mul hg0.ne' hg0.ne']
          field_simp
          ring
        have h7 : 0 ≤ (1 - g * v) ^ 2 / (g ^ 2 * v) := by positivity
        have h8 := hfun_nonneg (one_div_pos.2 hg0)
        have h9 : hfun (1 / τ) + (1 - v) * (1 / (τ * v) - 1 - k * (1 - τ))
            = (hfun (1 / τ) + (1 - v) * (1 / (τ * v) - 1)) + (1 - v) * (k * (τ - 1)) := by ring
        rw [h9, h6]
        refine ⟨by linarith, fun h => ?_⟩
        have : g = 1 := eq_one_of_hfun_inv hg0 (by linarith)
        rw [hgτ, this, one_mul]
    rw [e]
    refine ⟨by linarith [h3.1], fun h5 => ?_⟩
    have h6 : τ = 1 := h3.2 (by linarith [h3.1])
    have h7 : hfun (1 / τ) + (1 - v) * (1 / (τ * v) - 1 - k * (1 - τ)) = 0 := by linarith [h3.1]
    have h8 : v = 1 := by
      rw [h6] at h7
      have h8 : (1 - v) ^ 2 / v = 0 := by
        rw [← h7]; simp only [div_one, hfun_one, one_mul]; field_simp; ring
      rw [div_eq_zero_iff] at h8
      linarith [(pow_eq_zero_iff two_ne_zero).1 (h8.resolve_right hv0.ne')]
    refine ⟨by rw [htv, h6, h8, one_mul], ?_⟩
    by_contra h9
    rw [h8, div_one] at h1
    rw [h7, h8, div_one] at h5
    linarith [hfun_pos hp h9]

end SIRS.VaccinatedNetwork.Kernel
