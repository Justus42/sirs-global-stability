module

public import SIRS.VaccinatedNetwork.KernelTwo

@[expose] public section

/-!
# The two kernel inequalities

* `noVacc_small`, `noVacc_large`: the kernel of a city without vaccination
  (`verallgemeinerung/impfung-netz-kappa-gross/SATZ.md`, section 5), for `β ≤ 1` and `1 ≤ β`.
* `vacc_small`, `vacc_large`: the kernel of the immunity by vaccination (section 6 there).
-/

open Set

namespace SIRS.VaccinatedNetwork.Kernel

open Real

/-- The number `χ ^ 2`. -/
noncomputable def chiSq (z : ℝ) : ℝ := if 1 ≤ z then 1 / z else (1 - log z / 2) ^ 2

theorem continuousOn_chiSq : ContinuousOn chiSq (Ioi 0) := by
  have h1 : ContinuousOn (fun z : ℝ => 1 / z) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun z hz => (mem_Ioi.1 hz).ne'
  have h2 : ContinuousOn (fun z : ℝ => (1 - log z / 2) ^ 2) (Ioi 0) :=
    (continuousOn_const.sub ((continuousOn_id.log fun z hz => (mem_Ioi.1 hz).ne').div_const _)).pow 2
  have : chiSq = fun z => 1 / max 1 z * (1 - log (min 1 z) / 2) ^ 2 := by
    funext z
    unfold chiSq
    split_ifs with h
    · simp [h]
    · have := (not_le.1 h).le
      simp [this]
  rw [this]
  exact (h1.comp (continuousOn_const.sup continuousOn_id) fun z _ =>
    one_pos.trans_le (le_max_left 1 z)).mul
    (h2.comp (continuousOn_const.inf continuousOn_id) fun z hz => lt_min one_pos hz)

theorem chiSq_lt_one {z : ℝ} (h : 1 < z) : chiSq z < 1 := by
  rw [chiSq, ite_eq_left h.le]; exact (div_lt_one (by linarith)).2 h

theorem one_lt_chiSq {z : ℝ} (hz : 0 < z) (h : z < 1) : 1 < chiSq z := by
  rw [chiSq, ite_eq_right (not_le.2 h)]; exact one_lt_pow₀ (one_lt_c hz h) two_ne_zero

theorem chiSq_one : chiSq 1 = 1 := by simp [chiSq]

theorem noVacc_small {β s z M : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hs : 0 < s) (hz : 0 < z) (hsM : s ≤ M) :
    0 ≤ hfun (z / s) - hfun z + (1 - chiSq z) * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) - (z - 1)) ∧
      (hfun (z / s) - hfun z + (1 - chiSq z) * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) - (z - 1)) = 0 → s = 1 ∧ z = 1) := by
  have hM : 0 < M := hs.trans_le hsM
  rcases le_or_gt 1 z with h | h
  · obtain ⟨h1, h2⟩ := immune_large_small (div_pos hs hz) (one_div_pos.2 hz) ((div_le_one hz).2 h) hβ hβ1
      (div_le_div_of_nonneg_right hsM hz.le)
    have e : hfun (z / s) - hfun z + (1 - chiSq z) * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) - (z - 1))
        = log (s / z) - log (1 / z) + 1 / (s / z) - 1 - (1 + β) - s / z - β + M / z
          + (1 + β) * (s / z + 1 / z - 1 + β) / (M / z) := by
      rw [chiSq, ite_eq_left h, hfun, hfun, log_div hs.ne' hz.ne', log_div hz.ne' hs.ne', one_div z, log_inv]
      field_simp; ring
    rw [e]
    refine ⟨h1, fun h3 => ?_⟩
    obtain ⟨h4, h5⟩ := h2 h3
    have h6 : z = 1 := by rw [div_eq_iff hz.ne', one_mul] at h5; exact h5.symm
    rw [h6, div_one] at h4
    exact ⟨h4, h6⟩
  · have h1 := immune_small_small hs hz h hβ hβ1 hsM
    have e : hfun (z / s) - hfun z + (1 - chiSq z) * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) - (z - 1))
        = log s + z / s - 1 - (1 + β) - (1 - log z / 2) ^ 2 * (s + β * z) + (1 - log z / 2) ^ 2 * M
          + (1 + β) * (s + 1 - z + β * z) / M := by
      rw [chiSq, ite_eq_right (not_le.2 h), hfun, hfun, log_div hz.ne' hs.ne']
      field_simp; ring
    rw [e]
    exact ⟨h1.le, fun h3 => absurd h3 h1.ne'⟩

theorem noVacc_large {β s z M : ℝ} (hβ : 1 ≤ β) (hs : 0 < s) (hz : 0 < z) (hsM : s ≤ M) :
    0 ≤ hfun (z / s) - hfun z + (1 - chiSq z) / β * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) / β - (z - 1)) ∧
      (hfun (z / s) - hfun z + (1 - chiSq z) / β * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) / β - (z - 1)) = 0 → s = 1 ∧ z = 1) := by
  have hM : 0 < M := hs.trans_le hsM
  have hβ0 : 0 < β := by linarith
  have hk : 1 / β * β = 1 := by field_simp
  rcases le_or_gt 1 z with h | h
  · obtain ⟨h1, h2⟩ := immune_large_large (div_pos hs hz) (one_div_pos.2 hz) ((div_le_one hz).2 h) hβ hk
      (div_le_div_of_nonneg_right hsM hz.le)
    have e : hfun (z / s) - hfun z + (1 - chiSq z) / β * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) / β - (z - 1))
        = log (s / z) - log (1 / z) + 1 / (s / z) - 1 + 1 / β * (-(1 + β) - s / z - β + M / z
          + (1 + β) * (s / z + β * (1 / z)) / (M / z)) := by
      rw [chiSq, ite_eq_left h, hfun, hfun, log_div hs.ne' hz.ne', log_div hz.ne' hs.ne', one_div z, log_inv]
      field_simp; ring
    rw [e]
    refine ⟨h1, fun h3 => ?_⟩
    obtain ⟨h4, h5⟩ := h2 h3
    have h6 : z = 1 := by rw [div_eq_iff hz.ne', one_mul] at h5; exact h5.symm
    rw [h6, div_one] at h4
    exact ⟨h4, h6⟩
  · have h1 := immune_small_large hs hz h hβ hk hsM
    have e : hfun (z / s) - hfun z + (1 - chiSq z) / β * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) / β - (z - 1))
        = log s + z / s - 1 + 1 / β * (-(1 + β) - (1 - log z / 2) ^ 2 * (s + β * z)
          + (1 - log z / 2) ^ 2 * M + (1 + β) * (s + β) / M) := by
      rw [chiSq, ite_eq_right (not_le.2 h), hfun, hfun, log_div hz.ne' hs.ne']
      field_simp; ring
    rw [e]
    exact ⟨h1.le, fun h3 => absurd h3 h1.ne'⟩

theorem vacc_small {β s z M : ℝ} (hs : 0 < s) (hz : 0 < z) (hsM : s ≤ M) :
    0 ≤ z / s - z + s - 1 + (1 - 1 / z) * (s - M + β * z)
      + ((1 + β) / M - 1) * (2 * s - (1 - β) * z - M) := by
  have hM : 0 < M := hs.trans_le hsM
  -- a sum of squares, with `p = s / M` and `ϱ = M / z`
  have e : z / s - z + s - 1 + (1 - 1 / z) * (s - M + β * z) + ((1 + β) / M - 1) * (2 * s - (1 - β) * z - M)
      = (M - s) / (z * M ^ 2) * (M - (1 + β) * z) ^ 2 + z * (M - (1 + β) * s) ^ 2 / (s * M ^ 2) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ M - s := by linarith
  positivity

theorem vacc_large {β s z M : ℝ} (hβ : 1 ≤ β) (hs : 0 < s) (hz : 0 < z) (hsM : s ≤ M) :
    0 ≤ z / s - z + s - 1 + (1 - 1 / z) / β * (s - M + β * z)
      + ((1 + β) / M - 1) * ((1 + 1 / β) * s - M / β) := by
  have hM : 0 < M := hs.trans_le hsM
  have hβ0 : 0 < β := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / β := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ one_div_pos.2 hβ0
  have hk1 : k ≤ 1 := by rw [hk]; exact (div_le_one hβ0).2 hβ
  have hβk : β = 1 / k := by rw [hk, one_div_one_div]
  obtain ⟨p, hp⟩ : ∃ p, p = (1 + β) * s / M := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = M / ((1 + β) * z) := ⟨_, rfl⟩
  have hd : 0 < 1 + β := by linarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have hpd : p ≤ 1 + β := by
    rw [hp, div_le_iff₀ hM]; exact mul_le_mul_of_nonneg_left hsM hd.le
  have hkp : k * p ≤ 1 + k := by
    have := mul_le_mul_of_nonneg_left hpd hk0.le
    have h1 : k * β = 1 := by rw [hβk]; field_simp
    linarith
  -- the inequality of the means
  obtain ⟨y, hy⟩ : ∃ y, y = √((1 + k - k * p) / p) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ sqrt_nonneg _
  have hy2 : y ^ 2 * p = 1 + k - k * p := by
    rw [hy, sq_sqrt (div_nonneg (by linarith) hp0.le)]; field_simp
  have hyk : 0 < y ^ 2 + k := by positivity
  have hpy : p = (1 + k) / (y ^ 2 + k) := by
    rw [eq_div_iff hyk.ne']; linarith
  have e : z / s - z + s - 1 + (1 - 1 / z) / β * (s - M + β * z)
      + ((1 + β) / M - 1) * ((1 + 1 / β) * s - M / β)
      = 1 / (p * r) + (1 + k - k * p) * r + (1 + k) * p - 3 - k := by
    rw [hp, hr, hk]; field_simp; ring
  have e1 : 1 / (p * r) + (1 + k - k * p) * r = 2 * y + (1 - y * (p * r)) ^ 2 / (p * r) := by
    rw [← hy2]; field_simp; ring
  have e2 : 2 * y + (1 + k) * p - 3 - k = (y - 1) ^ 2 * (2 * y + 1 - k) / (y ^ 2 + k) := by
    rw [hpy]; field_simp; ring
  have h1 : 0 ≤ (1 - y * (p * r)) ^ 2 / (p * r) := by positivity
  have h2 : 0 ≤ (y - 1) ^ 2 * (2 * y + 1 - k) / (y ^ 2 + k) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hyk.le
  rw [e, e1]
  linarith

end SIRS.VaccinatedNetwork.Kernel
