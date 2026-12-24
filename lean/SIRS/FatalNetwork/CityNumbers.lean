module

public import SIRS.FatalNetwork.EndTopOne

@[expose] public section

/-!
# The inequality for one city, put together

The result of sections 6 to 8 of `verallgemeinerung/todesfaelle-netz/SATZ.md`. `total` is the lower bound `ℰ(μ)` of
Lemma 3 there. `total_nonneg` and `total_pos` say that it is nonnegative, and zero only at the equilibrium.
-/

open Real

namespace SIRS.FatalNetwork

variable {ℓ n s ζ g X N A q R zs μ κ ψ m : ℝ}

/-- The loss for recoveries: the first case for `g > 0`, the second one for `g < 0`. -/
noncomputable def recoveryLoss (κ g N : ℝ) : ℝ :=
  if 0 ≤ g then hfun (1 + √(1 - κ) * (g * N)) else (1 - κ) * hfun (1 + -g * N)

/-- The bound of Lemma 3. -/
noncomputable def total (ℓ n zs κ μ s ζ N A : ℝ) : ℝ :=
  hfun A + core n s ζ (slope ℓ n ζ) - slope ℓ n ζ * N - recoveryLoss κ (slope ℓ n ζ) N
    + μ * rate ℓ zs s ζ (slope ℓ n ζ) N A

/-- (9), the tangent. -/
theorem loss_tangent {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hX : 0 ≤ X) :
    hfun (1 + k * X) ≤ hfun (1 + X) - (1 - k ^ 2) * (X ^ 2 / (2 * (1 + X))) := by
  have h0 : 0 < 1 + X := by linarith
  have h1 : 0 < 1 + k * X := by positivity
  have h2 : (1 + k * X) / (1 + X) ≤ 1 := by rw [div_le_one h0]; nlinarith
  have h3 := Unified.Unordered.hfun_le_of_le (by positivity : 0 < (1 + k * X) / (1 + X)) h2
  rw [hfun, log_div h1.ne' h0.ne'] at h3
  rw [hfun_one_add, hfun_one_add]
  have h4 : X - k * X - ((1 + k * X) / (1 + X) - 1) ^ 2 / (2 * ((1 + k * X) / (1 + X)))
      - (1 - (1 + k * X) / (1 + X)) - (1 - k ^ 2) * (X ^ 2 / (2 * (1 + X)))
      = X * (1 - k) * (k * (1 - k) * X ^ 2) / (2 * (1 + X) * (1 + k * X)) := by field_simp; ring
  have h5 : 0 ≤ X * (1 - k) * (k * (1 - k) * X ^ 2) / (2 * (1 + X) * (1 + k * X)) := by
    have : 0 ≤ 1 - k := by linarith
    positivity
  linarith

/-- The loss that is linear in `μ`. -/
noncomputable def linLoss (ℓ n s g N μ : ℝ) : ℝ :=
  if 0 ≤ g then
    if ℓ ≤ n ∧ 1 < ℓ ∧ s < 1 then hfun (1 + g * N) - μ * ((g * N) ^ 2 / (2 * (1 + g * N)))
    else (1 - μ) * ((g * N) ^ 2 / 2)
  else (1 - μ) * hfun (1 + -g * N)

theorem recoveryLoss_le (hN : 0 ≤ N) (hμκ : μ ≤ κ) (hκ : κ ≤ 1) (hμ0 : 0 ≤ μ) :
    recoveryLoss κ g N ≤ linLoss ℓ n s g N μ := by
  unfold recoveryLoss linLoss
  split_ifs with h1 h2
  · have hX : 0 ≤ g * N := mul_nonneg h1 hN
    have h3 := loss_tangent (sqrt_nonneg (1 - κ)) (sqrt_le_one.2 (by linarith)) hX
    rw [sq_sqrt (by linarith)] at h3
    have h4 : 0 ≤ (g * N) ^ 2 / (2 * (1 + g * N)) := by positivity
    have := mul_le_mul_of_nonneg_right hμκ h4
    linarith
  · have hX : 0 ≤ g * N := mul_nonneg h1 hN
    have h3 := hfun_one_add_le (mul_nonneg (sqrt_nonneg (1 - κ)) hX)
    rw [mul_pow, sq_sqrt (by linarith)] at h3
    have := mul_le_mul_of_nonneg_right hμκ (sq_nonneg (g * N))
    linarith
  · have h3 := hfun_nonneg (a := 1 + -g * N) (by have := mul_nonneg (neg_nonneg.2 (not_le.1 h1).le) hN; linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) h3

/-- The bound with the linear loss. -/
noncomputable def lin (ℓ n zs s ζ N A μ : ℝ) : ℝ :=
  core n s ζ (slope ℓ n ζ) - slope ℓ n ζ * N - linLoss ℓ n s (slope ℓ n ζ) N μ
    + μ * rate ℓ zs s ζ (slope ℓ n ζ) N A

/-- It is linear in `μ`. -/
theorem lin_linear (t μ : ℝ) :
    lin ℓ n zs s ζ N A (t * μ) = (1 - t) * lin ℓ n zs s ζ N A 0 + t * lin ℓ n zs s ζ N A μ := by
  unfold lin linLoss
  split_ifs <;> ring

/-- The hypotheses on the numbers of a city. `N` is the number of infected people. -/
structure Numbers (ℓ n zs ψ s ζ N A : ℝ) : Prop where
  ℓ_pos : 0 < ℓ
  n_nonneg : 0 ≤ n
  zs_nonneg : 0 ≤ zs
  ψ_nonneg : 0 ≤ ψ
  ψ_le : ψ ≤ 1
  s_pos : 0 < s
  ζ_pos : 0 < ζ
  A_pos : 0 < A
  N_nonneg : 0 ≤ N
  N_eq : N = 1 - ℓ * (s - 1) - zs * (ζ - 1 - ψ * ζ * slope ℓ n ζ)

namespace Numbers

variable (h : Numbers ℓ n zs ψ s ζ N A)

include h

theorem N_le (hζ : 1 < ζ) : N ≤ 1 - ℓ * (s - 1) - zs * (ζ - 1 - ζ * slope ℓ n ζ) := by
  have h1 := slope_above h.ℓ_pos h.n_nonneg hζ
  have h2 := h.ζ_pos
  have h3 : 0 ≤ zs * ((1 - ψ) * (ζ * slope ℓ n ζ)) :=
    mul_nonneg h.zs_nonneg (mul_nonneg (by linarith [h.ψ_le]) (by have := h1.1; positivity))
  rw [h.N_eq]; linarith

theorem slope_mul_le (hζ : 1 < ζ) : ζ * slope ℓ n ζ ≤ ζ - 1 := by
  have h1 := mul_le_mul_of_nonneg_left (slope_above h.ℓ_pos h.n_nonneg hζ).2 h.ζ_pos.le
  have h2 : ζ * (1 - 1 / ζ) = ζ - 1 := by have := h.ζ_pos; field_simp
  linarith

theorem N_le' (hζ : 1 < ζ) : N ≤ 1 - ℓ * (s - 1) := by
  have := mul_nonneg h.zs_nonneg (sub_nonneg.2 (h.slope_mul_le hζ))
  linarith [h.N_le hζ]

theorem N_ge {a : ℝ} (ha : slope ℓ n ζ = -(a / ζ)) (ha0 : 0 < a) :
    1 - ℓ * (s - 1) + zs * (1 - ζ - a) ≤ N := by
  have h2 := h.ζ_pos
  have h3 : ζ * slope ℓ n ζ = -a := by rw [ha]; field_simp
  have h4 : 0 ≤ zs * ((1 - ψ) * a) :=
    mul_nonneg h.zs_nonneg (mul_nonneg (by linarith [h.ψ_le]) ha0.le)
  rw [h.N_eq, mul_assoc, h3]; linarith

/-- The end `μ = 0`. -/
theorem lin_zero_pos (h1 : s ≠ 1 ∨ ζ ≠ 1) : 0 < lin ℓ n zs s ζ N A 0 := by
  unfold lin linLoss
  rcases lt_trichotomy ζ 1 with hζ | hζ | hζ
  · obtain ⟨a, ha, ha0, ha1, -⟩ := slope_below h.ℓ_pos h.n_nonneg h.ζ_pos hζ
    have hg : slope ℓ n ζ < 0 := by rw [ha]; have := h.ζ_pos; exact neg_neg_of_pos (by positivity)
    rw [ite_eq_right hg.not_ge]
    have hX : 0 ≤ -slope ℓ n ζ * N := mul_nonneg (by linarith) h.N_nonneg
    have h2 := h.N_ge ha ha0
    have h3 : 0 ≤ zs * (1 - ζ - a) := mul_nonneg h.zs_nonneg (by linarith)
    have h4 := end_zero_below h.ℓ_pos h.n_nonneg h.ζ_pos hζ h.s_pos hX
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    rw [hfun_one_add]
    linarith
  · subst hζ
    have h2 := end_zero_one h.n_nonneg h.s_pos (by simpa using h1)
    rw [slope_one]
    simp only [le_refl, ite_true, zero_mul]
    split_ifs <;> simp [hfun_one] <;> linarith
  · have hg := (slope_above h.ℓ_pos h.n_nonneg hζ).1
    rw [ite_eq_left hg.le]
    have h2 := end_zero_above h.ℓ_pos h.n_nonneg hζ h.s_pos (mul_nonneg hg.le h.N_nonneg)
      (mul_le_mul_of_nonneg_left (h.N_le' hζ) hg.le)
    unfold lossZero at h2
    split_ifs at h2 ⊢ <;> linarith

/-- Square roots that are used at the other end. -/
theorem exists_q : ∃ q, 0 < q ∧ s = 1 / q ^ 2 ∧ q ^ 2 * (1 - (1 - s)) = 1 ∧ (1 ≤ s → q ≤ 1) ∧ (s ≤ 1 → 1 ≤ q) ∧
    (1 < s → q < 1) := by
  have h0 := h.s_pos
  have h1 : 0 < √s := sqrt_pos.2 h0
  have h2 : (1 / √s) ^ 2 = 1 / s := by rw [div_pow, sq_sqrt h0.le, one_pow]
  refine ⟨1 / √s, by positivity, ?_, ?_, fun h3 => ?_, fun h3 => ?_, fun h3 => ?_⟩
  · rw [h2]; field_simp
  · rw [h2]; field_simp; ring
  · rw [div_le_one h1]; exact one_le_sqrt.2 h3
  · rw [le_div_iff₀ h1, one_mul]; exact sqrt_le_one.2 h3
  · rw [div_lt_one h1]; exact lt_sqrt_of_sq_lt (by linarith)

omit h in
theorem exists_R (hg : 0 < 1 + slope ℓ n ζ * ζ) : ∃ R, 0 < R ∧ R ^ 2 = 1 + slope ℓ n ζ * ζ :=
  ⟨_, sqrt_pos.2 hg, sq_sqrt hg.le⟩

/-- The end `μ * (1 + zs) = 1 + n`, for `ζ > 1`. -/
theorem lin_top_above (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : μ * (1 + zs) = 1 + n) (hζ : 1 < ζ) :
    0 ≤ lin ℓ n zs s ζ N A μ := by
  obtain ⟨q, hq, hs, hqw, hq1, hq2, -⟩ := h.exists_q
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have hζ0 := h.ζ_pos
  have hN0 := h.N_nonneg
  obtain ⟨hg0, hgG⟩ := slope_above hℓ hn hζ
  have hgζ := h.slope_mul_le hζ
  have hN := h.N_le' hζ
  have hN2 := h.N_le hζ
  obtain ⟨R, hR, hR2⟩ := exists_R (by positivity)
  have ht := top_a (N := N) h.A_pos hq hs hR2 hμ0 hμ1 hμ hn hℓ
  unfold lin linLoss
  rw [ite_eq_left hg0.le]
  have hg1 : slope ℓ n ζ < 1 := by
    have : 0 < 1 / ζ := by positivity
    linarith
  have hR1 : 1 ≤ R ^ 2 * (1 - slope ℓ n ζ) :=
    one_le_prod (mul_nonneg hg0.le (by linarith)) hR2
  have hfast : ℓ ≤ n → R ^ 2 * (1 - slope ℓ n ζ) = 1 := fun h1 => by
    rw [hR2, slope_fast h1]; field_simp; ring
  rcases le_or_gt 1 s with h1 | h1
  · rw [ite_eq_right fun h2 => absurd h2.2.2 (not_lt.2 h1)]
    have h2 := top_above_right hq hR hR1 hg0 hg1 hn hℓ hμ0 hμ1 hN0
      (hN.trans (by have := mul_nonneg hℓ.le (sub_nonneg.2 h1); linarith))
    linarith
  have hw : N ≤ 1 + ℓ * (1 - s) := by linarith
  have hw1 : 1 - s < 1 := by linarith [h.s_pos]
  split_ifs with h2
  · have h3 := top_fast_left_log hq hR hqw (hfast h2.1) (by linarith) hw1 hg0 hg1 h2.1 h2.2.1 hμ0 hμ1 hN0 hw
    linarith
  · rcases le_or_gt ℓ n with h4 | h4
    · have h5 : ℓ ≤ 1 := by by_contra h6; exact h2 ⟨h4, not_le.1 h6, h1⟩
      have h3 := top_fast_left_sq hq hR hqw (hfast h4) (by linarith) hw1 hg0 hg1 h4 hℓ h5 hμ0 hμ1 hN0 hw
      linarith
    · have hgF : slope ℓ n ζ * (1 + ℓ) = slopeF ℓ ((1 + n) * (ζ - 1)) := by
        rw [slope_slow_above h4 hζ.le]; field_simp
      have h3 := top_slow_left (hq2 h1.le) (by by_contra h5; push Not at h5; nlinarith) hR2 hqw (by linarith)
        hw1 hζ hg0 (by linarith) hn h4 hμ0 hμ1 hμ rfl hgF hN0 (by linarith)
      linarith

/-- The end `μ * (1 + zs) = 1 + n`, for `ζ < 1`. -/
theorem lin_top_below (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : μ * (1 + zs) = 1 + n) (hζ : ζ < 1) :
    0 ≤ lin ℓ n zs s ζ N A μ := by
  obtain ⟨q, hq, hs, -, hq1, -, hq3⟩ := h.exists_q
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have hζ0 := h.ζ_pos
  have hN0 := h.N_nonneg
  obtain ⟨a, hg, ha0, ha1, hbr⟩ := slope_below hℓ hn hζ0 hζ
  have hN := h.N_ge hg ha0
  have hgζ : slope ℓ n ζ * ζ = -a := by rw [hg]; field_simp
  obtain ⟨R, hR, hR2⟩ := exists_R (by rw [hgζ]; linarith)
  have ht := top_a (N := N) h.A_pos hq hs hR2 hμ0 hμ1 hμ hn hℓ
  have hR3 : R ^ 2 = 1 - a := by rw [hR2, hgζ]; ring
  obtain ⟨β, hβ⟩ : ∃ β, β = a / ζ := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have haβ : a = β * ζ := by rw [hβ]; field_simp
  rw [← hβ] at hg
  have hRβ : 1 ≤ R ^ 2 * (1 + β) := by
    have := one_le_prod (ζ := ζ) (g := -β) (R := R) (by nlinarith) (by rw [hR3, haβ]; ring)
    linarith
  unfold lin linLoss
  rw [hg] at ht ⊢
  rw [ite_eq_right (by linarith : ¬ 0 ≤ -β), neg_neg]
  suffices h1 : (1 - μ) * hfun (1 + β * N) ≤ n * bracket (-β) q R + 2 * hfun q + 2 * μ * ℓ * (1 - q) ^ 2 / q
        + (1 - μ) * (2 * q * (R - 1) - -β * N) by linarith
  have hzs := mul_nonneg h.zs_nonneg (by linarith : 0 ≤ 1 - ζ - a)
  have hN' : 1 - ℓ * (s - 1) ≤ N := by linarith
  have hu : s - 1 = 1 / q ^ 2 - 1 := by rw [← hs]
  rcases le_or_gt s 1 with h1 | h1
  · refine below_reduce hq hR hβ0 hRβ hn hℓ hμ0 hμ1 (below_left hq hR hβ0 hRβ hn ?_)
    have := mul_nonneg hℓ.le (sub_nonneg.2 h1)
    linarith
  rcases hbr with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4, h5⟩
  · exact below_reduce hq hR hβ0 hRβ hn hℓ hμ0 hμ1 (below_fast hq hR hζ0 hζ (by rw [hR3, h3]; ring)
      (by rw [hβ, h3]; field_simp) hℓ h2 hu (by linarith) hN0 hN')
  · exact below_first hq (hq3 h1) hR hR3 hβ0 hRβ ha0 h4 (by rw [h3]; field_simp) hn h2 hμ0 hμ1 hμ hu hN0 hN
  · exact below_reduce hq hR hβ0 hRβ hn hℓ hμ0 hμ1 (below_second hq (hq1 h1.le) hR hR3 hβ0 h3 haβ h4 hN0)

theorem lin_top_one (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : μ * (1 + zs) = 1 + n) (hζ : ζ = 1) :
    0 ≤ lin ℓ n zs s ζ N A μ := by
  obtain ⟨q, hq, hs, -⟩ := h.exists_q
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have ht := top_a (R := 1) (g := 0) (ζ := ζ) (N := N) h.A_pos hq hs (by ring) hμ0 hμ1 hμ hn hℓ
  have h1 := mul_nonneg hn (bracket_nonneg (g := 0) (R := 1) hq one_pos (by norm_num) (by norm_num))
  have h2 := hfun_nonneg hq
  have h3 : 0 ≤ 2 * μ * ℓ * (1 - q) ^ 2 / q := by positivity
  unfold lin linLoss
  rw [hζ] at ht ⊢
  rw [slope_one]
  simp only [le_refl, ite_true, zero_mul, add_zero, hfun_one] at ht ⊢
  split_ifs <;> norm_num at ht ⊢ <;> linarith

theorem lin_top_a (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : μ * (1 + zs) = 1 + n) : 0 ≤ lin ℓ n zs s ζ N A μ := by
  rcases lt_trichotomy ζ 1 with hζ | hζ | hζ
  · exact h.lin_top_below hμ0 hμ1 hμ hζ
  · exact h.lin_top_one hμ0 hμ1 hμ hζ
  · exact h.lin_top_above hμ0 hμ1 hμ hζ

/-- The end `μ = 1`, for `zs ≤ n`. -/
theorem lin_top_b (hzn : zs ≤ n) : 0 ≤ lin ℓ n zs s ζ N A 1 := by
  obtain ⟨q, hq, hs, hqw, hq1, hq2, hq3⟩ := h.exists_q
  have hℓ := h.ℓ_pos
  have hn := h.n_nonneg
  have hζ0 := h.ζ_pos
  have hs0 := h.s_pos
  have hN0 := h.N_nonneg
  have hh := hfun_nonneg hq
  have hz := h.zs_nonneg
  have h0 : 0 ≤ 2 * ℓ * (1 - q) ^ 2 / q := by positivity
  unfold lin linLoss
  rcases lt_trichotomy ζ 1 with hζ | hζ | hζ
  · obtain ⟨a, hg, ha0, ha1, hbr⟩ := slope_below hℓ hn hζ0 hζ
    have hgζ : slope ℓ n ζ * ζ = -a := by rw [hg]; field_simp
    obtain ⟨R, hR, hR2⟩ := exists_R (ℓ := ℓ) (n := n) (ζ := ζ) (by rw [hgζ]; linarith)
    have ht := top_b (n := n) (N := N) h.A_pos hq hs hR2 hz hℓ
    have hg0 : slope ℓ n ζ < 0 := by rw [hg]; exact neg_neg_of_pos (by positivity)
    have hR1 := one_le_prod (ζ := ζ) (g := slope ℓ n ζ) (R := R) (by nlinarith) hR2
    have hB := mul_nonneg hz (bracket_nonneg hq hR (by linarith) hR1)
    rw [ite_eq_right hg0.not_ge]
    have hfast : ℓ ≤ n → 0 ≤ (n - zs) * ((ζ - s) * (slope ℓ n ζ - (s - 1) / s)) := fun h1 => by
      rw [slope_fast h1]; exact mul_nonneg (by linarith) (one_fast_term hs0 hζ0)
    have hslow : n < ℓ → (1 + n) * (1 - ζ) ≤ a * (1 + ℓ) →
        0 ≤ 2 * hfun q + 2 * ℓ * (1 - q) ^ 2 / q + (n - zs) * ((ζ - s) * (slope ℓ n ζ - (s - 1) / s)) :=
      fun h1 h2 => by
        have e : a / ζ * ζ = a := by field_simp
        rw [hg]
        exact one_slow_below hq hs hζ0 hζ hℓ hn h1 (by rw [e]; exact ha1) (by positivity)
          (by rw [e]; exact h2) hz hzn
    rcases hbr with ⟨h2, -⟩ | ⟨h2, h3, -⟩ | ⟨h2, -, -, h3⟩
    · have := hfast h2; linarith
    · have := hslow h2 (by rw [h3]; exact (by field_simp : (1 + n) * (1 - ζ)
        = (1 + n) * (1 - ζ) / (1 + ℓ) * (1 + ℓ)).le); linarith
    · have := hslow h2 h3; linarith
  · subst hζ
    have ht := top_b (n := n) (N := N) (R := 1) (g := 0) (ζ := 1) h.A_pos hq hs (by ring) hz hℓ
    have hB := mul_nonneg hz (bracket_nonneg (g := 0) (R := 1) hq one_pos (by norm_num) (by norm_num))
    have h2 : 0 ≤ (n - zs) * ((1 - s) * (0 - (s - 1) / s)) := by
      have : (1 - s) * (0 - (s - 1) / s) = (1 - s) ^ 2 / s := by ring
      rw [this]; exact mul_nonneg (by linarith) (by positivity)
    rw [slope_one]
    simp only [le_refl, ite_true, zero_mul, add_zero, hfun_one] at ht ⊢
    split_ifs <;> norm_num at ht h2 ⊢ <;> linarith
  · obtain ⟨hg0, hgG⟩ := slope_above hℓ hn hζ
    have hgζ := h.slope_mul_le hζ
    have hN := h.N_le' hζ
    obtain ⟨R, hR, hR2⟩ := exists_R (ℓ := ℓ) (n := n) (ζ := ζ) (by positivity)
    have ht := top_b (n := n) (N := N) h.A_pos hq hs hR2 hz hℓ
    have hg1 : slope ℓ n ζ < 1 := by
      have : 0 < 1 / ζ := by positivity
      linarith
    have hR1 := one_le_prod (ζ := ζ) (g := slope ℓ n ζ) (R := R) (mul_nonneg hg0.le (by linarith)) hR2
    have hB := mul_nonneg hz (bracket_nonneg hq hR hg1 hR1)
    rw [ite_eq_left hg0.le]
    split_ifs with h2
    · obtain ⟨h2, h3, h4⟩ := h2
      have hRg : R ^ 2 * (1 - slope ℓ n ζ) = 1 := by rw [hR2, slope_fast h2]; field_simp; ring
      have hgξ : slope ℓ n ζ ≤ ζ - 1 := by nlinarith
      have := one_fast_tangent hq hR hqw hRg (by linarith) (by linarith) hg0 hg1 hgξ (by ring) h2 h3 hz hzn hN0
        (by linarith)
      linarith
    · rcases le_or_gt ℓ n with h3 | h3
      · have : 0 ≤ (n - zs) * ((ζ - s) * (slope ℓ n ζ - (s - 1) / s)) := by
          rw [slope_fast h3]; exact mul_nonneg (by linarith) (one_fast_term hs0 hζ0)
        linarith
      rcases le_or_gt 1 s with h4 | h4
      · have hgF : slope ℓ n ζ * (1 + ℓ) = slopeF ℓ ((1 + n) * (ζ - 1)) := by
          rw [slope_slow_above h3 hζ.le]; field_simp
        have := one_slow_above hq (hq1 h4) hs hζ hℓ hn h3 (by linarith) hgG rfl hgF hz hzn
        linarith
      · have h5 : 0 ≤ (n - zs) * ((ζ - s) * (slope ℓ n ζ - (s - 1) / s)) := by
          refine mul_nonneg (by linarith) (mul_nonneg (by linarith) ?_)
          have : (s - 1) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs0.le
          linarith
        linarith

/-- `lin` at the true death rate. -/
theorem lin_pos (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : μ * (1 + zs) < 1 + n) (h1 : s ≠ 1 ∨ ζ ≠ 1) :
    0 < lin ℓ n zs s ζ N A μ := by
  have h2 := h.lin_zero_pos h1
  have hz := h.zs_nonneg
  have hn := h.n_nonneg
  suffices ∃ t M, 0 ≤ t ∧ t < 1 ∧ μ = t * M ∧ 0 ≤ lin ℓ n zs s ζ N A M by
    obtain ⟨t, M, ht0, ht1, rfl, hM⟩ := this
    rw [lin_linear]
    have := mul_pos (sub_pos.2 ht1) h2
    positivity
  rcases le_or_gt zs n with h3 | h3
  · exact ⟨μ, 1, hμ0, hμ1, by ring, h.lin_top_b h3⟩
  · refine ⟨μ * (1 + zs) / (1 + n), (1 + n) / (1 + zs), by positivity, ?_, by field_simp, ?_⟩
    · rw [div_lt_one (by linarith)]; exact hμ
    · exact h.lin_top_a (by positivity) (by rw [div_le_one (by linarith)]; linarith) (by field_simp)

theorem lin_nonneg (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : μ * (1 + zs) < 1 + n) : 0 ≤ lin ℓ n zs s ζ N A μ := by
  by_cases h1 : s ≠ 1 ∨ ζ ≠ 1
  · exact (h.lin_pos hμ0 hμ1 hμ h1).le
  push Not at h1
  obtain ⟨rfl, rfl⟩ := h1
  have h2 : lin ℓ n zs 1 1 N A 0 = 0 := by
    unfold lin linLoss core
    rw [slope_one]
    simp [hfun_one]
  have hz := h.zs_nonneg
  have hn := h.n_nonneg
  have e : μ = μ * (1 + zs) / (1 + n) * ((1 + n) / (1 + zs)) := by field_simp
  rcases le_or_gt zs n with h3 | h3
  · have := lin_linear (ℓ := ℓ) (n := n) (zs := zs) (s := 1) (ζ := 1) (N := N) (A := A) μ 1
    rw [mul_one, h2] at this
    rw [this]
    have := mul_nonneg hμ0 (h.lin_top_b h3)
    linarith
  · rw [e, lin_linear, h2]
    have := h.lin_top_a (by positivity) (by rw [div_le_one (by linarith)]; linarith)
      (by field_simp : (1 + n) / (1 + zs) * (1 + zs) = 1 + n)
    have := mul_nonneg (by positivity : 0 ≤ μ * (1 + zs) / (1 + n)) this
    linarith

/-- **The inequality for one city.** -/
theorem total_pos (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : μ * (1 + zs) < 1 + n) (hμκ : μ ≤ κ) (hκ : κ ≤ 1)
    (h1 : s ≠ 1 ∨ ζ ≠ 1 ∨ A ≠ 1) : 0 < total ℓ n zs κ μ s ζ N A := by
  have h2 : hfun A + lin ℓ n zs s ζ N A μ ≤ total ℓ n zs κ μ s ζ N A := by
    have := recoveryLoss_le (ℓ := ℓ) (n := n) (s := s) (g := slope ℓ n ζ) h.N_nonneg hμκ hκ hμ0
    unfold total lin; linarith
  have h3 := hfun_nonneg h.A_pos
  by_cases h4 : s ≠ 1 ∨ ζ ≠ 1
  · linarith [h.lin_pos hμ0 hμ1 hμ h4]
  · have h5 : A ≠ 1 := by tauto
    linarith [h.lin_nonneg hμ0 hμ1 hμ, hfun_pos h.A_pos h5]

theorem total_nonneg (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : μ * (1 + zs) < 1 + n) (hμκ : μ ≤ κ) (hκ : κ ≤ 1) :
    0 ≤ total ℓ n zs κ μ s ζ N A := by
  have := recoveryLoss_le (ℓ := ℓ) (n := n) (s := s) (g := slope ℓ n ζ) h.N_nonneg hμκ hκ hμ0
  have h3 := hfun_nonneg h.A_pos
  have h4 := h.lin_nonneg hμ0 hμ1 hμ
  unfold total lin at *; linarith

end Numbers

end SIRS.FatalNetwork
