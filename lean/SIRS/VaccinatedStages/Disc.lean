module

public import SIRS.VaccinatedStages.Quick

@[expose] public section

/-!
# Two infectious stages with vaccination: inequalities for `κ < 1` and larger `R0`

The storage function supplies `Λ (D - a u) (D - b u)` with `u = s - 1`, `s = g ^ 2`. The function for the
susceptible people is `p = max (u / s) (Λ ((a + b) u - 2))`. In the first case the maximum over `D` is
computed (`arc`), in the second one `p (1 - D) - Λ (D - a u) (D - b u)
= -Λ (1 - a u) (1 - b u) - Λ (1 - D) ^ 2` (`far`).
-/

namespace SIRS.VaccinatedStages

/-- `max (u / s) (Λ ((a + b) u - 2))`, continued to `s = 0`. -/
noncomputable def cap (Λ c s : ℝ) : ℝ :=
  max ((s - 1) / max s (1 / (Λ * (|c| + 2) + 1))) (Λ * (c * (s - 1) - 2))

theorem continuous_cap {Λ : ℝ} (hΛ : 0 < Λ) (c : ℝ) : Continuous (cap Λ c) := by
  unfold cap
  have h : ∀ s : ℝ, max s (1 / (Λ * (|c| + 2) + 1)) ≠ 0 := fun s =>
    (lt_max_of_lt_right (by positivity)).ne'
  fun_prop (disch := assumption)

/-- The two cases. -/
theorem cap_cases {Λ : ℝ} (hΛ : 0 < Λ) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (s - 1 < s * cap Λ c s ∧ cap Λ c s = Λ * (c * (s - 1) - 2)) ∨
      (0 < s ∧ s * cap Λ c s = s - 1 ∧ s * (Λ * (c * (s - 1) - 2)) ≤ s - 1) := by
  obtain ⟨l, hl⟩ : ∃ l, l = Λ * (|c| + 2) + 1 := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : 1 ≤ l := by
    rw [hl]
    have : 0 ≤ Λ * (|c| + 2) := by positivity
    linarith
  rcases le_or_gt s (1 / l) with h | h
  · -- close to `0`
    have hs1 : s ≤ 1 := h.trans ((div_le_one hl0).2 hl1)
    have h1 : cap Λ c s = max ((s - 1) * l) (Λ * (c * (s - 1) - 2)) := by
      unfold cap
      rw [← hl, max_eq_right h, div_div_eq_mul_div, div_one]
    have hsl : s * l ≤ 1 := by rwa [le_div_iff₀ hl0] at h
    have h2 : (s - 1) * l ≤ Λ * (c * (s - 1) - 2) := by
      have h3 : -|c| ≤ c * (s - 1) := by
        have h4 : |c * (s - 1)| ≤ |c| * 1 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg c)
        linarith [(abs_le.1 h4).1]
      have h5 := mul_le_mul_of_nonneg_left h3 hΛ.le
      rw [hl] at hsl ⊢
      linarith
    rw [max_eq_right h2] at h1
    rcases (show s - 1 ≤ s * cap Λ c s by
      rw [h1]
      have := mul_le_mul_of_nonneg_left h2 hs
      have h3 := mul_le_mul_of_nonneg_left hsl (sub_nonneg.2 hs1)
      linarith).eq_or_lt with h3 | h3
    · rcases hs.eq_or_lt with h4 | h4
      · rw [← h4] at h3; norm_num at h3
      · exact Or.inr ⟨h4, h3.symm, by rw [← h1, ← h3]⟩
    · exact Or.inl ⟨h3, h1⟩
  · have hs0 : 0 < s := (by positivity : 0 < 1 / l).trans h
    have h1 : cap Λ c s = max ((s - 1) / s) (Λ * (c * (s - 1) - 2)) := by
      unfold cap
      rw [← hl, max_eq_left h.le]
    have h2 : s * ((s - 1) / s) = s - 1 := by field_simp
    rcases le_or_gt (Λ * (c * (s - 1) - 2)) ((s - 1) / s) with h3 | h3
    · rw [max_eq_left h3] at h1
      exact Or.inr ⟨hs0, by rw [h1, h2], (mul_le_mul_of_nonneg_left h3 hs).trans_eq h2⟩
    · rw [max_eq_right h3.le] at h1
      exact Or.inl ⟨by rw [h1]; exact h2.symm.trans_lt (mul_lt_mul_of_pos_left h3 hs0), h1⟩

theorem cap_sign {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 ≤ c) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (s - 1) * cap Λ c s := by
  rcases le_total 1 s with h | h
  · refine mul_nonneg (sub_nonneg.2 h) (le_trans ?_ (le_max_left _ _))
    exact div_nonneg (sub_nonneg.2 h) (hs.trans (le_max_left _ _))
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (max_le ?_ ?_)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (hs.trans (le_max_left _ _))
    · refine mul_nonpos_of_nonneg_of_nonpos hΛ.le ?_
      have := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.2 h)
      linarith

section

variable {Λ a b g D p : ℝ}

/-- The first case, `s p = u`. -/
theorem arc (hΛ : 0 < Λ) (hg0 : 0 < g) (hg1 : g ≠ 1) (hp : g ^ 2 * p = g ^ 2 - 1)
    (hC : 1 / (4 * Λ * g ^ 2) + Λ * (a - b) ^ 2 * g ^ 2 / 4
      < (a + b) / 2 + (2 * g + 1) / (g + 1) ^ 2) :
    2 - 2 * g + p * (1 - D) - Λ * ((D - a * (g ^ 2 - 1)) * (D - b * (g ^ 2 - 1))) < 0 := by
  have hp' : p = (g ^ 2 - 1) / g ^ 2 := by rw [eq_div_iff (by positivity)]; linarith
  have hu : 0 < (g ^ 2 - 1) ^ 2 / g ^ 2 := by
    have : g ^ 2 - 1 ≠ 0 := by
      have h1 : g ^ 2 - 1 = (g - 1) * (g + 1) := by ring
      rw [h1]
      exact mul_ne_zero (sub_ne_zero.2 hg1) (by positivity)
    positivity
  have h1 : 2 - 2 * g + p * (1 - D) - Λ * ((D - a * (g ^ 2 - 1)) * (D - b * (g ^ 2 - 1)))
      = (g ^ 2 - 1) ^ 2 / g ^ 2 * ((1 / (4 * Λ * g ^ 2) + Λ * (a - b) ^ 2 * g ^ 2 / 4)
          - ((a + b) / 2 + (2 * g + 1) / (g + 1) ^ 2))
        - Λ * (D - (a + b) * (g ^ 2 - 1) / 2 + p / (2 * Λ)) ^ 2 := by
    rw [hp']
    field_simp
    ring
  have h2 := mul_neg_of_pos_of_neg hu (sub_neg.2 hC)
  have h3 : 0 ≤ Λ * (D - (a + b) * (g ^ 2 - 1) / 2 + p / (2 * Λ)) ^ 2 := by positivity
  rw [h1]
  linarith

/-- The second case. -/
theorem far (Λ a b u D : ℝ) :
    Λ * ((a + b) * u - 2) * (1 - D) - Λ * ((D - a * u) * (D - b * u))
      = -(Λ * ((1 - a * u) * (1 - b * u))) - Λ * (1 - D) ^ 2 := by ring

/-- Both inequalities in the first case. -/
theorem gain_arc {F e v : ℝ} (he : 0 < e) (hv : 0 < v) (hp : g ^ 2 * p = g ^ 2 - 1)
    (h : 2 - 2 * g + p * (1 - D) - F < 0) :
    gain₀ (g ^ 2) e p D - F < 0 ∧ gain₁ (g ^ 2) e v p D - F < 0 := by
  have h1 := second_le (g := g) he hv
  have h2 := sq_nonneg (g - 1)
  unfold gain₀ gain₁
  rw [hp, sub_self, mul_zero, mul_zero]
  constructor <;> linarith

/-- Both inequalities in the second case, if `2 - 2 g ≤ Λ (1 - a u) (1 - b u)`. -/
theorem gain_far {F e v : ℝ} (he : 0 < e) (hv : 0 < v) (hp : g ^ 2 - 1 < g ^ 2 * p)
    (h : 2 - 2 * g + p * (1 - D) - F ≤ 0) :
    gain₀ (g ^ 2) e p D - F < 0 ∧ gain₁ (g ^ 2) e v p D - F < 0 := by
  have h1 := second_le (g := g) he hv
  have h2 := sq_nonneg (g - 1)
  have h3 := mul_pos he (sub_pos.2 hp)
  have h4 := mul_pos hv (sub_pos.2 hp)
  unfold gain₀ gain₁
  constructor <;> linarith

/-! ### `0 ≤ b ≤ a ≤ 2` and `Λ = 2 / (1 + a)` -/

theorem arc_cond (ha0 : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ a) (hg0 : 0 < g)
    (h : (1 + a) ^ 2 + 4 * a ^ 2 * (g ^ 2) ^ 2 - 4 * a * b * (g ^ 2) ^ 2
      < 4 * (a + b) * g ^ 2 * (1 + a) + 8 * g ^ 2 * ((2 * g + 1) / (g + 1) ^ 2) * (1 + a)) :
    1 / (4 * (2 / (1 + a)) * g ^ 2) + 2 / (1 + a) * (a - b) ^ 2 * g ^ 2 / 4
      < (a + b) / 2 + (2 * g + 1) / (g + 1) ^ 2 := by
  have h1 : 0 < 1 + a := by positivity
  have h2 : (a - b) ^ 2 ≤ a ^ 2 - a * b := by
    have := mul_nonneg hb0 (sub_nonneg.2 hba)
    linarith
  have h3 : 1 / (4 * (2 / (1 + a)) * g ^ 2) + 2 / (1 + a) * (a - b) ^ 2 * g ^ 2 / 4
      = ((1 + a) ^ 2 + 4 * (a - b) ^ 2 * (g ^ 2) ^ 2) / (8 * g ^ 2 * (1 + a)) := by
    field_simp; ring
  rw [h3, div_lt_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 4 * (g ^ 2) ^ 2)
  linarith

/-- `s < 1`, first case. -/
theorem arc_small (ha0 : 0 < a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hba : b ≤ a) (hg0 : 0 < g) (hg1 : g < 1)
    (hc : g ^ 2 * (2 / (1 + a) * ((a + b) * (g ^ 2 - 1) - 2)) ≤ g ^ 2 - 1) :
    1 / (4 * (2 / (1 + a)) * g ^ 2) + 2 / (1 + a) * (a - b) ^ 2 * g ^ 2 / 4
      < (a + b) / 2 + (2 * g + 1) / (g + 1) ^ 2 := by
  refine arc_cond ha0 hb0 hba hg0 ?_
  have h1 : 0 < 1 + a := by positivity
  have hs1 : g ^ 2 < 1 := by
    have := mul_pos (sub_pos.2 hg1) (by linarith : 0 < 1 + g)
    linarith
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (2 * g + 1) / (g + 1) ^ 2 := ⟨_, rfl⟩
  have hc' : g ^ 2 * (2 * ((a + b) * (g ^ 2 - 1) - 2)) ≤ (g ^ 2 - 1) * (1 + a) := by
    have h2 := mul_le_mul_of_nonneg_right hc h1.le
    have h3 : g ^ 2 * (2 / (1 + a) * ((a + b) * (g ^ 2 - 1) - 2)) * (1 + a)
        = g ^ 2 * (2 * ((a + b) * (g ^ 2 - 1) - 2)) := by field_simp
    linarith
  rw [← hΦ]
  rcases le_or_gt (2 / 5) (g ^ 2) with h | h
  · have hΦ1 : 3 / 4 ≤ Φ := by
      rw [hΦ, div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_nonneg (sub_nonneg.2 hg1.le) (by linarith : 0 ≤ 3 * g + 1)
      linarith
    generalize g ^ 2 = s at *
    have h2 := mul_le_mul_of_nonneg_left hΦ1 (by positivity : 0 ≤ 8 * s * (1 + a))
    have h3 : 0 ≤ b * s * (1 + a) := by positivity
    have h5 : 0 ≤ a * b * s ^ 2 := by positivity
    -- concave in `s`
    have h6 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hs1.le)
    have h7 := mul_nonneg (sq_nonneg a) h6
    have h8 := mul_nonneg (sub_nonneg.2 h) ha0.le
    have h9 := mul_nonneg ha0.le (sub_nonneg.2 ha2)
    have h10 := mul_nonneg h8 (sub_nonneg.2 ha2)
    linarith
  · have hΦ1 : 1 < 2 * (1 - g ^ 2) * Φ := by
      have hg2 : g < 16 / 25 := by
        refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) (h.trans_le (by norm_num))
      have h2 : 2 * (1 - g ^ 2) * Φ - 1 = (1 + g - 4 * g ^ 2) / (1 + g) := by
        rw [hΦ]; field_simp; ring
      have h3 : 0 < (1 + g - 4 * g ^ 2) / (1 + g) := by
        have := mul_pos hg0 (sub_pos.2 hg2)
        exact div_pos (by linarith) (by positivity)
      linarith
    have hs0 : 0 < g ^ 2 := by positivity
    generalize g ^ 2 = s at *
    have hw : 0 < 1 - s := by linarith
    have has := mul_le_mul_of_nonneg_left h.le ha0.le
    have k1 := mul_le_mul_of_nonneg_left hc' h1.le
    have k2 := mul_lt_mul_of_pos_left hΦ1 (by positivity : 0 < 4 * s * (1 + a))
    have k3 : (1 - s) * (4 * a ^ 2 * s ^ 2 - 4 * a * b * s ^ 2)
        ≤ (1 - s) * (2 * (a + b) * s * (1 + a)) := by
      refine mul_le_mul_of_nonneg_left ?_ hw.le
      have k4 := mul_nonneg (by positivity : 0 ≤ 2 * a * s) (by linarith : 0 ≤ 1 + a - 2 * a * s)
      have k5 : 0 ≤ 4 * a * b * s ^ 2 := by positivity
      have k6 : 0 ≤ 2 * b * s * (1 + a) := by positivity
      linarith
    refine lt_of_mul_lt_mul_left (a := 1 - s) ?_ hw.le
    linarith

/-- `a (a K - c) < N` holds for all smaller `a`. -/
theorem chord {A K c N : ℝ} (ha0 : 0 ≤ a) (haA : a ≤ A) (hK : 0 ≤ K) (hN : 0 < N)
    (h : A * (A * K - c) < N) : a * (a * K - c) < N := by
  rcases le_total (a * K - c) 0 with h1 | h1
  · linarith [mul_nonpos_of_nonneg_of_nonpos ha0 h1]
  · refine lt_of_le_of_lt (mul_le_mul haA ?_ h1 (ha0.trans haA)) h
    linarith [mul_le_mul_of_nonneg_right haA hK]

/-- `1 < s`, first case. -/
theorem arc_large (ha0 : 0 < a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hba : b ≤ a) (hg1 : 1 < g)
    (hag : a * (g ^ 2 - 1) ≤ g + 1 / 2 ∨ g ^ 2 ≤ 2)
    (hc : g ^ 2 * (2 / (1 + a) * ((a + b) * (g ^ 2 - 1) - 2)) ≤ g ^ 2 - 1) :
    1 / (4 * (2 / (1 + a)) * g ^ 2) + 2 / (1 + a) * (a - b) ^ 2 * g ^ 2 / 4
      < (a + b) / 2 + (2 * g + 1) / (g + 1) ^ 2 := by
  have hg0 : 0 < g := by linarith
  refine arc_cond ha0 hb0 hba hg0 ?_
  have h1 : 0 < 1 + a := by positivity
  have hs1 : 1 < g ^ 2 := by
    have := mul_pos (sub_pos.2 hg1) (by linarith : 0 < 1 + g)
    linarith
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (2 * g + 1) / (g + 1) ^ 2 := ⟨_, rfl⟩
  have hΦ0 : 0 < Φ := by rw [hΦ]; positivity
  have hΦe : Φ * (g + 1) ^ 2 = 2 * g + 1 := by rw [hΦ]; field_simp
  have hN : 0 < 8 * g ^ 2 * Φ - 1 := by
    have h2 : 1 < g ^ 2 * Φ * 8 := by
      rw [hΦ, mul_div_assoc', div_mul_eq_mul_div, one_lt_div (by positivity)]
      have h3 := mul_pos (sub_pos.2 hs1) hg0
      linarith
    linarith
  rw [← hΦ]
  -- it suffices to look at the largest `a`
  suffices h : a * (a * (2 * g ^ 2 - 1) ^ 2 - (4 * g ^ 2 - 2 + 8 * g ^ 2 * Φ)) < 8 * g ^ 2 * Φ - 1 by
    have h3 : 0 ≤ b * g ^ 2 * (1 + a) := by positivity
    have h5 : 0 ≤ a * b * (g ^ 2) ^ 2 := by positivity
    linarith
  have hK : 0 ≤ (2 * g ^ 2 - 1) ^ 2 := sq_nonneg _
  rcases le_or_gt (g ^ 2) 2 with h2 | h2
  · refine chord ha0.le ha2 hK hN ?_
    have hΦ1 : 13 / 20 ≤ Φ := by
      have hg2 : g < 143 / 100 :=
        lt_of_pow_lt_pow_left₀ 2 (by norm_num) (h2.trans_lt (by norm_num))
      rw [hΦ, div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_nonneg (sub_nonneg.2 hg2.le) hg0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left hΦ1 (by positivity : 0 ≤ 24 * g ^ 2)
    have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hs1.le)
    linarith
  · replace hag := hag.resolve_right (not_le.2 h2)
    have hu : 0 < g ^ 2 - 1 := by linarith
    have hg14 : 7 / 5 < g := lt_of_pow_lt_pow_left₀ 2 hg0.le (by linarith)
    rcases le_or_gt g (5 / 2) with h3 | h3
    · refine chord ha0.le ((le_div_iff₀ hu).2 hag) hK hN ?_
      have key : 0 < 4 * g ^ 2 * (2 * g + 1) * (g - 1) * (2 * g ^ 2 + 2 * g - 1)
          - (2 * g ^ 3 - g + 1 / 2) ^ 2 * (g + 1) := by
        obtain ⟨t, ht⟩ : ∃ t, t = g - 7 / 5 := ⟨_, rfl⟩
        obtain ⟨r, hr⟩ : ∃ r, r = 5 / 2 - g := ⟨_, rfl⟩
        have ht0 : 0 < t := by linarith
        have hr0 : 0 ≤ r := by linarith
        have h4 : 4 * g ^ 2 * (2 * g + 1) * (g - 1) * (2 * g ^ 2 + 2 * g - 1)
            - (2 * g ^ 3 - g + 1 / 2) ^ 2 * (g + 1)
            = (7180312500 * t ^ 7 + 38673000000 * t ^ 6 * r + 79189900000 * t ^ 5 * r ^ 2
              + 83080870000 * t ^ 4 * r ^ 3 + 48891528000 * t ^ 3 * r ^ 4
              + 16142924800 * t ^ 2 * r ^ 5 + 2733552720 * t * r ^ 6 + 176447104 * r ^ 7)
              / 19487171 := by
          rw [ht, hr]; ring
        rw [h4]; positivity
      have h5 : (g + 1 / 2) / (g ^ 2 - 1) * ((g + 1 / 2) / (g ^ 2 - 1) * (2 * g ^ 2 - 1) ^ 2
          - (4 * g ^ 2 - 2 + 8 * g ^ 2 * Φ)) - (8 * g ^ 2 * Φ - 1)
          = -((4 * g ^ 2 * (2 * g + 1) * (g - 1) * (2 * g ^ 2 + 2 * g - 1)
          - (2 * g ^ 3 - g + 1 / 2) ^ 2 * (g + 1)) / ((g ^ 2 - 1) ^ 2 * (g + 1))) := by
        have hg1' : g - 1 ≠ 0 := by linarith
        have hu' : g ^ 2 - 1 = (g - 1) * (g + 1) := by ring
        rw [hΦ, hu']
        field_simp
        ring
      have h6 : 0 < (4 * g ^ 2 * (2 * g + 1) * (g - 1) * (2 * g ^ 2 + 2 * g - 1)
          - (2 * g ^ 3 - g + 1 / 2) ^ 2 * (g + 1)) / ((g ^ 2 - 1) ^ 2 * (g + 1)) := by positivity
      linarith
    · -- large `s`
      have hc' : a * (2 * g ^ 2 - 1) - 1 ≤ 4 * g ^ 2 / (g ^ 2 - 1) := by
        rw [le_div_iff₀ hu]
        have h4 := mul_le_mul_of_nonneg_right hc h1.le
        have h5 : g ^ 2 * (2 / (1 + a) * ((a + b) * (g ^ 2 - 1) - 2)) * (1 + a)
            = g ^ 2 * (2 * ((a + b) * (g ^ 2 - 1) - 2)) := by field_simp
        have h6 : 0 ≤ g ^ 2 * (b * (g ^ 2 - 1)) := by positivity
        linarith
      have h4 : 16 * (g ^ 2) ^ 2 / (g ^ 2 - 1) ^ 2 < 8 * g ^ 2 * Φ := by
        have h5 : 2 * g ^ 2 / (g ^ 2 - 1) ^ 2 < Φ := by
          rw [hΦ, div_lt_div_iff₀ (by positivity) (by positivity)]
          have h6 : (2 * g + 1) * (g ^ 2 - 1) ^ 2 - 2 * g ^ 2 * (g + 1) ^ 2
              = (g + 1) ^ 2 * (g ^ 2 * (2 * g - 5) + 1) := by ring
          have h7 : 0 < (g + 1) ^ 2 * (g ^ 2 * (2 * g - 5) + 1) := by
            have : 0 < 2 * g - 5 := by linarith
            positivity
          linarith
        have h6 := mul_lt_mul_of_pos_left h5 (by positivity : 0 < 8 * g ^ 2)
        have h7 : 8 * g ^ 2 * (2 * g ^ 2 / (g ^ 2 - 1) ^ 2)
            = 16 * (g ^ 2) ^ 2 / (g ^ 2 - 1) ^ 2 := by ring
        linarith
      have h5 : (a * (2 * g ^ 2 - 1) - 1) ^ 2 < 8 * g ^ 2 * Φ * (1 + a) := by
        rcases le_total 0 (a * (2 * g ^ 2 - 1) - 1) with h6 | h6
        · have h7 := pow_le_pow_left₀ h6 hc' 2
          rw [div_pow] at h7
          have h8 : (4 * g ^ 2) ^ 2 = 16 * (g ^ 2) ^ 2 := by ring
          rw [h8] at h7
          have : 0 ≤ 8 * g ^ 2 * Φ * a := by positivity
          linarith
        · have h7 : (a * (2 * g ^ 2 - 1) - 1) ^ 2 ≤ 1 := by
            have h8 : 0 ≤ a * (2 * g ^ 2 - 1) := by
              have : 0 < 2 * g ^ 2 - 1 := by linarith
              positivity
            rw [← sq_abs, abs_of_nonpos h6]
            exact pow_le_one₀ (by linarith) (by linarith)
          have : 0 ≤ 8 * g ^ 2 * Φ * a := by positivity
          linarith
      linarith

/-- **The inequalities for `0 ≤ b ≤ a ≤ 2`.** -/
theorem gain_disc {e v : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hba : b ≤ a) (hg0 : 0 ≤ g)
    (hg1 : g ≠ 1) (he : 0 < e) (hv : 0 < v) (hag1 : a * (g - 1) ≤ 1)
    (hag : a * (g ^ 2 - 1) ≤ g + 1 / 2 ∨ g ^ 2 ≤ 2) (D : ℝ) :
    gain₀ (g ^ 2) e (cap (2 / (1 + a)) (a + b) (g ^ 2)) D
        - 2 / (1 + a) * ((D - a * (g ^ 2 - 1)) * (D - b * (g ^ 2 - 1))) < 0 ∧
      gain₁ (g ^ 2) e v (cap (2 / (1 + a)) (a + b) (g ^ 2)) D
        - 2 / (1 + a) * ((D - a * (g ^ 2 - 1)) * (D - b * (g ^ 2 - 1))) < 0 := by
  have h1 : 0 < 1 + a := by positivity
  have hΛ : 0 < 2 / (1 + a) := by positivity
  rcases cap_cases hΛ (a + b) (sq_nonneg g) with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
  · refine gain_far he hv h2 ?_
    rw [h3]
    have h4 := far (2 / (1 + a)) a b (g ^ 2 - 1) D
    have h5 : 0 ≤ 2 / (1 + a) * (1 - D) ^ 2 := by positivity
    have h6 : 2 - 2 * g ≤ 2 / (1 + a) * ((1 - a * (g ^ 2 - 1)) * (1 - b * (g ^ 2 - 1))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1]
      rcases lt_or_gt_of_ne hg1 with h7 | h7
      · -- `s < 1`
        have hw : 0 ≤ 1 - g ^ 2 := by
          have := mul_nonneg (sub_nonneg.2 h7.le) (by linarith : 0 ≤ 1 + g)
          linarith
        have k1 : 0 ≤ (1 + a * (1 - g ^ 2)) * (b * (1 - g ^ 2)) := by positivity
        have k2 := mul_nonneg hg0 (sub_nonneg.2 h7.le)
        have k3 := mul_nonneg ha0.le k2
        linarith
      · have hu : 0 ≤ g ^ 2 - 1 := by
          have := mul_nonneg (sub_nonneg.2 h7.le) (by linarith : 0 ≤ 1 + g)
          linarith
        have k1 := mul_le_mul_of_nonneg_right hba hu
        have k2 : 0 ≤ b * (g ^ 2 - 1) := by positivity
        have k3 := mul_le_mul_of_nonneg_left hag1 hg0
        have k5 : 0 ≤ (1 + a) * (g - 1) := mul_nonneg h1.le (sub_nonneg.2 h7.le)
        rcases le_total (a * (g ^ 2 - 1)) 1 with h8 | h8
        · have k4 := mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 (k1.trans h8))
          linarith
        · have k4 := mul_nonneg (sub_nonneg.2 h8) k2
          linarith
    linarith
  · have hg0' : 0 < g := lt_of_le_of_ne hg0 fun h => by rw [← h] at h2; norm_num at h2
    refine gain_arc he hv h3 (arc hΛ hg0' hg1 h3 ?_)
    rcases lt_or_gt_of_ne hg1 with h7 | h7
    · exact arc_small ha0 ha2 hb0 hba hg0' h7 h4
    · exact arc_large ha0 ha2 hb0 hba h7 hag h4

end

end SIRS.VaccinatedStages
