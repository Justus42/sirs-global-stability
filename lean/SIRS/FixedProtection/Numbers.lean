module

public import SIRS.FixedProtection.Root

@[expose] public section

/-!
# Numbers for `φ = π / 3`

The elliptic integrals are enclosed between polynomials in `m sin² θ` of degree 6 and 7. `numbers`: there is a parameter `m`
with `gap m (π / 3) = 0`, with bounds for the period and for the other quantities of the wave.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.FixedProtection

/-- The first coefficients of the power series of `1 / √(1 - x)`. -/
noncomputable def coeff : Fin 7 → ℝ := ![1, 1 / 2, 3 / 8, 5 / 16, 35 / 128, 63 / 256, 231 / 1024]

theorem poly_eq (x : ℝ) : ∑ j, coeff j * x ^ (j : ℕ) = 1 + 1 / 2 * x + 3 / 8 * x ^ 2 + 5 / 16 * x ^ 3 + 35 / 128 * x ^ 4 +
    63 / 256 * x ^ 5 + 231 / 1024 * x ^ 6 := by
  simp [coeff, Fin.sum_univ_succ]
  ring

theorem poly_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∑ j, coeff j * x ^ (j : ℕ) ≤ (√(1 - x))⁻¹ := by
  have hs : 0 < √(1 - x) := Real.sqrt_pos.2 (by linarith)
  have hq : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  rw [poly_eq, le_inv_comm₀ (by positivity) hs, ← one_div]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  have h : 0 ≤ x ^ 7 * (429 / 1024 + 3003 / 16384 * x + 1001 / 8192 * x ^ 2 + 3003 / 32768 * x ^ 3 + 9555 / 131072 * x ^ 4 +
      63063 / 1048576 * x ^ 5 + 53361 / 1048576 * x ^ 6) := by positivity
  linarith

theorem le_poly {x X : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X) (h1 : X < 1) :
    (√(1 - x))⁻¹ ≤ ∑ j, coeff j * x ^ (j : ℕ) + 429 / 2048 / (1 - X) * x ^ 7 := by
  have h2 : 0 < 1 - x := by linarith
  have hq : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt h2.le
  have hs : 0 < √(1 - x) := Real.sqrt_pos.2 h2
  have h3 : 429 / 2048 / (1 - x) * x ^ 7 ≤ 429 / 2048 / (1 - X) * x ^ 7 := by
    have : 0 < 1 - X := by linarith
    gcongr
  refine le_trans ?_ (add_le_add_right h3 _)
  rw [poly_eq]
  have h4 : √(1 - x) ≤ (1 - x) * (1 + 1 / 2 * x + 3 / 8 * x ^ 2 + 5 / 16 * x ^ 3 + 35 / 128 * x ^ 4 + 63 / 256 * x ^ 5 +
      231 / 1024 * x ^ 6) + 429 / 2048 * x ^ 7 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h : 0 ≤ x ^ 8 * (429 / 16384 + 143 / 16384 * x + 143 / 32768 * x ^ 2 + 39 / 16384 * x ^ 3 + 1365 / 1048576 * x ^ 4 +
      693 / 1048576 * x ^ 5 + 1089 / 4194304 * x ^ 6) := by positivity
    linarith
  have h5 : (√(1 - x))⁻¹ = √(1 - x) / (1 - x) := by
    rw [eq_div_iff h2.ne', inv_mul_eq_iff_eq_mul₀ hs.ne', ← sq, hq]
  rw [h5, div_le_iff₀ h2]
  refine h4.trans (le_of_eq ?_)
  field_simp

/-- The integral of `sin ^ (2 * k)`. -/
noncomputable def power (k : ℕ) (φ : ℝ) : ℝ := ∫ θ in 0..φ, Real.sin θ ^ (2 * k)

variable {m φ X : ℝ}

theorem integral_poly (m φ : ℝ) (i : ℕ) : ∫ θ in 0..φ, (m * Real.sin θ ^ 2) ^ i * ∑ j, coeff j * (m * Real.sin θ ^ 2) ^ (j : ℕ) =
    ∑ j, coeff j * m ^ ((j : ℕ) + i) * power (j + i) φ := by
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [power, ← intervalIntegral.integral_const_mul]
  congr 1
  ext θ
  ring

theorem integral_tail (m φ A : ℝ) (i : ℕ) : ∫ θ in 0..φ, (m * Real.sin θ ^ 2) ^ i * (A * (m * Real.sin θ ^ 2) ^ 7) =
    A * m ^ (7 + i) * power (7 + i) φ := by
  rw [power, ← intervalIntegral.integral_const_mul]
  congr 1
  ext θ
  ring

/-- Bounds for `time` (`i = 0`) and `excess` (`i = 1`). -/
theorem integral_bounds (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 ≤ φ) (hX : X < 1)
    (hle : ∀ θ ∈ Icc 0 φ, m * Real.sin θ ^ 2 ≤ X) (i : ℕ) :
    ∑ j, coeff j * m ^ ((j : ℕ) + i) * power (j + i) φ ≤ ∫ θ in 0..φ, (m * Real.sin θ ^ 2) ^ i * (root m θ)⁻¹ ∧
    ∫ θ in 0..φ, (m * Real.sin θ ^ 2) ^ i * (root m θ)⁻¹ ≤ ∑ j, coeff j * m ^ ((j : ℕ) + i) * power (j + i) φ +
      429 / 2048 / (1 - X) * m ^ (7 + i) * power (7 + i) φ := by
  have hc := inv_root_continuous h0 h1
  have hx : ∀ θ, 0 ≤ m * Real.sin θ ^ 2 := fun θ => by positivity
  rw [← integral_poly, ← integral_tail, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  constructor
  · refine intervalIntegral.integral_mono_on hφ (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_left (poly_le (hx θ) (by linarith [sub_sin_pos h0 h1 θ])) (pow_nonneg (hx θ) i)
  · refine intervalIntegral.integral_mono_on hφ (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (le_poly (hx θ) (hle θ hθ) hX) (pow_nonneg (hx θ) i)

theorem power_zero (φ : ℝ) : power 0 φ = φ := by simp [power]

theorem power_succ (k : ℕ) (φ : ℝ) : power (k + 1) φ =
    ((2 * k + 1) * power k φ - (Real.sin φ ^ 2) ^ k * (Real.sin φ * Real.cos φ)) / (2 * k + 2) := by
  have h := integral_sin_pow (a := 0) (b := φ) (2 * k)
  have e : power (k + 1) φ = ∫ θ in 0..φ, Real.sin θ ^ (2 * k + 2) := rfl
  rw [e, h, power, Real.sin_zero, zero_pow (by omega), pow_succ, pow_mul]
  push_cast
  field_simp
  ring

theorem time_eq (m φ : ℝ) : time m φ = ∫ θ in 0..φ, (m * Real.sin θ ^ 2) ^ 0 * (root m θ)⁻¹ := by simp [time]

theorem excess_eq (m φ : ℝ) : excess m φ = ∫ θ in 0..φ, (m * Real.sin θ ^ 2) ^ 1 * (root m θ)⁻¹ := by simp [excess]

theorem third_le {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 3)) (h0 : 0 ≤ m) : m * Real.sin θ ^ 2 ≤ m * (3 / 4) := by
  have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hθ.2
  have h2 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [Real.sin_pi_div_three] at h1
  have h3 : Real.sin θ ^ 2 ≤ (√3 / 2) ^ 2 := pow_le_pow_left₀ h2 h1 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h3
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem sqrt_three : (1.73205 : ℝ) < √3 ∧ √3 < 1.73206 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- `power k (π / 3)` as a combination of `π` and `√3`. -/
theorem power_third_succ (k : ℕ) : power (k + 1) (Real.pi / 3) =
    ((2 * k + 1) * power k (Real.pi / 3) - (3 / 4) ^ k * (√3 / 4)) / (2 * k + 2) := by
  rw [power_succ, Real.sin_pi_div_three, Real.cos_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num
  ring

theorem power_half_succ (k : ℕ) : power (k + 1) (Real.pi / 2) = (2 * k + 1) * power k (Real.pi / 2) / (2 * k + 2) := by
  rw [power_succ, Real.cos_pi_div_two, mul_zero, mul_zero, sub_zero]

theorem low_third : 1.158 ≤ time 0.5632 (Real.pi / 3) ∧ 0.2044 ≤ excess 0.5632 (Real.pi / 3) ∧
    excess 0.5632 (Real.pi / 3) ≤ 0.2046 := by
  have hb := integral_bounds (m := 0.5632) (φ := Real.pi / 3) (X := 0.5632 * (3 / 4)) (by norm_num) (by norm_num)
    (by linarith [Real.pi_pos]) (by norm_num) (fun θ hθ => third_le hθ (by norm_num))
  have h1 := hb 0
  have h2 := hb 1
  rw [← time_eq] at h1
  rw [← excess_eq] at h2
  obtain ⟨r1, r2⟩ := sqrt_three
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  simp only [coeff, Fin.sum_univ_succ, Fin.sum_univ_zero, power_third_succ, power_zero] at h1 h2
  norm_num [power_third_succ, power_zero] at h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem high_third : time (7 / 12) (Real.pi / 3) ≤ 1.16342 ∧ 0.2134 ≤ excess (7 / 12) (Real.pi / 3) ∧
    excess (7 / 12) (Real.pi / 3) ≤ 0.2135 := by
  have hb := integral_bounds (m := 7 / 12) (φ := Real.pi / 3) (X := 7 / 12 * (3 / 4)) (by norm_num) (by norm_num)
    (by linarith [Real.pi_pos]) (by norm_num) (fun θ hθ => third_le hθ (by norm_num))
  have h1 := hb 0
  have h2 := hb 1
  rw [← time_eq] at h1
  rw [← excess_eq] at h2
  obtain ⟨r1, r2⟩ := sqrt_three
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  simp only [coeff, Fin.sum_univ_succ, Fin.sum_univ_zero, power_third_succ, power_zero] at h1 h2
  norm_num [power_third_succ, power_zero] at h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem half_le {θ : ℝ} (h0 : 0 ≤ m) : m * Real.sin θ ^ 2 ≤ m :=
  mul_le_of_le_one_right h0 (Real.sin_sq_le_one θ)

theorem low_half : 1.909 ≤ time 0.5632 (Real.pi / 2) ∧ 0.592 ≤ excess 0.5632 (Real.pi / 2) := by
  have hb := integral_bounds (m := 0.5632) (φ := Real.pi / 2) (X := 0.5632) (by norm_num) (by norm_num)
    (by linarith [Real.pi_pos]) (by norm_num) (fun θ _ => half_le (by norm_num))
  have h1 := hb 0
  have h2 := hb 1
  rw [← time_eq] at h1
  rw [← excess_eq] at h2
  have p1 := Real.pi_gt_d6
  simp only [coeff, Fin.sum_univ_succ, Fin.sum_univ_zero, power_half_succ, power_zero] at h1 h2
  norm_num [power_half_succ, power_zero] at h1 h2 ⊢
  constructor <;> linarith

theorem high_half : time (7 / 12) (Real.pi / 2) ≤ 1.9325 ∧ excess (7 / 12) (Real.pi / 2) ≤ 0.6249 := by
  have hb := integral_bounds (m := 7 / 12) (φ := Real.pi / 2) (X := 7 / 12) (by norm_num) (by norm_num)
    (by linarith [Real.pi_pos]) (by norm_num) (fun θ _ => half_le (by norm_num))
  have h1 := hb 0
  have h2 := hb 1
  rw [← time_eq] at h1
  rw [← excess_eq] at h2
  have p2 := Real.pi_lt_d6
  simp only [coeff, Fin.sum_univ_succ, Fin.sum_univ_zero, power_half_succ, power_zero] at h1 h2
  norm_num [power_half_succ, power_zero] at h1 h2 ⊢
  constructor <;> linarith

theorem inv_root_mono {m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') (h1 : m' < 1) (θ : ℝ) : (root m θ)⁻¹ ≤ (root m' θ)⁻¹ :=
  inv_anti₀ (root_pos (h0.trans h) h1 θ)
    (Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.sin θ))]))

theorem time_mono {m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') (h1 : m' < 1) (hφ : 0 ≤ φ) : time m φ ≤ time m' φ :=
  intervalIntegral.integral_mono_on hφ ((inv_root_continuous h0 (h.trans_lt h1)).intervalIntegrable _ _)
    ((inv_root_continuous (h0.trans h) h1).intervalIntegrable _ _) fun θ _ => inv_root_mono h0 h h1 θ

theorem excess_mono {m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') (h1 : m' < 1) (hφ : 0 ≤ φ) : excess m φ ≤ excess m' φ := by
  have c1 := inv_root_continuous h0 (h.trans_lt h1)
  have c2 := inv_root_continuous (h0.trans h) h1
  refine intervalIntegral.integral_mono_on hφ (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => ?_
  have := inv_root_mono h0 h h1 θ
  have h2 := (inv_pos.2 (root_pos h0 (h.trans_lt h1) θ)).le
  exact mul_le_mul (mul_le_mul_of_nonneg_right h (sq_nonneg _)) this h2 (mul_nonneg (h0.trans h) (sq_nonneg _))

theorem level_third {d : ℝ} (hd : 0 < d) (h : 1 - m * (3 / 4) = d ^ 2) :
    root m (Real.pi / 3) = d ∧ level m (Real.pi / 3) = time m (Real.pi / 3) * ((1 - m * (9 / 16)) / (√3 / 2 * d)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : root m (Real.pi / 3) = d := by
    rw [root, Real.sin_pi_div_three, div_pow, h3, show (3 : ℝ) / 2 ^ 2 = 3 / 4 by norm_num, h, Real.sqrt_sq hd.le]
  refine ⟨hr, ?_⟩
  rw [level, hr, Real.sin_pi_div_three, Real.cos_pi_div_three, show (√3 / 2) ^ 4 = (√3 ^ 2) ^ 2 / 16 by ring, h3]
  field_simp
  ring

theorem gap_factor (m : ℝ) {β κ : ℝ} (hl : level m φ = time m φ * κ) (hβ : time m φ = β) :
    gap m φ = β * (κ + excess m φ - κ ^ 2 * β) := by
  rw [gap, hl, hβ]; ring

theorem number_bounds {α β x y p : ℝ} (hl0 : 0 < α) (hgap : α - α ^ 2 + β * x = 0) (t1 : 1.158 ≤ β) (t2 : β ≤ 1.16342)
    (x1 : 0.2044 ≤ x) (x2 : x ≤ 0.2135) (X1 : 0.592 ≤ y) (X2 : y ≤ 0.6249) (p1 : 3.281 ≤ p) (p2 : p ≤ 3.338) :
    p * α ^ 2 - 2 * β * y ∈ Icc (3.2 : ℝ) 3.6 := by
  have q1 : 1.158 * 0.2044 ≤ β * x := mul_le_mul t1 x1 (by norm_num) (by linarith)
  have q2 : β * x ≤ 1.16342 * 0.2135 := mul_le_mul t2 x2 (by linarith) (by norm_num)
  have l1 : 1.197 ≤ α := by
    by_contra h
    linarith [mul_pos hl0 (sub_pos.2 (not_le.1 h))]
  have l2 : α ≤ 1.207 := by
    by_contra h
    linarith [mul_pos hl0 (sub_pos.2 (not_le.1 h)), not_le.1 h]
  have s1 : (1.197 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) l1 2
  have s2 : α ^ 2 ≤ 1.207 ^ 2 := pow_le_pow_left₀ hl0.le l2 2
  have u1 : 1.158 * 0.592 ≤ β * y := mul_le_mul t1 X1 (by norm_num) (by linarith)
  have u2 : β * y ≤ 1.16342 * 0.6249 := mul_le_mul t2 X2 (by linarith) (by norm_num)
  have v1 : 3.281 * 1.197 ^ 2 ≤ p * α ^ 2 := mul_le_mul p1 s1 (by norm_num) (by linarith)
  have v2 : p * α ^ 2 ≤ 3.338 * 1.207 ^ 2 := mul_le_mul p2 s2 (sq_nonneg _) (by norm_num)
  norm_num at q1 q2 s1 s2 u1 u2 v1 v2
  constructor <;> linarith

/-- All bounds that are needed for the wave with `φ = π / 3`. -/
theorem numbers : ∃ m ∈ Ioo (0 : ℝ) 1, gap m (Real.pi / 3) = 0 ∧ period m (Real.pi / 3) ∈ Icc (3.28 : ℝ) 3.34 ∧
    period m (Real.pi / 3) * level m (Real.pi / 3) ^ 2 - 2 * time m (Real.pi / 3) * excess m (Real.pi / 2) ∈ Icc (3.2 : ℝ) 3.6 ∧
    1.5 * profile m (Real.pi / 3) (period m (Real.pi / 3) / 2) ≤ profile m (Real.pi / 3) (1 / 2) := by
  have hpi := Real.pi_pos
  obtain ⟨r1, r2⟩ := sqrt_three
  obtain ⟨a1, a2, a3⟩ := low_third
  obtain ⟨b1, b2, b3⟩ := high_third
  obtain ⟨c1, c2⟩ := low_half
  obtain ⟨d1, d2⟩ := high_half
  have hφ : 0 < Real.pi / 3 := by positivity
  have hφ' : Real.pi / 3 < Real.pi / 2 := by linarith
  have g1 : gap 0.5632 (Real.pi / 3) < 0 := by
    have hl := (level_third (m := 0.5632) (d := 0.76) (by norm_num) (by norm_num)).2
    rw [gap_factor _ hl rfl]
    set κ : ℝ := (1 - 0.5632 * (9 / 16)) / (√3 / 2 * 0.76) with hκ
    have k1 : 1.038 ≤ κ := by rw [hκ, le_div_iff₀ (by positivity)]; norm_num; linarith
    refine mul_neg_of_pos_of_neg (by linarith) ?_
    nlinarith
  have g2 : 0 < gap (7 / 12) (Real.pi / 3) := by
    have hl := (level_third (m := 7 / 12) (d := 3 / 4) (by norm_num) (by norm_num)).2
    rw [gap_factor _ hl rfl]
    set κ : ℝ := (1 - 7 / 12 * (9 / 16)) / (√3 / 2 * (3 / 4)) with hκ
    have k1 : κ ≤ 1.0345 := by rw [hκ, div_le_iff₀ (by positivity)]; norm_num; linarith
    have k2 : 1.034 ≤ κ := by rw [hκ, le_div_iff₀ (by positivity)]; norm_num; linarith
    have b0 := le_time (m := 7 / 12) (φ := Real.pi / 3) (by norm_num) (by norm_num) hφ.le
    refine mul_pos (by linarith) ?_
    have : κ ^ 2 * time (7 / 12) (Real.pi / 3) ≤ κ ^ 2 * 1.16342 := mul_le_mul_of_nonneg_left b1 (sq_nonneg _)
    nlinarith
  obtain ⟨m, ⟨hm1, hm2⟩, hgap⟩ := intermediate_value_Ioo (by norm_num : (0.5632 : ℝ) ≤ 7 / 12)
    ((gap_continuousOn hφ hφ').mono (Icc_subset_Icc (by norm_num) (by norm_num))) ⟨g1, g2⟩
  have h0 : 0 < m := lt_trans (by norm_num) hm1
  have h1 : m < 1 := hm2.trans (by norm_num)
  simp only at hgap
  have n : (0 : ℝ) ≤ 0.5632 := by norm_num
  have n1 : (7 / 12 : ℝ) < 1 := by norm_num
  have t1 := a1.trans (time_mono n hm1.le h1 hφ.le)
  have t2 := (time_mono h0.le hm2.le n1 hφ.le).trans b1
  have x1 := a2.trans (excess_mono n hm1.le h1 hφ.le)
  have x2 := (excess_mono h0.le hm2.le n1 hφ.le).trans b3
  have hh : 0 ≤ Real.pi / 2 := by positivity
  have T1 := c1.trans (time_mono n hm1.le h1 hh)
  have T2 := (time_mono h0.le hm2.le n1 hh).trans d1
  have X1 := c2.trans (excess_mono n hm1.le h1 hh)
  have X2 := (excess_mono h0.le hm2.le n1 hh).trans d2
  obtain ⟨hs, he, hb⟩ := shape_pos h0.le h1 hφ hφ'
  have p1 : 3.281 ≤ period m (Real.pi / 3) := by rw [period, le_div_iff₀ hb]; linarith
  have p2 : period m (Real.pi / 3) ≤ 3.338 := by rw [period, div_le_iff₀ hb]; linarith
  refine ⟨m, ⟨h0, h1⟩, hgap, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have hl0 : 0 < level m (Real.pi / 3) := by
      have := profile_pos h0.le h1 hφ hφ' (1 / 2)
      rwa [profile_half h0.le h1] at this
    rw [gap] at hgap
    generalize level m (Real.pi / 3) = α at *
    generalize time m (Real.pi / 3) = β at *
    generalize excess m (Real.pi / 3) = x at *
    generalize excess m (Real.pi / 2) = y at *
    generalize period m (Real.pi / 3) = p at *
    exact number_bounds hl0 hgap t1 t2 x1 x2 X1 X2 p1 p2
  · rw [profile_half h0.le h1, level_eq h0.le h1, profile_low h0.le h1 hφ hφ', ← mul_assoc, mul_comm (1.5 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hr := root_sq h0.le h1 (Real.pi / 3)
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)] at hr
    have hr0 := root_pos h0.le h1 (Real.pi / 3)
    rw [Real.cos_pi_div_three]
    generalize root m (Real.pi / 3) = d at *
    have e1 : d ≤ 0.76 := by nlinarith
    nlinarith

end SIRS.FixedProtection
