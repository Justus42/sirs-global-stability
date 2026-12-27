module

public import Mathlib

@[expose] public section

/-!
# Nonnegative sine means force variation

If `∫ sin (ω x) ∂μ` is nonnegative for every `ω > 0`, then `π² / 8 * (∫ x ∂μ)² ≤ ∫ x² ∂μ`. All series run over all `n : ℕ` with
the factor `odd n`, which is `1` for odd `n` and `0` for even `n`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.ProtectionSpread

/-- `1` for odd `n`, `0` for even `n`. -/
noncomputable def odd (n : ℕ) : ℝ := (1 - (-1) ^ n) / 2

lemma odd_eq (n : ℕ) : odd n = 0 ∨ odd n = 1 := by
  rcases Nat.even_or_odd n with h | h
  · left; simp [odd, h.neg_one_pow]
  · right; rw [odd, h.neg_one_pow]; norm_num

lemma odd_nonneg (n : ℕ) : 0 ≤ odd n := by rcases odd_eq n with h | h <;> simp [h]
lemma odd_le_one (n : ℕ) : odd n ≤ 1 := by rcases odd_eq n with h | h <;> simp [h]

lemma odd_mul_le (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) : ‖odd n * t‖ ≤ 1 := by
  rcases odd_eq n with h | h <;> simp [h, ht]

/-- The damped square wave is at most `π / 4`. -/
lemma square_wave {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    ∃ S ≤ Real.pi / 4, HasSum (fun n : ℕ => r ^ n * (odd n * Real.sin (n * θ) / n)) S := by
  set z : ℂ := r * Complex.exp (θ * Complex.I) with hz
  have hn : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg h0]; simpa
  have h2 := (Complex.hasSum_taylorSeries_neg_log hn).add (Complex.hasSum_taylorSeries_log hn)
  have h3 := (Complex.hasSum_im h2).mul_left (1 / 2)
  have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hn
  have hp : 0 < (1 + z).re := by simp only [Complex.add_re, Complex.one_re]; linarith [(abs_lt.1 hre).1]
  have hm : 0 < (1 - z).re := by simp only [Complex.sub_re, Complex.one_re]; linarith [(abs_lt.1 hre).2]
  have h4 : HasSum (fun n : ℕ => r ^ n * (odd n * Real.sin (n * θ) / n))
      (1 / 2 * (-Complex.log (1 - z) + Complex.log (1 + z)).im) := by
    convert h3 using 1
    ext n
    have e : z ^ n = ((r ^ n : ℝ) : ℂ) * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hz, mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf
    have e2 : z ^ n / n + (-1) ^ (n + 1) * z ^ n / n = ((2 * odd n / n * r ^ n : ℝ) : ℂ) * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
      rw [e, odd]; push_cast; ring
    rw [e2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    ring
  refine ⟨_, ?_, h4⟩
  · have hq : 0 < ((1 + z) * (starRingEnd ℂ) (1 - z)).re := by
      have : ((1 + z) * (starRingEnd ℂ) (1 - z)).re = 1 - (z.re ^ 2 + z.im ^ 2) := by
        simp [Complex.mul_re]; ring
      rw [this]
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg z]
    simp only [Complex.add_im, Complex.neg_im, Complex.log_im]
    have a1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hp)
    have a2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hm)
    have a3 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq)
    have p0 : (1 + z) ≠ 0 := fun h => by simp [h] at hp
    have m0 : (starRingEnd ℂ) (1 - z) ≠ 0 := fun h => by
      rw [map_eq_zero] at h; simp [h] at hm
    have a4 : Complex.arg ((starRingEnd ℂ) (1 - z)) = -Complex.arg (1 - z) := by
      rw [Complex.arg_conj, ite_eq_right]
      intro h; rw [h] at a2; have := abs_lt.1 a2; linarith [Real.pi_pos]
    have a5 := Complex.arg_mul p0 m0 (by
      rw [a4]; have b1 := abs_lt.1 a1; have b2 := abs_lt.1 a2
      constructor <;> linarith)
    rw [a5, a4] at a3
    linarith [(abs_lt.1 a3).2]

/-- The value of the cubic Bernoulli series. -/
lemma cubic_series {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 3 * Real.sin (2 * Real.pi * n * x))
      ((2 * Real.pi) ^ 3 / 12 * (x ^ 3 - 3 / 2 * x ^ 2 + x / 2)) := by
  have h := hasSum_one_div_nat_pow_mul_sin one_ne_zero hx
  convert h using 1
  have : Polynomial.bernoulli 3 = Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 2 + Polynomial.C (1 / 2) * Polynomial.X := by
    refine Polynomial.funext fun q => ?_
    rw [Polynomial.bernoulli]
    simp [Finset.sum_range_succ, bernoulli, bernoulli'_one, bernoulli'_two, bernoulli'_three, Nat.choose]
    ring
  simp [this, Nat.factorial]
  ring

/-- The odd part of the cubic series at an angle between `0` and `π`. -/
lemma odd_cubic {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    HasSum (fun n : ℕ => odd n * Real.sin (n * θ) / (n : ℝ) ^ 3) (Real.pi * θ * (Real.pi - θ) / 8) := by
  have hp := Real.pi_pos
  have a := cubic_series (x := θ / (2 * Real.pi)) ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have b := cubic_series (x := θ / (2 * Real.pi) + 1 / 2) ⟨by positivity, by
    have : θ / (2 * Real.pi) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith⟩
  convert (a.sub b).mul_left (1 / 2) using 1
  · ext n
    have e1 : 2 * Real.pi * n * (θ / (2 * Real.pi)) = n * θ := by field_simp
    have e2 : 2 * Real.pi * n * (θ / (2 * Real.pi) + 1 / 2) = n * θ + n * Real.pi := by field_simp
    rw [e1, e2, Real.sin_add_nat_mul_pi, odd]
    ring
  · field_simp
    ring

lemma odd_cubic_summable (θ : ℝ) : Summable (fun n : ℕ => odd n * Real.sin (n * θ) / (n : ℝ) ^ 3) := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)) fun n => ?_
  rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)]
  gcongr
  exact odd_mul_le n (Real.abs_sin_le_one _)

/-- The parabola lies below the odd periodic extension of its first arch. -/
lemma parabola_le {θ : ℝ} (h0 : 0 ≤ θ) :
    Real.pi * θ * (Real.pi - θ) / 8 ≤ ∑' n : ℕ, odd n * Real.sin (n * θ) / (n : ℝ) ^ 3 := by
  have hp := Real.pi_pos
  rcases le_total θ Real.pi with h1 | h1
  · rw [(odd_cubic h0 h1).tsum_eq]
  rcases le_total θ (2 * Real.pi) with h2 | h2
  · have h := (odd_cubic (θ := 2 * Real.pi - θ) (by linarith) (by linarith)).neg
    have e : (fun n : ℕ => -(odd n * Real.sin (n * (2 * Real.pi - θ)) / (n : ℝ) ^ 3)) =
        fun n : ℕ => odd n * Real.sin (n * θ) / (n : ℝ) ^ 3 := by
      ext n
      have : (n : ℝ) * (2 * Real.pi - θ) = n * (2 * Real.pi) - n * θ := by ring
      rw [this, Real.sin_nat_mul_two_pi_sub]
      ring
    rw [e] at h
    rw [h.tsum_eq]
    have : 0 ≤ Real.pi * ((θ - Real.pi) * (θ - Real.pi)) := by positivity
    nlinarith
  · have h3 : -(Real.pi ^ 2 / 6) ≤ ∑' n : ℕ, odd n * Real.sin (n * θ) / (n : ℝ) ^ 3 := by
      rw [← hasSum_zeta_two.tsum_eq, ← tsum_neg]
      refine Summable.tsum_le_tsum (fun n => ?_) hasSum_zeta_two.summable.neg (odd_cubic_summable θ)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hs : -1 ≤ odd n * Real.sin (n * θ) := by
        rcases odd_eq n with h | h <;> rw [h]
        · norm_num
        · linarith [Real.neg_one_le_sin (n * θ)]
      calc -(1 / (n : ℝ) ^ 2) ≤ -(1 / (n : ℝ) ^ 3) := by
            apply neg_le_neg; gcongr; norm_num
        _ = -1 / (n : ℝ) ^ 3 := by ring
        _ ≤ _ := by gcongr
    refine le_trans ?_ h3
    have h4 := Real.pi_gt_three
    have h5 : 2 * Real.pi * Real.pi ≤ θ * (θ - Real.pi) := by nlinarith
    nlinarith [mul_pos hp hp]

variable {μ : Measure ℝ}

/-- The harmonic sum of the nonnegative sine means is at most `π / 4`. -/
lemma harmonic_le [IsProbabilityMeasure μ] {a : ℝ} (hs : ∀ n : ℕ, 0 ≤ ∫ x, Real.sin (n * (a * x)) ∂μ) (N : ℕ) :
    ∑ n ∈ Finset.range N, odd n * (∫ x, Real.sin (n * (a * x)) ∂μ) / n ≤ Real.pi / 4 := by
  set s : ℕ → ℝ := fun n => ∫ x, Real.sin (n * (a * x)) ∂μ with hsd
  have hi : ∀ n : ℕ, Integrable (fun x => Real.sin (n * (a * x))) μ := fun n =>
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => Real.abs_sin_le_one _)
  have hs1 : ∀ n, s n ≤ 1 := fun n => by
    calc s n ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono (hi n) (integrable_const _) fun x => Real.sin_le_one _
      _ = 1 := by simp
  have key : ∀ r : ℝ, 0 ≤ r → r < 1 → ∑ n ∈ Finset.range N, r ^ n * (odd n * s n / n) ≤ Real.pi / 4 := by
    intro r h0 h1
    have hb : ∀ (n : ℕ) (t : ℝ), |t| ≤ 1 → ‖r ^ n * (odd n * t / n)‖ ≤ r ^ n := by
      intro n t ht
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ r ^ n)]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [norm_div, Real.norm_natCast]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_le_one_of_le₀ ((odd_mul_le n ht).trans hn1) (by positivity)
    have hg := summable_geometric_of_lt_one h0 h1
    have h2 : HasSum (fun n => ∫ x, r ^ n * (odd n * Real.sin (n * (a * x)) / n) ∂μ)
        (∫ x, ∑' n : ℕ, r ^ n * (odd n * Real.sin (n * (a * x)) / n) ∂μ) :=
      hasSum_integral_of_dominated_convergence (fun n _ => r ^ n) (fun n => by fun_prop)
        (fun n => .of_forall fun x => hb n _ (Real.abs_sin_le_one _)) (.of_forall fun _ => hg) (integrable_const _)
        (.of_forall fun x => (Summable.of_norm_bounded hg fun n => hb n _ (Real.abs_sin_le_one _)).hasSum)
    have h3 : (fun n => ∫ x, r ^ n * (odd n * Real.sin (n * (a * x)) / n) ∂μ) = fun n => r ^ n * (odd n * s n / n) := by
      ext n
      rw [integral_const_mul, integral_div, integral_const_mul]
    rw [h3] at h2
    refine (h2.summable.sum_le_tsum _ fun n _ => ?_).trans ?_
    · have := odd_nonneg n; have := hs n; positivity
    rw [h2.tsum_eq]
    calc _ ≤ ∫ _, Real.pi / 4 ∂μ := by
          refine integral_mono (Integrable.of_bound ?_ (∑' n : ℕ, r ^ n) (.of_forall fun x => ?_)) (integrable_const _) fun x => ?_
          · exact (Measurable.tsum fun n => by fun_prop).aestronglyMeasurable
          · exact tsum_of_norm_bounded hg.hasSum fun n => hb n _ (Real.abs_sin_le_one _)
          · obtain ⟨S, hS, h⟩ := square_wave h0 h1 (a * x)
            exact h.tsum_eq.trans_le hS
      _ = _ := by simp
  have hc : Tendsto (fun r : ℝ => ∑ n ∈ Finset.range N, r ^ n * (odd n * s n / n)) (𝓝[<] 1)
      (𝓝 (∑ n ∈ Finset.range N, (1 : ℝ) ^ n * (odd n * s n / n))) := by
    have : Continuous fun r : ℝ => ∑ n ∈ Finset.range N, r ^ n * (odd n * s n / n) := by fun_prop
    exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
  simp only [one_pow, one_mul] at hc
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr using key r hr.1.le hr.2

/-- **The least second moment.** -/
theorem second_moment [IsProbabilityMeasure μ] (h0 : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x => x) μ)
    (hi2 : Integrable (fun x => x ^ 2) μ) (hT : 0 < ∫ x, x ∂μ) (hs : ∀ ω > 0, 0 ≤ ∫ x, Real.sin (ω * x) ∂μ) :
    Real.pi ^ 2 / 8 * (∫ x, x ∂μ) ^ 2 ≤ ∫ x, x ^ 2 ∂μ := by
  have hp := Real.pi_pos
  set T := ∫ x, x ∂μ
  set M := ∫ x, x ^ 2 ∂μ
  set a := 4 / (Real.pi * T) with ha
  have ha0 : 0 < a := by positivity
  have hs' : ∀ n : ℕ, 0 ≤ ∫ x, Real.sin (n * (a * x)) ∂μ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    simp_rw [← mul_assoc]
    exact hs _ (by positivity)
  have hb : ∀ (n : ℕ) (x : ℝ), ‖odd n * Real.sin (n * (a * x)) / (n : ℝ) ^ 3‖ ≤ 1 / (n : ℝ) ^ 3 := fun n x => by
    rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)]
    gcongr
    exact odd_mul_le n (Real.abs_sin_le_one _)
  have hsum := Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)
  have h2 : HasSum (fun n => ∫ x, odd n * Real.sin (n * (a * x)) / (n : ℝ) ^ 3 ∂μ)
      (∫ x, ∑' n : ℕ, odd n * Real.sin (n * (a * x)) / (n : ℝ) ^ 3 ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun n _ => 1 / (n : ℝ) ^ 3) (fun n => by fun_prop)
      (fun n => .of_forall fun x => hb n x) (.of_forall fun _ => hsum) (integrable_const _)
      (.of_forall fun x => (odd_cubic_summable _).hasSum)
  have h3 : ∫ x, ∑' n : ℕ, odd n * Real.sin (n * (a * x)) / (n : ℝ) ^ 3 ∂μ ≤ Real.pi / 4 := by
    rw [← h2.tsum_eq]
    refine h2.summable.tsum_le_of_sum_range_le fun N => (Finset.sum_le_sum fun n _ => ?_).trans (harmonic_le hs' N)
    rw [integral_div, integral_const_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := mul_nonneg (odd_nonneg n) (hs' n)
    gcongr
    exact le_self_pow₀ hn1 (by norm_num)
  have h4 : ∫ x, Real.pi * (a * x) * (Real.pi - a * x) / 8 ∂μ ≤
      ∫ x, ∑' n : ℕ, odd n * Real.sin (n * (a * x)) / (n : ℝ) ^ 3 ∂μ := by
    refine integral_mono_ae ?_ ?_ ?_
    · have : (fun x => Real.pi * (a * x) * (Real.pi - a * x) / 8) =
          fun x => Real.pi ^ 2 * a / 8 * x - Real.pi * a ^ 2 / 8 * x ^ 2 := by ext x; ring
      rw [this]; exact (hi.const_mul _).sub (hi2.const_mul _)
    · refine Integrable.of_bound ?_ (∑' n : ℕ, 1 / (n : ℝ) ^ 3) (.of_forall fun x => ?_)
      · exact (Measurable.tsum fun n => by fun_prop).aestronglyMeasurable
      · exact tsum_of_norm_bounded hsum.hasSum fun n => hb n x
    · filter_upwards [h0] with x hx using parabola_le (by positivity)
  have h5 : ∫ x, Real.pi * (a * x) * (Real.pi - a * x) / 8 ∂μ = Real.pi ^ 2 * a / 8 * T - Real.pi * a ^ 2 / 8 * M := by
    have : (fun x => Real.pi * (a * x) * (Real.pi - a * x) / 8) =
        fun x => Real.pi ^ 2 * a / 8 * x - Real.pi * a ^ 2 / 8 * x ^ 2 := by ext x; ring
    rw [this, integral_sub (hi.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
  have h6 := h5 ▸ h4.trans h3
  have e1 : Real.pi ^ 2 * a / 8 * T = Real.pi / 2 := by rw [ha]; field_simp; norm_num
  have e2 : Real.pi * a ^ 2 / 8 * M = 2 * M / (Real.pi * T ^ 2) := by rw [ha]; field_simp; ring
  rw [e1, e2] at h6
  have h7 : Real.pi / 4 ≤ 2 * M / (Real.pi * T ^ 2) := by linarith
  rw [le_div_iff₀ (by positivity)] at h7
  linarith

end SIRS.ProtectionSpread
