module

public import SIRS.InfectionAge.Core

@[expose] public section

/-!
# The Lyapunov function over all cities

As in `SIRS/InfectionAge/Core.lean`, but the past infections of all cities enter the balance of every city. `q i` is the
number of infections per unit of time in city `i` at the equilibrium. The logarithms are taken of the ratio to the
equilibrium, and the balances of the cities are added with weights `v i` for which the exchange between the cities
cancels.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionNetwork

open SIRS.AgeStructure SIRS.InfectionAge

/-- Jensen's inequality for the logarithm, in the form of a tangent, for infections from several cities, of which only a
part of the past is known. `N` is the number of infections per unit of time if as many people were susceptible as at the
equilibrium. -/
theorem past_bound {ι : Type*} [Fintype ι] {G J : ι → ℝ → ℝ} {q : ι → ℝ} {a t N p : ℝ} (hat : a ≤ t)
    (hG0 : ∀ j u, 0 ≤ G j u) (hJ0 : ∀ j, ∀ s ∈ Icc a t, 0 < J j s) (hq : ∀ j, 0 < q j) (hN : 0 < N) (hp : 0 < p)
    (hi0 : ∀ j, IntervalIntegrable (fun s => G j (t - s)) volume a t)
    (hi1 : ∀ j, IntervalIntegrable (fun s => G j (t - s) * J j s) volume a t)
    (hi2 : ∀ j, IntervalIntegrable (fun s => G j (t - s) * Real.log (J j s / q j)) volume a t)
    (hμ : ∑ j, q j * ∫ s in a..t, G j (t - s) ≤ p) (hle : ∑ j, ∫ s in a..t, G j (t - s) * J j s ≤ N) :
    N - p * Real.log (N / p) ≤ (∑ j, ∫ s in a..t, G j (t - s) * (J j s - q j * Real.log (J j s / q j))) +
      (N - ∑ j, ∫ s in a..t, G j (t - s) * J j s) +
      (p - ∑ j, q j * ∫ s in a..t, G j (t - s)) * (1 + |Real.log (N / p)|) := by
  set L := Real.log (N / p) with hL
  have h1 : ∀ j, q j * ∫ s in a..t, G j (t - s) * Real.log (J j s / q j) ≤
      (q j * ∫ s in a..t, G j (t - s)) * (L - 1) + (∫ s in a..t, G j (t - s) * J j s) * (p / N) := by
    intro j
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (((hi0 j).const_mul _).mul_const _) ((hi1 j).mul_const _)]
    refine intervalIntegral.integral_mono_on hat ((hi2 j).const_mul _)
      ((((hi0 j).const_mul _).mul_const _).add ((hi1 j).mul_const _)) fun s hs => ?_
    have h2 := Real.log_le_sub_one_of_pos (div_pos (div_pos (hJ0 j s hs) (hq j)) (div_pos hN hp))
    rw [Real.log_div (div_pos (hJ0 j s hs) (hq j)).ne' (div_pos hN hp).ne', ← hL] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hq j).le (hG0 j (t - s)))
    have h4 : q j * G j (t - s) * (J j s / q j / (N / p) - 1) = G j (t - s) * J j s * (p / N) - q j * G j (t - s) := by
      have := (hq j).ne'
      field_simp
    rw [h4] at h3
    linarith
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h2
  have h3 : (∑ j, ∫ s in a..t, G j (t - s) * J j s) * (p / N) ≤ p := by
    calc _ ≤ N * (p / N) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = p := by field_simp
  have h4 : ∑ j, ∫ s in a..t, G j (t - s) * (J j s - q j * Real.log (J j s / q j)) =
      (∑ j, ∫ s in a..t, G j (t - s) * J j s) - ∑ j, q j * ∫ s in a..t, G j (t - s) * Real.log (J j s / q j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi1 j) ((hi2 j).const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left (neg_abs_le L) (sub_nonneg.2 hμ)
  linarith

/-- The storage: what past infections still contribute is at most what they contribute altogether, up to a constant. -/
theorem store_bound {g h : ℝ → ℝ} {a t K H C κ : ℝ} (hat : a ≤ t) (hg : Integrable g) (hgn : ∀ u < 0, g u = 0)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (htail : ∀ u, 0 ≤ u → 0 ≤ K - ∫ v in 0..u, g v ∧ K - ∫ v in 0..u, g v ≤ C * Real.exp (-(κ * u)))
    (hh : IntervalIntegrable h volume a t) (hlow : ∀ s ∈ Icc a t, -H ≤ h s) :
    ∫ s in a..t, ∫ r in a..s, g (s - r) * h r ≤ K * (∫ s in a..t, h s) + H * C / κ := by
  have hGi : IntervalIntegrable (fun r => (∫ u in 0..t - r, g u) * h r) volume a t := by
    refine hh.continuousOn_mul (Continuous.continuousOn ?_)
    exact (intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) 0).comp
      (by fun_prop : Continuous fun r => t - r)
  rw [(integral_past hg hgn hat hh).2]
  have h3 : ∫ r in a..t, -(H * C * Real.exp (-(κ * (t - r)))) ≤
      ∫ r in a..t, (K * h r - (∫ u in 0..t - r, g u) * h r) := by
    refine intervalIntegral.integral_mono_on hat
      ((by fun_prop : Continuous fun r => -(H * C * Real.exp (-(κ * (t - r))))).intervalIntegrable _ _)
      ((hh.const_mul K).sub hGi) fun r hr => ?_
    obtain ⟨h4, h5⟩ := htail (t - r) (by linarith [hr.2])
    have h6 := mul_le_mul_of_nonneg_left (hlow r hr) h4
    have h7 := mul_le_mul_of_nonneg_left h5 hH
    linarith
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub (hh.const_mul K) hGi,
    intervalIntegral.integral_const_mul K h] at h3
  linarith [integral_exp_le' (a := a) (t := t) hκ (mul_nonneg hH hC)]

/-- One city: if the energy and the losses up to now stay bounded, the state tends to the equilibrium. -/
theorem city_tendsto {c d m ρ a B M : ℝ} {S z F J : ℝ → ℝ} (hc : 0 < c) (hd : 0 < d) (hm : 0 ≤ m)
    (h0 : 0 < ρ) (h1 : ρ < 1)
    (hS : ∀ b, a ≤ b → AEDeriv S (fun t => m * (1 - S t) + d * z t - S t * F t) a b)
    (hz : ∀ b, a ≤ b → AEDeriv z (fun t => c * (1 - S t) - (c + d + m) * z t) a b)
    (hS0 : ∀ t, a ≤ t → 0 < S t ∧ S t ≤ 1) (hz0 : ∀ t, a ≤ t → 0 < z t ∧ z t ≤ 1)
    (hJ : ∀ t, a ≤ t → J t = S t * F t) (hJ0 : ∀ t, a ≤ t → 0 < J t ∧ J t ≤ F t ∧ J t ≤ M)
    (hbal : ∀ t, a ≤ t → energy c d m ρ (S t) (z t) + ∫ s in a..t, loss c d m ρ (S s) (z s) ≤ B) :
    Tendsto (fun t => (S t, z t)) atTop (𝓝 (ρ, c * (1 - ρ) / (c + d + m))) := by
  have hsum : 0 < c + d + m := by linarith
  have hM : 0 < M := (hJ0 a le_rfl).1.trans_le (hJ0 a le_rfl).2.2
  have hl0 : ∀ s, a ≤ s → 0 ≤ loss c d m ρ (S s) (z s) := fun s hs =>
    loss_nonneg hc hd hm h0 h1 (hS0 s hs).1 (hS0 s hs).2 (hz0 s hs).1
  obtain ⟨ε, hε, hlow⟩ := exists_lower_bound hc hd hm h0 h1 B
  have hin : ∀ t, a ≤ t → (S t, z t) ∈ Icc ε 1 ×ˢ Icc ε 1 := fun t ht => by
    have h2 : 0 ≤ ∫ s in a..t, loss c d m ρ (S s) (z s) := intervalIntegral.integral_nonneg ht fun s hs => hl0 s hs.1
    have h3 := hlow (S t) (z t) (hS0 t ht).1 (hS0 t ht).2 (hz0 t ht).1 (hz0 t ht).2 (by linarith [hbal t ht])
    exact ⟨⟨h3.1, (hS0 t ht).2⟩, ⟨h3.2, (hz0 t ht).2⟩⟩
  have hsub : (Icc ε 1 ×ˢ Icc ε 1 : Set (ℝ × ℝ)) ⊆ Ioi 0 ×ˢ Ioi 0 :=
    prod_mono (fun x hx => hε.trans_le hx.1) fun x hx => hε.trans_le hx.1
  refine tendsto_of_integral_bounded (a := a) (L := c + d + m + M) (B := B) (isCompact_Icc.prod isCompact_Icc)
    ((loss_continuousOn c d m h0).mono hsub)
    (fun p hp => loss_nonneg hc hd hm h0 h1 (hsub hp).1 hp.1.2 (hsub hp).2)
    (fun p hp hp0 => Prod.ext_iff.2 (eq_of_loss_eq_zero hc hd hm h0 h1 (hsub hp).1 hp.1.2 (hsub hp).2 hp0)) hin
    (fun s t hs hst => ?_) fun t ht => ?_
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_sub_le_of_deriv ((hS t (hs.trans hst)).mono hs hst le_rfl) hst fun r hr => ?_)
      (abs_sub_le_of_deriv ((hz t (hs.trans hst)).mono hs hst le_rfl) hst fun r hr => ?_)
    · have ha : a ≤ r := hs.trans hr.1.le
      have h2 := hS0 r ha
      have h3 := hz0 r ha
      have h4 := hJ0 r ha
      rw [hJ r ha] at h4
      have h5 := mul_le_mul_of_nonneg_left h3.2 hd.le
      have h6 := mul_le_mul_of_nonneg_left (show 1 - S r ≤ 1 by linarith) hm
      have h7 := mul_nonneg hd.le h3.1.le
      have h8 := mul_nonneg hm (show 0 ≤ 1 - S r by linarith)
      rw [abs_le]
      constructor <;> linarith
    · have ha : a ≤ r := hs.trans hr.1.le
      have h2 := hS0 r ha
      have h3 := hz0 r ha
      have h5 := mul_le_mul_of_nonneg_left h3.2 hsum.le
      have h6 := mul_le_mul_of_nonneg_left (show 1 - S r ≤ 1 by linarith) hc.le
      have h7 := mul_nonneg hsum.le h3.1.le
      have h8 := mul_nonneg hc.le (show 0 ≤ 1 - S r by linarith)
      rw [abs_le]
      constructor <;> linarith
  · have h2 := energy_nonneg hc hd hm h0 h1 (hS0 t ht).1 (hS0 t ht).2 (hz0 t ht).1 (hz0 t ht).2
    linarith [hbal t ht]

/-- One city: after the start the logarithms of the numbers of infections grow at most linearly. -/
theorem city_logs {ρ q M a C₁ C₂ : ℝ} {F J : ℝ → ℝ} (h0 : 0 < ρ) (hq : 0 < q)
    (hF : ∀ t, a ≤ t → 0 < F t ∧ F t ≤ M) (hJ0 : ∀ t, a ≤ t → 0 < J t ∧ J t ≤ F t ∧ J t ≤ M)
    (hlog : ∀ t, a ≤ t → -Real.log (J t) ≤ C₁ + C₂ * t) :
    ∃ A ≥ 0, ∀ t, a ≤ t → |Real.log (J t / q)| ≤ A + |C₂| * (t - a) ∧
      |Real.log (ρ * F t / q)| ≤ A + |C₂| * (t - a) := by
  refine ⟨|Real.log M| + |Real.log ρ| + |C₁ + C₂ * a| + |Real.log q|, by positivity, fun t ht => ?_⟩
  have h2 := Real.log_le_log (hF t ht).1 (hF t ht).2
  have h2' := Real.log_le_log (hJ0 t ht).1 (hJ0 t ht).2.2
  have h3 := Real.log_le_log (hJ0 t ht).1 (hJ0 t ht).2.1
  have h3' := hlog t ht
  have h4 : C₂ * (t - a) ≤ |C₂| * (t - a) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h5 : 0 ≤ |C₂| * (t - a) := mul_nonneg (abs_nonneg _) (by linarith)
  have h6 := le_abs_self (C₁ + C₂ * a)
  have h7 := le_abs_self (Real.log M)
  have h8 := neg_abs_le (Real.log ρ)
  have h8' := le_abs_self (Real.log ρ)
  have h9 := abs_nonneg (Real.log M)
  have h10 := abs_nonneg (C₁ + C₂ * a)
  have h11 := neg_abs_le (Real.log q)
  have h11' := le_abs_self (Real.log q)
  rw [Real.log_div (hJ0 t ht).1.ne' hq.ne', Real.log_div (mul_pos h0 (hF t ht).1).ne' hq.ne',
    Real.log_mul h0.ne' (hF t ht).1.ne', abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- If the infection is present in every city from a time `a` on, all cities tend to their equilibria. -/
theorem state_tendsto {ι : Type*} [Fintype ι] {c d m ρ q v C₁ C₂ : ι → ℝ} {a κ C M : ℝ} {G : ι → ι → ℝ → ℝ}
    {k : ι → ι → ℝ} {S z F J E : ι → ℝ → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 ≤ m i)
    (h0 : ∀ i, 0 < ρ i) (h1 : ∀ i, ρ i < 1) (hq : ∀ i, q i = (1 - ρ i) * (m i + c i * d i / (c i + d i + m i)))
    (hkq : ∀ i, ∑ j, k i j * q j = q i) (hv : ∀ i, 0 < v i) (hvk : ∀ j, ∑ i, v i * k i j = v j)
    (hG : ∀ i j, Integrable (G i j)) (hG0 : ∀ i j u, 0 ≤ G i j u) (hGn : ∀ i j, ∀ u < 0, G i j u = 0) (hκ : 0 < κ)
    (hC : 0 ≤ C) (htail : ∀ i j u, 0 ≤ u →
      0 ≤ k i j - ∫ x in 0..u, G i j x ∧ k i j - ∫ x in 0..u, G i j x ≤ C * Real.exp (-(κ * u)))
    (hS : ∀ i b, a ≤ b → AEDeriv (S i) (fun t => m i * (1 - S i t) + d i * z i t - S i t * F i t) a b)
    (hz : ∀ i b, a ≤ b → AEDeriv (z i) (fun t => c i * (1 - S i t) - (c i + d i + m i) * z i t) a b)
    (hS0 : ∀ i t, a ≤ t → 0 < S i t ∧ S i t ≤ 1) (hz0 : ∀ i t, a ≤ t → 0 < z i t ∧ z i t ≤ 1)
    (hF : ∀ i t, a ≤ t → 0 < F i t ∧ F i t ≤ M) (hJm : ∀ i, Measurable (J i))
    (hJ : ∀ i t, a ≤ t → J i t = S i t * F i t) (hlog : ∀ i t, a ≤ t → -Real.log (J i t) ≤ C₁ i + C₂ i * t)
    (hE : ∀ i, IntegrableOn (E i) (Ioi a))
    (hpast : ∀ i t, a ≤ t → 0 ≤ ρ i * F i t - ∑ j, ∫ s in a..t, G i j (t - s) * J j s ∧
      ρ i * F i t - ∑ j, ∫ s in a..t, G i j (t - s) * J j s ≤ E i t) (i : ι) :
    Tendsto (fun t => (S i t, z i t)) atTop (𝓝 (ρ i, c i * (1 - ρ i) / (c i + d i + m i))) := by
  have hq0 : ∀ i, 0 < q i := fun i => by
    have h2 : 0 < 1 - ρ i := by linarith [h1 i]
    have h3 := hc i
    have h4 := hd i
    have h5 := hm i
    rw [hq i]
    positivity
  have hM : 0 < M := (hF i a le_rfl).1.trans_le (hF i a le_rfl).2
  have hJ0 : ∀ i t, a ≤ t → 0 < J i t ∧ J i t ≤ F i t ∧ J i t ≤ M := fun i t ht => by
    have h2 := hS0 i t ht
    have h3 := hF i t ht
    rw [hJ i t ht]
    have h4 : S i t * F i t ≤ F i t := mul_le_of_le_one_left h3.1.le h2.2
    exact ⟨mul_pos h2.1 h3.1, h4, h4.trans h3.2⟩
  -- common bounds for the logarithms
  obtain ⟨A, L, hA0, hL0, hlogJ, hlogN⟩ : ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧
      (∀ i t, a ≤ t → |Real.log (J i t / q i)| ≤ A + L * (t - a)) ∧
      ∀ i t, a ≤ t → |Real.log (ρ i * F i t / q i)| ≤ A + L * (t - a) := by
    choose A hA h2 using fun i => city_logs (h0 i) (hq0 i) (hF i) (hJ0 i) (hlog i)
    have h3 : ∀ i t, a ≤ t → A i + |C₂ i| * (t - a) ≤ ∑ i, A i + (∑ i, |C₂ i|) * (t - a) := fun i t ht =>
      add_le_add (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ i)) (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ => abs_nonneg (C₂ i)) (Finset.mem_univ i)) (by linarith))
    exact ⟨∑ i, A i, ∑ i, |C₂ i|, Finset.sum_nonneg fun i _ => hA i, Finset.sum_nonneg fun i _ => abs_nonneg _,
      fun i t ht => (h2 i t ht).1.trans (h3 i t ht), fun i t ht => (h2 i t ht).2.trans (h3 i t ht)⟩
  -- the storage
  set h : ι → ℝ → ℝ := fun j s => J j s - q j * Real.log (J j s / q j) with hh
  have hlm : ∀ j, Measurable fun s => Real.log (J j s / q j) := fun j =>
    Real.measurable_log.comp ((hJm j).div_const _)
  have hJi : ∀ j t, a ≤ t → IntervalIntegrable (J j) volume a t := fun j t ht =>
    intervalIntegrable_of_le_continuous (hJm j) ht (G := fun _ => M) (by fun_prop) fun s hs => by
      rw [abs_of_pos (hJ0 j s hs.1).1]; exact (hJ0 j s hs.1).2.2
  have hhi : ∀ j t, a ≤ t → IntervalIntegrable (h j) volume a t := fun j t ht =>
    (hJi j t ht).sub ((intervalIntegrable_of_le_continuous (hlm j) ht (G := fun s => A + L * (s - a)) (by fun_prop)
      fun s hs => hlogJ j s hs.1).const_mul (q j))
  set H : ι → ℝ := fun j => q j * |Real.log (M / q j)| with hH
  have hH0 : ∀ j, 0 ≤ H j := fun j => mul_nonneg (hq0 j).le (abs_nonneg _)
  have hhlow : ∀ j s, a ≤ s → -H j ≤ h j s := fun j s hs => by
    have h2 := Real.log_le_log (div_pos (hJ0 j s hs).1 (hq0 j)) (div_le_div_of_nonneg_right (hJ0 j s hs).2.2 (hq0 j).le)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self _)) (hq0 j).le
    have h4 := (hJ0 j s hs).1
    simp only [hh, hH]
    linarith
  have hstore : ∀ i j t, a ≤ t →
      ∫ s in a..t, ∫ r in a..s, G i j (s - r) * h j r ≤ k i j * (∫ s in a..t, h j s) + H j * C / κ :=
    fun i j t ht => store_bound ht (hG i j) (hGn i j) hκ hC (hH0 j) (htail i j) (hhi j t ht)
      fun s hs => hhlow j s hs.1
  -- the error
  have hQ0 : 0 ≤ ∑ j, q j := Finset.sum_nonneg fun j _ => (hq0 j).le
  set D := (∑ j, q j) * C * (1 + A + L * (2 / κ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hmem : ∀ i t, a ≤ t → ρ i * F i t - q i * Real.log (ρ i * F i t / q i) ≤
      (∑ j, ∫ s in a..t, G i j (t - s) * h j s) + E i t + D * Real.exp (-(κ / 2 * (t - a))) := by
    intro i t ht
    have hgi : ∀ j, IntervalIntegrable (fun s => G i j (t - s)) volume a t := fun j =>
      ((hG i j).comp_sub_left t).intervalIntegrable
    have hμ : ∀ j, ∫ s in a..t, G i j (t - s) = ∫ x in 0..t - a, G i j x := fun j => by
      rw [intervalIntegral.integral_comp_sub_left (fun s => G i j s) t, sub_self]
    have hb : ∀ j, ∀ {f : ℝ → ℝ} {B : ℝ}, Measurable f → (∀ s ∈ Icc a t, |f s| ≤ B) →
        IntervalIntegrable (fun s => G i j (t - s) * f s) volume a t := by
      intro j f B hf hB
      have h2 := hgi j
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at h2 ⊢
      refine h2.mul_bdd (c := B) hf.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hB s (Ioc_subset_Icc_self hs)
    have e1 : q i - ∑ j, q j * ∫ s in a..t, G i j (t - s) = ∑ j, q j * (k i j - ∫ x in 0..t - a, G i j x) := by
      rw [← hkq i, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hμ j]
      ring
    have h3 : 0 ≤ q i - ∑ j, q j * ∫ s in a..t, G i j (t - s) := by
      rw [e1]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hq0 j).le (htail i j (t - a) (by linarith)).1
    have h4 : q i - ∑ j, q j * ∫ s in a..t, G i j (t - s) ≤ (∑ j, q j) * (C * Real.exp (-(κ * (t - a)))) := by
      rw [e1, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (htail i j (t - a) (by linarith)).2 (hq0 j).le
    have h2 := past_bound ht (hG0 i) (fun j s hs => (hJ0 j s hs.1).1) hq0 (mul_pos (h0 i) (hF i t ht).1) (hq0 i) hgi
      (fun j => hb j (B := M) (hJm j) fun s hs => by rw [abs_of_pos (hJ0 j s hs.1).1]; exact (hJ0 j s hs.1).2.2)
      (fun j => hb j (B := A + L * (t - a)) (hlm j) fun s hs => (hlogJ j s hs.1).trans (by
        have := mul_le_mul_of_nonneg_left (show s - a ≤ t - a by linarith [hs.2]) hL0
        linarith))
      (by linarith) (by linarith [(hpast i t ht).1])
    have h6 : (q i - ∑ j, q j * ∫ s in a..t, G i j (t - s)) * (1 + |Real.log (ρ i * F i t / q i)|) ≤
        (∑ j, q j) * C * ((1 + A + L * (2 / κ)) * Real.exp (-(κ / 2 * (t - a)))) := by
      have h7 := linear_mul_exp_le (A := 1 + A) (B := L) (x := t - a) hκ (by linarith) hL0 (by linarith)
      calc _ ≤ (∑ j, q j) * (C * Real.exp (-(κ * (t - a)))) * (1 + A + L * (t - a)) :=
            mul_le_mul h4 (by linarith [hlogN i t ht]) (by positivity) (by positivity)
        _ = (∑ j, q j) * C * ((1 + A + L * (t - a)) * Real.exp (-(κ * (t - a)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    have h9 := (hpast i t ht).2
    have e : (∑ j, q j) * C * ((1 + A + L * (2 / κ)) * Real.exp (-(κ / 2 * (t - a)))) =
      D * Real.exp (-(κ / 2 * (t - a))) := by rw [hD]; ring
    linarith
  -- the balance of one city
  have hlossi : ∀ i t, a ≤ t → IntervalIntegrable (fun s => loss (c i) (d i) (m i) (ρ i) (S i s) (z i s)) volume a t :=
    fun i t ht => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact (loss_continuousOn (c i) (d i) (m i) (h0 i)).comp
        (((hS i t ht).continuousOn ht).prodMk ((hz i t ht).continuousOn ht)) fun s hs =>
          ⟨(hS0 i s hs.1).1, (hz0 i s hs.1).1⟩
  have hE0 : ∀ i s, a ≤ s → 0 ≤ E i s := fun i s hs => (hpast i s hs).1.trans (hpast i s hs).2
  set W : ι → ℝ → ℝ := fun i t => energy (c i) (d i) (m i) (ρ i) (S i t) (z i t) +
    ∫ s in a..t, loss (c i) (d i) (m i) (ρ i) (S i s) (z i s) with hW
  set b : ι → ℝ := fun i => energy (c i) (d i) (m i) (ρ i) (S i a) (z i a) + (∑ j, H j * C / κ) +
    (∫ s in Ioi a, E i s) + D / (κ / 2) with hb
  have hcity : ∀ i t, a ≤ t → W i t ≤ b i + (∑ j, k i j * ∫ s in a..t, h j s) - ∫ s in a..t, h i s := by
    intro i t ht
    have hU := energy_deriv (ρ := ρ i) ht (hS i t ht) (hz i t ht) (fun s hs => (hS0 i s hs.1).1)
      (fun s hs => (hz0 i s hs.1).1)
    have h2 := hU.integral_eq ht
    have hUi := hU.intervalIntegrable ht
    have hEi : IntervalIntegrable (E i) volume a t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]; exact (hE i).mono_set Ioc_subset_Ioi_self
    have hxi : IntervalIntegrable (fun s => D * Real.exp (-(κ / 2 * (s - a)))) volume a t :=
      (by fun_prop : Continuous fun s => D * Real.exp (-(κ / 2 * (s - a)))).intervalIntegrable _ _
    have hpj : ∀ j, IntervalIntegrable (fun s => ∫ r in a..s, G i j (s - r) * h j r) volume a t := fun j =>
      (integral_past (hG i j) (hGn i j) ht (hhi j t ht)).1
    have hpi : IntervalIntegrable (fun s => ∑ j, ∫ r in a..s, G i j (s - r) * h j r) volume a t := by
      have := IntervalIntegrable.sum Finset.univ fun j _ => hpj j
      refine this.congr fun s _ => ?_
      simp only [Finset.sum_apply]
    have h3 : ∫ s in a..t, ((1 - ρ i) * (m i + c i * d i / (c i + d i + m i)) * Real.log (S i s / ρ i) -
        S i s * F i s + ρ i * F i s - loss (c i) (d i) (m i) (ρ i) (S i s) (z i s)) ≤
        ∫ s in a..t, ((∑ j, ∫ r in a..s, G i j (s - r) * h j r) - h i s + E i s +
          D * Real.exp (-(κ / 2 * (s - a))) - loss (c i) (d i) (m i) (ρ i) (S i s) (z i s)) := by
      refine intervalIntegral.integral_mono_on ht hUi
        ((((hpi.sub (hhi i t ht)).add hEi).add hxi).sub (hlossi i t ht)) fun s hs => ?_
      have h4 := hmem i s hs.1
      have h5 : Real.log (S i s / ρ i) = Real.log (J i s / q i) - Real.log (ρ i * F i s / q i) := by
        have h6 := (hF i s hs.1).1.ne'
        have h7 := (hS0 i s hs.1).1.ne'
        rw [hJ i s hs.1, Real.log_div h7 (h0 i).ne', Real.log_div (mul_ne_zero h7 h6) (hq0 i).ne',
          Real.log_div (mul_ne_zero (h0 i).ne' h6) (hq0 i).ne', Real.log_mul h7 h6, Real.log_mul (h0 i).ne' h6]
        ring
      rw [h5, ← hJ i s hs.1, ← hq i]
      have e : h i s = J i s - q i * Real.log (J i s / q i) := rfl
      rw [e]
      linarith
    rw [h2, intervalIntegral.integral_sub (((hpi.sub (hhi i t ht)).add hEi).add hxi) (hlossi i t ht),
      intervalIntegral.integral_add ((hpi.sub (hhi i t ht)).add hEi) hxi,
      intervalIntegral.integral_add (hpi.sub (hhi i t ht)) hEi, intervalIntegral.integral_sub hpi (hhi i t ht),
      intervalIntegral.integral_finsetSum fun j _ => hpj j] at h3
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstore i j t ht
    rw [Finset.sum_add_distrib] at h4
    have h5 := integral_exp_le (a := a) (t := t) (half_pos hκ) hD0
    have h6 : ∫ s in a..t, E i s ≤ ∫ s in Ioi a, E i s := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_mono_set (hE i) ?_ (ae_of_all _ Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hE0 i s (le_of_lt hs)
    simp only [hW, hb]
    linarith
  -- the weighted sum over all cities
  have hW0 : ∀ i t, a ≤ t → 0 ≤ W i t := fun i t ht =>
    add_nonneg (energy_nonneg (hc i) (hd i) (hm i) (h0 i) (h1 i) (hS0 i t ht).1 (hS0 i t ht).2 (hz0 i t ht).1
      (hz0 i t ht).2) (intervalIntegral.integral_nonneg ht fun s hs => loss_nonneg (hc i) (hd i) (hm i) (h0 i) (h1 i)
        (hS0 i s hs.1).1 (hS0 i s hs.1).2 (hz0 i s hs.1).1)
  have hsumW : ∀ t, a ≤ t → ∑ i, v i * W i t ≤ ∑ i, v i * b i := fun t ht => by
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hcity i t ht) (hv i).le
    have h3 : ∑ i, v i * ∑ j, k i j * ∫ s in a..t, h j s = ∑ j, v j * ∫ s in a..t, h j s := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hvk j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
    rw [h3] at h2
    linarith
  refine city_tendsto (B := (∑ i, v i * b i) / v i) (hc i) (hd i) (hm i) (h0 i) (h1 i) (hS i) (hz i) (hS0 i) (hz0 i)
    (hJ i) (hJ0 i) fun t ht => ?_
  rw [le_div_iff₀ (hv i), mul_comm]
  exact (Finset.single_le_sum (fun i _ => mul_nonneg (hv i).le (hW0 i t ht)) (Finset.mem_univ i)).trans (hsumW t ht)

end SIRS.InfectionNetwork
