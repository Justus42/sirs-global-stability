module

public import Mathlib

@[expose] public section

/-!
# Sequences with growing quotients

`p` is a positive sequence with `p 0 = 1` whose quotients `p (n + 1) / p n` do not fall. Then (Kaluza) the coefficients `c n` in
`p (n + 1) = ∑ i ≤ n, c i * p (n - i)` are not negative. `exists_weights` draws the consequence used here: if `z` is the convolution
of `p` and `x`, and `φ` does not fall, the sum of `φ (z n) * (x n - z n / σ)` is bounded from below.
-/

open Finset

namespace SIRS.GammaProtection

variable {p : ℕ → ℝ}

theorem exists_coeff (p : ℕ → ℝ) (h0 : p 0 = 1) :
    ∃ c : ℕ → ℝ, ∀ n, p (n + 1) = ∑ i ∈ range (n + 1), c i * p (n - i) := by
  set Q : PowerSeries ℝ := PowerSeries.mk p with hQ
  have hc0 : PowerSeries.constantCoeff Q = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ, PowerSeries.coeff_mk, h0]
  have hinv : Q⁻¹ * Q = 1 := PowerSeries.inv_mul_cancel Q (by rw [hc0]; exact one_ne_zero)
  refine ⟨fun n => -PowerSeries.coeff (n + 1) Q⁻¹, fun n => ?_⟩
  have h1 := congrArg (PowerSeries.coeff (n + 1)) hinv
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i Q⁻¹ * PowerSeries.coeff j Q), sum_range_succ', PowerSeries.coeff_one] at h1
  have h2 : ∀ k, PowerSeries.coeff k Q = p k := fun k => by rw [hQ, PowerSeries.coeff_mk]
  simp only [Nat.succ_ne_zero, ite_false, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_inv, hc0, inv_one, one_mul, Nat.add_sub_add_right, h2] at h1
  simp only [neg_mul, sum_neg_distrib]
  linarith

/-- **Kaluza.** -/
theorem coeff_nonneg (hp : ∀ n, 0 < p n) (hlc : ∀ m n, m ≤ n → p (m + 1) * p n ≤ p (n + 1) * p m) {c : ℕ → ℝ}
    (hc : ∀ n, p (n + 1) = ∑ i ∈ range (n + 1), c i * p (n - i)) (h0 : p 0 = 1) (n : ℕ) : 0 ≤ c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := hc n
    rw [sum_range_succ, Nat.sub_self, h0, mul_one] at h1
    rcases n with _ | n
    · simp at h1; rw [← h1]; exact (hp 1).le
    · have h2 := hc n
      have h3 : c (n + 1) * p (n + 1) = ∑ i ∈ range (n + 1), c i * (p (n + 2) * p (n - i) - p (n - i + 1) * p (n + 1)) := by
        have e : ∑ i ∈ range (n + 1), c i * (p (n + 2) * p (n - i) - p (n - i + 1) * p (n + 1)) =
            p (n + 2) * ∑ i ∈ range (n + 1), c i * p (n - i) -
              (∑ i ∈ range (n + 1), c i * p (n + 1 - i)) * p (n + 1) := by
          rw [mul_sum, sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun i hi => ?_
          rw [show n + 1 - i = n - i + 1 by have := mem_range.1 hi; omega]
          ring
        rw [e, ← h2]
        linear_combination (-p (n + 1)) * h1
      refine nonneg_of_mul_nonneg_left (b := p (n + 1)) ?_ (hp _)
      rw [h3]
      exact sum_nonneg fun i hi => mul_nonneg (ih i (mem_range.1 hi)) (sub_nonneg.2 (hlc _ _ (by omega)))

/-- The recursion for the convolution `z` of `p` and `x`. -/
theorem conv_rec {c x z : ℕ → ℝ} (h0 : p 0 = 1) (hc : ∀ n, p (n + 1) = ∑ i ∈ range (n + 1), c i * p (n - i))
    (hz : ∀ n, z n = ∑ m ∈ range (n + 1), p (n - m) * x m) (n : ℕ) :
    x n = z n - ∑ i ∈ range n, c i * z (n - 1 - i) := by
  set Q : PowerSeries ℝ := PowerSeries.mk p with hQ
  set Y : PowerSeries ℝ := PowerSeries.mk x with hY
  set W : PowerSeries ℝ := PowerSeries.mk c with hW
  have h1 : Q = 1 + PowerSeries.X * (W * Q) := by
    ext n
    rcases n with _ | n
    · simp [hQ, h0]
    · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, PowerSeries.coeff_one,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i W * PowerSeries.coeff j Q)]
      simp [hQ, hW, hc n]
  have h2 : ∀ n, PowerSeries.coeff n (Q * Y) = z n := fun n => by
    rw [mul_comm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i Y * PowerSeries.coeff j Q), hz n]
    exact sum_congr rfl fun i _ => by simp [hQ, hY, mul_comm]
  have h3 : Q * Y = Y + PowerSeries.X * (W * (Q * Y)) := by
    conv_lhs => rw [h1]
    ring
  have h4 := congrArg (PowerSeries.coeff n) h3
  rw [h2, map_add] at h4
  rcases n with _ | n
  · simp [hY] at h4; simp [h4]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i W * PowerSeries.coeff j (Q * Y))] at h4
    have h5 : PowerSeries.coeff (n + 1) Y = x (n + 1) := by rw [hY, PowerSeries.coeff_mk]
    have h6 : ∀ k, PowerSeries.coeff k W = c k := fun k => by rw [hW, PowerSeries.coeff_mk]
    simp only [h2, h5, h6, Nat.succ_eq_add_one] at h4
    simp only [Nat.add_sub_cancel]
    linarith

/-- Summation of a convolution. -/
theorem sum_conv (c q : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, ∑ i ∈ range n, c i * q (n - 1 - i) = ∑ m ∈ range N, q m * ∑ i ∈ range (N - 1 - m), c i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun m => q m * ∑ i ∈ range (N + 1 - 1 - m), c i)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero]
    rw [← sum_range_reflect (fun i => c i * q (N - 1 - i)), ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have h1 := mem_range.1 hm
    rw [show N - m = (N - 1 - m) + 1 by omega, sum_range_succ, show N - 1 - (N - 1 - m) = m by omega]
    ring

/-- The weights that belong to `p`: they do not grow, and their convolution with `p` is `1`. -/
theorem exists_weights (h0 : p 0 = 1) (hp : ∀ n, 0 < p n) (hanti : Antitone p)
    (hlc : ∀ m n, m ≤ n → p (m + 1) * p n ≤ p (n + 1) * p m) (hlim : Filter.Tendsto p Filter.atTop (nhds 0)) {σ : ℝ}
    (hσ : ∀ n, ∑ i ∈ range n, p i ≤ σ) :
    ∃ β : ℕ → ℝ, (∀ n, 1 / σ ≤ β n) ∧ (∀ n, ∑ i ∈ range (n + 1), β i * p (n - i) = 1) ∧
      ∀ (φ Φ : ℝ → ℝ) (A : ℝ) (x z : ℕ → ℝ) (N : ℕ), (∀ u v, Φ u - Φ v ≤ φ u * (u - v)) →
        (∀ n, z n = ∑ m ∈ range (n + 1), p (n - m) * x m) → (∀ n < N, |φ (z n) * z n| ≤ A ∧ |Φ (z n)| ≤ A) →
          -(3 * A * ∑ n ∈ range N, (β n - 1 / σ)) ≤ ∑ n ∈ range N, φ (z n) * (x n - z n / σ) := by
  obtain ⟨c, hc⟩ := exists_coeff p h0
  have hc0 := coeff_nonneg hp hlc hc h0
  set β : ℕ → ℝ := fun n => 1 - ∑ i ∈ range n, c i with hβ
  have hσ0 : 0 < σ := by have := hσ 1; rw [sum_range_one, h0] at this; linarith
  have hβ1 : ∀ n, β n ≤ 1 := fun n => by
    have := sum_nonneg fun i (_ : i ∈ range n) => hc0 i
    simp only [hβ]; linarith
  have hβa : Antitone β := antitone_nat_of_succ_le fun n => by
    simp only [hβ, sum_range_succ]; linarith [hc0 n]
  have hone : ∀ n, ∑ i ∈ range (n + 1), β i * p (n - i) = 1 := fun n => by
    -- the convolution of `p` with `1` satisfies the same recursion
    induction n with
    | zero => simp [hβ, h0]
    | succ n ih =>
      have h1 : ∀ k, ∑ i ∈ range (k + 1), β i * p (k - i) = (∑ i ∈ range (k + 1), p i) -
          ∑ i ∈ range k, c i * ∑ l ∈ range (k - 1 - i + 1), p l := fun k => by
        have h2 := sum_conv c (fun m => ∑ l ∈ range (m + 1), p l) (k + 1)
        have e1 : ∑ i ∈ range (k + 1), β i * p (k - i) = (∑ i ∈ range (k + 1), p (k - i)) -
            ∑ i ∈ range (k + 1), (∑ l ∈ range i, c l) * p (k - i) := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by simp only [hβ]; ring
        have e2 : ∑ i ∈ range (k + 1), p (k - i) = ∑ i ∈ range (k + 1), p i := by
          have := sum_range_reflect p (k + 1); simpa using this
        have e3 : ∑ i ∈ range (k + 1), (∑ l ∈ range i, c l) * p (k - i) =
            ∑ i ∈ range k, c i * ∑ l ∈ range (k - 1 - i + 1), p l := by
          have h3 := sum_conv c p (k + 1)
          rw [← sum_range_reflect (fun i => (∑ l ∈ range i, c l) * p (k - i))]
          have e4 : ∑ j ∈ range (k + 1), (∑ l ∈ range (k + 1 - 1 - j), c l) * p (k - (k + 1 - 1 - j)) =
              ∑ m ∈ range (k + 1), p m * ∑ i ∈ range (k + 1 - 1 - m), c i := by
            refine sum_congr rfl fun j hj => ?_
            rw [show k - (k + 1 - 1 - j) = j by have := mem_range.1 hj; omega, mul_comm]
          rw [e4, ← h3]
          -- exchange of the sums
          clear h2 h3 e1 e2 e4 ih
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [sum_range_succ, ihk, sum_range_succ (fun i => c i * ∑ l ∈ range (k + 1 - 1 - i + 1), p l),
              sum_range_succ (fun i => c i * p (k + 1 - 1 - i))]
            simp only [Nat.add_sub_cancel, Nat.sub_self, zero_add, sum_range_one]
            rw [← add_assoc, ← sum_add_distrib]
            congr 1
            refine sum_congr rfl fun i hi => ?_
            have := mem_range.1 hi
            rw [sum_range_succ (fun l => p l) (k - i), show k - 1 - i + 1 = k - i by omega]
            ring
        rw [e1, e2, e3]
      rw [h1 (n + 1)]
      rw [h1 n] at ih
      rw [sum_range_succ (fun i => p i) (n + 1), hc n]
      rw [show n + 1 - 1 = n from rfl]
      have h3 : ∑ i ∈ range (n + 1), c i * ∑ l ∈ range (n - i + 1), p l =
          ∑ i ∈ range (n + 1), c i * p (n - i) + ∑ i ∈ range n, c i * ∑ l ∈ range (n - 1 - i + 1), p l := by
        rw [sum_range_succ (fun i => c i * ∑ l ∈ range (n - i + 1), p l),
          sum_range_succ (fun i => c i * p (n - i))]
        simp only [Nat.sub_self, zero_add, sum_range_one]
        rw [add_right_comm, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.1 hi
        rw [sum_range_succ, show n - 1 - i + 1 = n - i by omega]
        ring
      rw [h3]
      linarith
  have hlow : ∀ n, 1 / σ ≤ β n := fun n => by
    rw [div_le_iff₀ hσ0]
    have hsplit : ∀ m : ℕ, 1 ≤ n * p m + ∑ i ∈ range (m + 1), β (n + i) * p (m - i) := fun m => by
      have h2 := hone (n + m)
      rw [show n + m + 1 = n + (m + 1) by ring, sum_range_add] at h2
      have h3 : ∑ i ∈ range n, β i * p (n + m - i) ≤ n * p m := by
        have h4 := sum_le_sum (s := range n) (f := fun i => β i * p (n + m - i)) (g := fun _ => p m) fun i hi =>
          (mul_le_of_le_one_left (hp _).le (hβ1 i)).trans (hanti (by have := mem_range.1 hi; omega))
        simpa using h4
      simp only [Nat.add_sub_add_left] at h2
      linarith
    have hβ0 : 0 ≤ β n := by
      by_contra! h
      have h7 : ∀ m : ℕ, 1 ≤ n * p m := fun m => by
        have h6 : ∑ i ∈ range (m + 1), β (n + i) * p (m - i) ≤ 0 := sum_nonpos fun i _ =>
          mul_nonpos_of_nonpos_of_nonneg ((hβa (Nat.le_add_right n i)).trans h.le) (hp _).le
        linarith [hsplit m]
      have h8 := ge_of_tendsto' (hlim.const_mul (n : ℝ)) h7
      linarith
    have h1 : ∀ m : ℕ, 1 ≤ n * p m + β n * σ := fun m => by
      have h4 := sum_le_sum (s := range (m + 1)) fun i _ =>
        mul_le_mul_of_nonneg_right (hβa (Nat.le_add_right n i)) (hp (m - i)).le
      have e2 : ∑ i ∈ range (m + 1), p (m - i) = ∑ i ∈ range (m + 1), p i := by
        have := sum_range_reflect p (m + 1); simpa using this
      rw [← mul_sum, e2] at h4
      linarith [hsplit m, mul_le_mul_of_nonneg_left (hσ (m + 1)) hβ0]
    have h2 := ge_of_tendsto' ((hlim.const_mul (n : ℝ)).add_const (β n * σ)) h1
    linarith
  refine ⟨β, hlow, hone, fun φ Φ A x z N hφ hz hA => ?_⟩
  have h1 : ∀ n, β n * (φ (z n) * z n) + (1 - β n) * Φ (z n) - ∑ i ∈ range n, c i * Φ (z (n - 1 - i)) ≤ φ (z n) * x n := by
    intro n
    have h2 : ∑ i ∈ range n, c i * (Φ (z n) - Φ (z (n - 1 - i))) ≤ ∑ i ∈ range n, c i * (φ (z n) * (z n - z (n - 1 - i))) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ _ _) (hc0 i)
    have e1 : ∑ i ∈ range n, c i * (Φ (z n) - Φ (z (n - 1 - i))) =
        (1 - β n) * Φ (z n) - ∑ i ∈ range n, c i * Φ (z (n - 1 - i)) := by
      rw [show 1 - β n = ∑ i ∈ range n, c i by simp only [hβ]; ring, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ range n, c i * (φ (z n) * (z n - z (n - 1 - i))) =
        φ (z n) * ((1 - β n) * z n - ∑ i ∈ range n, c i * z (n - 1 - i)) := by
      rw [show 1 - β n = ∑ i ∈ range n, c i by simp only [hβ]; ring, sum_mul, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e1, e2] at h2
    rw [conv_rec h0 hc hz n]
    linarith
  have h2 := sum_le_sum fun n (_ : n ∈ range N) => h1 n
  rw [sum_sub_distrib, sum_conv c (fun m => Φ (z m)) N] at h2
  have e1 : ∑ m ∈ range N, Φ (z m) * ∑ i ∈ range (N - 1 - m), c i = ∑ m ∈ range N, Φ (z m) * (1 - β (N - 1 - m)) :=
    sum_congr rfl fun m _ => by simp only [hβ]; ring
  rw [e1, ← sum_sub_distrib] at h2
  have h3 : ∑ n ∈ range N, -(A * (β n - 1 / σ) + A * (β n - 1 / σ) + A * (β (N - 1 - n) - 1 / σ)) ≤
      ∑ n ∈ range N, φ (z n) * (x n - z n / σ) := by
    have e2 : ∑ n ∈ range N, φ (z n) * (x n - z n / σ) = ∑ n ∈ range N, φ (z n) * x n -
        ∑ n ∈ range N, 1 / σ * (φ (z n) * z n) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ => by ring
    rw [e2]
    refine le_trans ?_ (sub_le_sub_right h2 _)
    rw [← sum_sub_distrib]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨a1, a2⟩ := hA n (mem_range.1 hn)
    have b1 := mul_le_mul_of_nonneg_left (abs_le.1 a1).1 (sub_nonneg.2 (hlow n))
    have b2 := mul_le_mul_of_nonneg_left (abs_le.1 a2).2 (sub_nonneg.2 (hlow n))
    have b3 := mul_le_mul_of_nonneg_left (abs_le.1 a2).1 (sub_nonneg.2 (hlow (N - 1 - n)))
    linarith
  refine le_trans (le_of_eq ?_) h3
  have e3 := sum_range_reflect (fun n => β n - 1 / σ) N
  rw [sum_neg_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, e3]
  ring

/-- The sum of the weights above their lower bound. -/
theorem weights_sum {β : ℕ → ℝ} {σ : ℝ} (hp : ∀ n, 0 < p n) (h1 : ∀ n, 1 / σ ≤ β n)
    (h2 : ∀ n, ∑ i ∈ range (n + 1), β i * p (n - i) = 1) (N : ℕ) :
    (∑ n ∈ range N, (β n - 1 / σ)) * ∑ i ∈ range N, p i ≤ ∑ m ∈ range (2 * N), (1 - (∑ i ∈ range (m + 1), p i) / σ) := by
  have e1 : ∀ m, 1 - (∑ i ∈ range (m + 1), p i) / σ = ∑ n ∈ range (m + 1), (β n - 1 / σ) * p (m - n) := fun m => by
    have h3 := sum_range_reflect p (m + 1)
    simp only [Nat.add_sub_cancel] at h3
    conv_lhs => rw [← h2 m, ← h3, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [sub_mul, div_mul_eq_mul_div, one_mul]
  simp only [e1]
  rw [sum_comm' (s := range (2 * N)) (t := fun m => range (m + 1)) (t' := range (2 * N)) (s' := fun n => Ico n (2 * N))
    (h := fun m n => by simp only [mem_range, mem_Ico]; omega), sum_mul]
  have h0 : ∀ n, 0 ≤ ∑ m ∈ Ico n (2 * N), (β n - 1 / σ) * p (m - n) := fun n =>
    sum_nonneg fun m _ => mul_nonneg (sub_nonneg.2 (h1 n)) (hp _).le
  refine le_trans (sum_le_sum fun n hn => ?_) (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : N ≤ 2 * N)) fun n _ _ => h0 n)
  rw [← mul_sum, sum_Ico_eq_sum_range]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (h1 n))
  simp only [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by have := mem_range.1 hn; omega)) fun i _ _ => (hp i).le

end SIRS.GammaProtection
