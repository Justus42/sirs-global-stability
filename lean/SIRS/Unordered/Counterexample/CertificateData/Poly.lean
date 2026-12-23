module

public import SIRS.Unordered.Counterexample.CertificateData.Digits
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify

/-!
# Integer polynomials given by lists

`rl t P` is the value of an integer polynomial at a real `t`. A polynomial with small coefficients is known
from its value at `2 ^ W`; `absLe_poly` turns the check of that one value into a bound on `[0, 1]`.
-/

@[expose] public section

open Finset Polynomial

namespace SIRS.Unified.Unordered.Counterexample.Cert

noncomputable def pol : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * pol l

/-- Value at a real number. -/
noncomputable def rl (t : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) t

@[simp] theorem rl_C (t : ℝ) (a : ℤ) : rl t (C a) = a := by simp [rl]
@[simp] theorem rl_X (t : ℝ) : rl t X = t := by simp [rl]

theorem rl_eq (t : ℝ) (P : ℤ[X]) : rl t P = (P.map (Int.castRingHom ℝ)).eval t := by simp [rl, eval_map]

theorem hasDerivAt_rl (P : ℤ[X]) (t : ℝ) : HasDerivAt (fun t => rl t P) (rl t (derivative P)) t := by
  simp only [rl_eq, ← derivative_map]
  exact (P.map (Int.castRingHom ℝ)).hasDerivAt t

/-- `P` has at most `n` coefficients, and they are at most `c`. -/
structure Bd (P : ℤ[X]) (n c : ℕ) : Prop where
  deg : ∀ i, n ≤ i → P.coeff i = 0
  le : ∀ i, |P.coeff i| ≤ c

namespace Bd

variable {P Q : ℤ[X]} {n m c d : ℕ}

theorem mono (h : Bd P n c) (hn : n ≤ m) (hc : c ≤ d) : Bd P m d :=
  ⟨fun i hi => h.deg i (hn.trans hi), fun i => (h.le i).trans (by exact_mod_cast hc)⟩

theorem add (h : Bd P n c) (k : Bd Q m d) : Bd (P + Q) (max n m) (c + d) :=
  ⟨fun i hi => by rw [coeff_add, h.deg i (by omega), k.deg i (by omega), add_zero], fun i => by
    rw [coeff_add]; push_cast; exact (abs_add_le _ _).trans (add_le_add (h.le i) (k.le i))⟩

theorem sub (h : Bd P n c) (k : Bd Q m d) : Bd (P - Q) (max n m) (c + d) :=
  ⟨fun i hi => by rw [coeff_sub, h.deg i (by omega), k.deg i (by omega), sub_zero], fun i => by
    rw [coeff_sub]; push_cast; exact (abs_sub _ _).trans (add_le_add (h.le i) (k.le i))⟩

theorem const (a : ℤ) : Bd (C a) 1 a.natAbs :=
  ⟨fun i hi => by rw [coeff_C, ite_eq_right (by omega)], fun i => by
    rw [coeff_C]; split_ifs <;> simp⟩

theorem smul (a : ℤ) (h : Bd P n c) : Bd (C a * P) n (a.natAbs * c) :=
  ⟨fun i hi => by rw [coeff_C_mul, h.deg i hi, mul_zero], fun i => by
    rw [coeff_C_mul, abs_mul]; push_cast; exact mul_le_mul_of_nonneg_left (h.le i) (abs_nonneg _)⟩

theorem mul (h : Bd P n c) (k : Bd Q m d) : Bd (P * Q) (n + m) (n * (c * d)) := by
  have e : ∀ i, (P * Q).coeff i = ∑ x ∈ range (i + 1), P.coeff x * Q.coeff (i - x) := fun i => by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · rw [e]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : n ≤ x
    · rw [h.deg x hx, zero_mul]
    · rw [k.deg (i - x) (by omega), mul_zero]
  · rw [e]
    calc _ ≤ ∑ x ∈ range (i + 1), |P.coeff x * Q.coeff (i - x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ range (i + 1), if x < n then ((c * d : ℕ) : ℤ) else 0 := by
          refine sum_le_sum fun x _ => ?_
          split_ifs with hx
          · rw [abs_mul]; push_cast
            exact mul_le_mul (h.le x) (k.le _) (abs_nonneg _) ((abs_nonneg _).trans (h.le x))
          · rw [h.deg x (by omega), zero_mul, abs_zero]
      _ = ∑ x ∈ (range (i + 1)).filter (· < n), ((c * d : ℕ) : ℤ) := (sum_filter _ _).symm
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have : #((range (i + 1)).filter (· < n)) ≤ n := by
            refine (card_le_card (t := range n) fun x hx => ?_).trans (by simp)
            simpa using (mem_filter.1 hx).2
          push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)

theorem deriv (h : Bd P (n + 1) c) : Bd (derivative P) n (n * c) :=
  ⟨fun i hi => by rw [coeff_derivative, h.deg _ (by omega), zero_mul], fun i => by
    rw [coeff_derivative]
    by_cases hi : n ≤ i
    · rw [h.deg _ (by omega), zero_mul, abs_zero]; positivity
    · rw [abs_mul, mul_comm]; push_cast
      refine mul_le_mul ?_ (h.le _) (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : i + 1 ≤ n)⟩

theorem eval_eq (h : Bd P n c) (B : ℤ) : P.eval B = ∑ i ∈ range n, P.coeff i * B ^ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : P = 0 := by ext i; simpa using h.deg i (Nat.zero_le _)
    simp [this]
  · refine eval_eq_sum_range' ?_ B
    by_contra hc
    have hP : P ≠ 0 := by rintro rfl; simp at hc; omega
    exact hP (leadingCoeff_eq_zero.1 (h.deg _ (by omega)))

theorem rl_le (h : Bd P n c) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |rl t P| ≤ ((∑ i ∈ range n, |P.coeff i| : ℤ) : ℝ) := by
  have e : rl t P = ∑ i ∈ range n, (P.coeff i : ℝ) * t ^ i := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : P = 0 := by ext i; simpa using h.deg i (Nat.zero_le _)
      simp [this]
    · rw [rl_eq, eval_eq_sum_range' (n := n)]
      · simp
      · by_contra hc
        have h1 : n ≤ P.natDegree := (not_lt.1 hc).trans natDegree_map_le
        have hP : P ≠ 0 := by rintro rfl; simp at h1; omega
        exact hP (leadingCoeff_eq_zero.1 (h.deg _ h1))
  rw [e]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)

end Bd

theorem absLe_poly {W n c S : ℕ} {P : ℤ[X]} {E : ℤ} (hW : 12 ≤ W) (hn : n < 2 ^ 12) (h : Bd P n c)
    (hc : c < 2 ^ (W - 2)) (hE : E = P.eval ((2 ^ W : ℕ) : ℤ)) (hk : absLe W n E S = true) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : |rl t P| ≤ S := by
  refine (h.rl_le ht).trans ?_
  exact_mod_cast absLe_sound hW hn (fun p _ => (h.le p).trans_lt (by exact_mod_cast hc))
    (by rw [hE, h.eval_eq]; push_cast; rfl) hk

/-! ## Lists of coefficients -/

theorem pol_eval_hor (B o : ℕ) : ∀ l : List ℕ,
    (pol (cof o l)).eval (B : ℤ) = (hor B l : ℤ) - hor B (List.replicate l.length o)
  | [] => by simp [pol, cof, hor]
  | a :: l => by
    simp only [cof, pol, eval_add, eval_mul, eval_C, eval_X, pol_eval_hor B o l, List.length_cons,
      List.replicate_succ, hor, subNatNat_eq]
    push_cast; ring

theorem pol_eval {B o n : ℕ} {l : List ℕ} (hl : l.length = n) : (pol (cof o l)).eval (B : ℤ) = val B o n l := by
  rw [pol_eval_hor, val, subNatNat_eq, hl]

theorem der_hor (B o : ℕ) : ∀ (l : List ℕ) (i : ℕ), i * (pol (cof o l)).eval (B : ℤ) +
    B * (derivative (pol (cof o l))).eval (B : ℤ) =
      (hor B (der i l) : ℤ) - hor B (der i (List.replicate l.length o))
  | [], i => by simp [pol, cof, hor, der]
  | a :: l, i => by
    have := der_hor B o l (i + 1)
    simp only [cof, pol, derivative_add, derivative_C, derivative_mul, derivative_X, eval_add, eval_mul,
      eval_C, eval_X, eval_one, eval_zero, List.length_cons, List.replicate_succ, der, hor, subNatNat_eq]
    push_cast at this ⊢
    linear_combination (B : ℤ) * this

theorem pol_deriv {B o n : ℕ} {l : List ℕ} (hl : l.length = n) :
    (derivative (pol (cof o l))).eval (B : ℤ) = dval B o n l := by
  subst hl
  cases l with
  | nil => simp [pol, cof, dval, der, hor, subNatNat_eq]
  | cons a l =>
    have := der_hor B o l 1
    simp only [dval, subNatNat_eq, List.tail_cons, List.length_cons, List.replicate_succ, ← this]
    simp [cof, pol]

theorem pol_bd {o b : ℕ} (ho : 2 * o = b) : ∀ {l : List ℕ}, (∀ a ∈ l, a < b) → Bd (pol (cof o l)) l.length o
  | [], _ => ⟨fun i _ => by simp [cof, pol], fun i => by simp [cof, pol]⟩
  | a :: l, h => by
    have ih := pol_bd ho fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by simp at hi; omega⟩
      simp only [cof, pol, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
      exact ih.deg i (by simpa using hi)
    · cases i with
      | zero => simp only [cof, pol, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero,
                  subNatNat_eq]
                exact abs_le.2 ⟨by omega, by omega⟩
      | succ i => simp only [cof, pol, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]; exact ih.le i

theorem cof_length (o : ℕ) : ∀ l, (cof o l).length = l.length
  | [] => rfl
  | a :: l => by rw [cof, List.length_cons, List.length_cons, cof_length]

theorem pol_abs {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ l, |rl t (pol l)| ≤ sumAbs l
  | [] => by simp [pol, sumAbs]
  | a :: l => by
    have ih := pol_abs ht l
    simp only [pol, sumAbs, map_add, map_mul, rl_C, rl_X]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add (by simp [Nat.cast_natAbs]) ?_)
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ih

/-- A parabola on `[0, 1]` lies between its three control values. -/
theorem parabola {a b c lo hi t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h1 : lo ≤ a) (h2 : a ≤ hi)
    (h3 : 2 * lo ≤ 2 * a + b) (h4 : 2 * a + b ≤ 2 * hi) (h5 : lo ≤ a + b + c) (h6 : a + b + c ≤ hi) :
    lo ≤ a + t * (b + t * c) ∧ a + t * (b + t * c) ≤ hi := by
  have t0 := ht.1; have t1 : 0 ≤ 1 - t := by linarith [ht.2]
  have e1 := mul_nonneg t1 t1; have e2 := mul_nonneg t0 t1; have e3 := mul_nonneg t0 t0
  constructor
  · linarith [mul_nonneg e1 (sub_nonneg.2 h1), mul_nonneg e2 (sub_nonneg.2 h3), mul_nonneg e3 (sub_nonneg.2 h5)]
  · linarith [mul_nonneg e1 (sub_nonneg.2 h2), mul_nonneg e2 (sub_nonneg.2 h4), mul_nonneg e3 (sub_nonneg.2 h6)]

theorem quadIn_sound {lo hi : ℤ} {l : List ℤ} (h : quadIn lo hi l = true) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lo ≤ rl t (pol l) ∧ rl t (pol l) ≤ hi := by
  match l, h with
  | a :: b :: c :: r, h =>
    simp only [quadIn, Bool.and_eq_true, Int.ble'_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hr := abs_le.1 (pol_abs ht r)
    have hs : ((Int.ofNat (sumAbs r) : ℤ) : ℝ) = (sumAbs r : ℝ) := by simp
    generalize Int.ofNat (sumAbs r) = s at *
    rify at h1 h2 h3 h4 h5 h6
    rw [← hs] at hr
    have := parabola (a := a) (b := b) (c := c) (lo := lo + s) (hi := hi - s) ht (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have t3 : |t * (t * (t * rl t (pol r)))| ≤ s := by
      have : 0 ≤ t * (t * t) := by have := ht.1; positivity
      have h1 : t * (t * t) ≤ 1 := by
        simpa [pow_succ, mul_assoc] using pow_le_one₀ (n := 3) ht.1 ht.2
      rw [show t * (t * (t * rl t (pol r))) = t * (t * t) * rl t (pol r) by ring, abs_mul, abs_of_nonneg this]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_le.2 hr)
    have := abs_le.1 t3
    simp only [pol, map_add, map_mul, rl_C, rl_X]
    constructor <;> linarith

theorem lc_pol (u v : ℤ) : ∀ {l l' : List ℤ}, l.length = l'.length →
    pol (lc u v l l') = C u * pol l + C v * pol l'
  | [], [], _ => by simp [lc, pol]
  | a :: l, b :: l', h => by
    simp only [lc, pol, lc_pol u v (l := l) (l' := l') (by simpa using h), map_add, map_mul]; ring

/-! ## Rows -/

theorem sum_blocks (m : ℕ) (f : ℕ → ℤ) : ∀ n, ∑ r ∈ range (m * n), f r = ∑ i ∈ range n, ∑ p ∈ range m, f (m * i + p)
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, sum_range_add, sum_blocks m f n, sum_range_succ]

/-- The same as `absLe_poly` for `m` polynomials that are packed into one number. -/
theorem absOk_rows {W m n c : ℕ} {P : ℕ → ℤ[X]} {E : ℤ} (hW : 12 ≤ W) (hn : m * n < 2 ^ 12)
    (h : ∀ p < m, Bd (P p) n c) (hc : c < 2 ^ (W - 2))
    (hE : E = ∑ p ∈ range m, (P p).eval ((2 ^ (W * m) : ℕ) : ℤ) * (2 ^ W) ^ p) (hk : absOk W (m * n) E = true) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∑ p ∈ range m, |rl t (P p)| ≤ absSum W (m * n) E := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have key := absOk_sound (e := fun r => (P (r % m)).coeff (r / m)) hW hn
    (fun r _ => ((h _ (Nat.mod_lt _ hm)).le _).trans_lt (by exact_mod_cast hc)) (by
      rw [hE, sum_blocks, sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp := mem_range.1 hp
      rw [(h p hp).eval_eq, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.mul_add_div hm, Nat.div_eq_of_lt hp]
      push_cast; rw [pow_add, pow_mul (2 : ℤ) W m, pow_mul ((2 : ℤ) ^ W) m i]; ring_nf) hk
  rw [sum_blocks, sum_comm] at key
  calc _ ≤ ∑ p ∈ range m, ((∑ i ∈ range n, |(P p).coeff i| : ℤ) : ℝ) :=
        sum_le_sum fun p hp => (h p (mem_range.1 hp)).rl_le ht
    _ = ((∑ p ∈ range m, ∑ i ∈ range n, |(P ((m * i + p) % m)).coeff ((m * i + p) / m)| : ℤ) : ℝ) := by
        push_cast
        refine sum_congr rfl fun p hp => sum_congr rfl fun i _ => ?_
        have hp := mem_range.1 hp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.mul_add_div hm, Nat.div_eq_of_lt hp, add_zero]
    _ ≤ _ := by exact_mod_cast key

end SIRS.Unified.Unordered.Counterexample.Cert
