module

public import SIRS.Unordered.Counterexample.CertificateData.Fields
public import SIRS.Unordered.Counterexample.CertificateData.MatrixCheck

/-!
# What the check of the inverse matrix says
-/

@[expose] public section

open Finset

namespace SIRS.Unified.Unordered.Counterexample.Cert

theorem mx_sound {W n c : ℕ} {E : ℤ} {e : ℕ → ℤ} (hW : 2 ≤ W) (hc : c < 2 ^ (W - 2))
    (he : ∀ p < n, |e p| < 2 ^ (W - 2)) (hE : E = ∑ p ∈ range n, e p * (2 ^ W) ^ p) (h : mxOk W n E c = true) :
    ∀ p < n, |e p| ≤ c := by
  simp only [mxOk, Bool.and_eq_true, Int.ble'_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have half : ∀ {F : ℤ} {f : ℕ → ℤ}, (∀ p < n, |f p| < 2 ^ (W - 2)) → F = ∑ p ∈ range n, f p * (2 ^ W) ^ p →
      0 ≤ F + Int.ofNat (c * rep W n) → digOk W (W - 2) n (Int.toNat (F + Int.ofNat (c * rep W n))) = true →
      ∀ p < n, -(c : ℤ) ≤ f p := by
    intro F f hf hF h0 hd p hp
    obtain ⟨d1, d2⟩ := digOk_sound (by omega) hd
    set N := Int.toNat (F + Int.ofNat (c * rep W n)) with hN
    have hs := sum_digits (2 ^ W) n N d1
    have hN' : (N : ℤ) = F + (c * rep W n : ℕ) := Int.toNat_of_nonneg h0
    have := signed_unique (e := f) (f := fun p => ((N / (2 ^ W) ^ p % 2 ^ W : ℕ) : ℤ) - c) hW hf (fun p hp => by
      have a := d2 p hp
      have a' : ((N / (2 ^ W) ^ p % 2 ^ W : ℕ) : ℤ) < 2 ^ (W - 2) := by exact_mod_cast a
      have c' : (c : ℤ) < 2 ^ (W - 2) := by exact_mod_cast hc
      have a0 : (0 : ℤ) ≤ ((N / (2 ^ W) ^ p % 2 ^ W : ℕ) : ℤ) := Int.natCast_nonneg _
      exact abs_lt.2 ⟨by linarith, by linarith [Int.natCast_nonneg c]⟩) (by
        rw [← hF]
        have hs' : ∑ p ∈ range n, ((N / (2 ^ W) ^ p % 2 ^ W : ℕ) : ℤ) * (2 ^ W) ^ p = N := by exact_mod_cast hs
        simp only [sub_mul, sum_sub_distrib]
        rw [hs', hN', rep_eq]; push_cast; rw [mul_sum]; ring) p hp
    rw [this]; linarith [Int.natCast_nonneg (N / (2 ^ W) ^ p % 2 ^ W)]
  intro p hp
  have a1 := half he hE h1 h2 p hp
  have a2 := half (F := -E) (f := fun p => -e p) (fun p hp => by rw [abs_neg]; exact he p hp)
    (by rw [hE, ← sum_neg_distrib]; exact sum_congr rfl fun p _ => by ring)
    (by rw [neg_add_eq_sub]; exact h3) (by rw [neg_add_eq_sub]; exact h4) p hp
  exact abs_le.2 ⟨a1, by linarith⟩

/-! ## Columns with 401 digits -/

/-- Digit `i` of a column of `A`. -/
def aD (N i : ℕ) : ℤ := ((N / (2 ^ 48) ^ i % 2 ^ 48 : ℕ) : ℤ) - 2 ^ 18

/-- `E` is the column with the digits `e`. -/
def Col (E : ℤ) (e : ℕ → ℤ) : Prop := E = ∑ i ∈ range 401, e i * (2 ^ 48) ^ i

namespace Col

variable {E F : ℤ} {e f : ℕ → ℤ}

theorem add (h : Col E e) (h' : Col F f) : Col (E + F) fun i => e i + f i := by
  rw [Col, h, h', ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem sub (h : Col E e) (h' : Col F f) : Col (E - F) fun i => e i - f i := by
  rw [Col, h, h', ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring

theorem mul_const (h : Col E e) (k : ℤ) : Col (E * k) fun i => e i * k := by
  rw [Col, h, sum_mul]; exact sum_congr rfl fun i _ => by ring

theorem const_mul (h : Col E e) (k : ℤ) : Col (k * E) fun i => k * e i := by
  rw [Col, h, mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem single (k : ℤ) {p : ℕ} (hp : p < 401) : Col (k * (2 ^ 48) ^ p) fun i => if i = p then k else 0 := by
  rw [Col, sum_eq_single p (fun i _ hi => by simp [hi]) (fun h => absurd (mem_range.2 hp) h)]; simp

theorem sum {n : ℕ} {E : ℕ → ℤ} {e : ℕ → ℕ → ℤ} (h : ∀ d < n, Col (E d) (e d)) :
    Col (∑ d ∈ range n, E d) fun i => ∑ d ∈ range n, e d i := by
  rw [Col, sum_congr rfl fun d hd => h d (mem_range.1 hd), sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_mul]

end Col

theorem digits_int (W n N : ℕ) (o : ℤ) (h : N < (2 ^ W) ^ n) :
    (N : ℤ) - o * (rep W n : ℕ) = ∑ i ∈ range n, (((N / (2 ^ W) ^ i % 2 ^ W : ℕ) : ℤ) - o) * (2 ^ W) ^ i := by
  have h1 : ∑ p ∈ range n, ((N / (2 ^ W) ^ p % 2 ^ W : ℕ) : ℤ) * (2 ^ W) ^ p = (N : ℤ) := by
    exact_mod_cast sum_digits (2 ^ W) n N h
  rw [← h1, rep_eq, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by push_cast; ring

theorem aI_col {N : ℕ} (h : digOk 48 19 401 N = true) : Col (aI N) (aD N) := by
  refine Eq.trans ?_ (digits_int 48 401 N (2 ^ 18) (digOk_sound (by norm_num) h).1)
  rw [aI, subNatNat_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]

theorem aD_le {N : ℕ} (h : digOk 48 19 401 N = true) {i : ℕ} (hi : i < 401) : |aD N i| ≤ 2 ^ 18 := by
  have := (digOk_sound (by norm_num) h).2 i hi
  unfold aD
  generalize N / (2 ^ 48) ^ i % 2 ^ 48 = d at *
  exact abs_le.2 ⟨by omega, by omega⟩

/-! ## Lists -/

def z₀ : MItem := ⟨0, 0, 0, 0⟩
def y₀ : WItem := ⟨0, 0, 0, 0⟩

theorem comb_eq : ∀ (n p : ℕ) (L : List MItem), n ≤ L.length → comb n p L = ∑ d ∈ range n,
    (aI (L.getD d z₀).a * vh (L.getD d z₀).u (2 * d + p) + aI (L.getD d z₀).b * vh (L.getD d z₀).v (2 * d + p))
  | 0, _, _, _ => by simp [comb]
  | n + 1, p, [], h => by simp at h
  | n + 1, p, x :: t, h => by
    rw [comb, comb_eq n (p + 2) t (by simpa using h), sum_range_succ', add_comm (∑ d ∈ range _, _)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, mul_zero, zero_add]
    simp only [show ∀ d, 2 * (d + 1) + p = 2 * d + (p + 2) from fun d => by ring]

theorem l1_eq : ∀ (n p : ℕ) (L : List MItem), n ≤ L.length → ((l1 n p L : ℕ) : ℤ) = ∑ d ∈ range n,
    (|vh (L.getD d z₀).u (2 * d + p)| + |vh (L.getD d z₀).v (2 * d + p)|)
  | 0, _, _, _ => by simp [l1]
  | n + 1, p, [], h => by simp at h
  | n + 1, p, x :: t, h => by
    rw [l1, Nat.cast_add, l1_eq n (p + 2) t (by simpa using h), sum_range_succ', add_comm (∑ d ∈ range _, _)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, mul_zero, zero_add, Nat.cast_add, Int.natCast_natAbs]
    simp only [show ∀ d, 2 * (d + 1) + p = 2 * d + (p + 2) from fun d => by ring]

/-- The speed as a signed number. -/
def wI (N : ℕ) : ℤ := Int.subNatNat N (2 ^ 23)

theorem combW_eq : ∀ (L : List MItem) (l : List WItem), L.length = l.length → combW L l = ∑ d ∈ range L.length,
    (aI (L.getD d z₀).a * wI (l.getD d y₀).w + aI (L.getD d z₀).b * wI (l.getD d y₀).w')
  | [], [], _ => by simp [combW]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: L, y :: l, h => by
    rw [combW, combW_eq L l (by simpa using h), List.length_cons, sum_range_succ', add_comm (∑ d ∈ range _, _)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, wI]

theorem l1W_eq : ∀ l : List WItem, ((l1W l : ℕ) : ℤ) = ∑ d ∈ range l.length,
    (|wI (l.getD d y₀).w| + |wI (l.getD d y₀).w'|)
  | [] => by simp [l1W]
  | y :: l => by
    rw [l1W, Nat.cast_add, l1W_eq l, List.length_cons, sum_range_succ', add_comm (∑ d ∈ range _, _)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, wI, Nat.cast_add, Int.natCast_natAbs]

theorem sumC_eq : ∀ l : List WItem, sumC l = ∑ d ∈ range l.length, ((l.getD d y₀).c + (l.getD d y₀).c')
  | [] => by simp [sumC]
  | y :: l => by
    rw [sumC, sumC_eq l, List.length_cons, sum_range_succ', add_comm (∑ d ∈ range _, _)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]

theorem cols_sound {e : ℕ} : ∀ {n l : ℕ} {L : List MItem}, colsOk e n l L = true → ∀ d < n,
    colOk e (l + d) (L.getD (d + 1) z₀) (L.drop d) = true
  | 0, _, _, _, d, hd => by omega
  | n + 1, _, [], h, _, _ => by simp [colsOk] at h
  | n + 1, _, [_], h, _, _ => by simp [colsOk] at h
  | n + 1, l, x :: y :: t, h, d, hd => by
    simp only [colsOk, Bool.and_eq_true] at h
    cases d with
    | zero => simpa using h.1
    | succ d =>
      have := cols_sound h.2 d (by omega)
      rw [show l + (d + 1) = l + 1 + d by ring]
      simpa using this

/-! ## One column of `1 - A M` -/

theorem band_le {n : ℕ} {f g x y : ℕ → ℤ} {S : ℤ} (hf : ∀ d < n, |f d| ≤ 2 ^ 18) (hg : ∀ d < n, |g d| ≤ 2 ^ 18)
    (h : ∑ d ∈ range n, (|x d| + |y d|) ≤ S) : |∑ d ∈ range n, (f d * x d + g d * y d)| ≤ 2 ^ 18 * S := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d hd => ?_).trans ((mul_sum _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left h (by norm_num))))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hf d (mem_range.1 hd)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hg d (mem_range.1 hd)) (abs_nonneg _))

theorem col_sound {n p c k : ℕ} {a b : ℕ → ℕ} {x y : ℕ → ℤ} {X e : ℕ} {ε : ℤ} (ha : ∀ d < n, digOk 48 19 401 (a d) = true)
    (hb : ∀ d < n, digOk 48 19 401 (b d) = true) (hX : digOk 48 19 401 X = true) (he : digOk 48 19 401 e = true)
    (hk : k ≤ 37) (hε : |ε| ≤ 2 ^ 24) (hp : p < 401) (hc : c < 2 ^ 46) (h1 : ∑ d ∈ range n, (|x d| + |y d|) ≤ 2 ^ 27) {s : ℤ}
    (hs : |s| ≤ 2 ^ 24)
    (h : mxOk 48 401 (2 ^ k * (2 ^ 48) ^ p - (∑ d ∈ range n, (aI (a d) * x d + aI (b d) * y d) - s * aI X + ε * aI e)) c = true) :
    ∀ i < 401, |(if i = p then 2 ^ k else 0) - (∑ d ∈ range n, (aD (a d) i * x d + aD (b d) i * y d) -
      s * aD X i + ε * aD e i)| ≤ c := by
  refine mx_sound (W := 48) (by norm_num) hc (fun i hi => ?_) (((Col.single _ hp).sub (((Col.sum fun d hd =>
    ((aI_col (ha d hd)).mul_const _).add ((aI_col (hb d hd)).mul_const _)).sub ((aI_col hX).const_mul _)).add
      ((aI_col he).const_mul _)))) h
  have b1 := abs_le.1 (band_le (fun d hd => aD_le (ha d hd) hi) (fun d hd => aD_le (hb d hd) hi) h1)
  have b2 := abs_le.1 ((abs_mul ε (aD e i)).trans_le (mul_le_mul hε (aD_le he hi) (abs_nonneg _) (by norm_num)))
  have b3 := abs_le.1 ((abs_mul s (aD X i)).trans_le (mul_le_mul hs (aD_le hX hi) (abs_nonneg _) (by norm_num)))
  have b4 : (0 : ℤ) ≤ (if i = p then 2 ^ k else 0) ∧ (if i = p then (2 : ℤ) ^ k else 0) ≤ 2 ^ 37 := by
    split_ifs
    · exact ⟨by positivity, pow_le_pow_right₀ (by norm_num) hk⟩
    · norm_num
  norm_num at b1 b2 b3 b4 ⊢
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end SIRS.Unified.Unordered.Counterexample.Cert
