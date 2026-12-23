module

public import SIRS.Unordered.Counterexample.CertificateData.Check
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

/-!
# Long numbers as lists of signed digits

`absLe W n E S` is a statement about one integer `E`. If `E = ∑ e p * (2 ^ W) ^ p` with small `e p`, it bounds
the sum of the `|e p|` by `S` (`absLe_sound`).
-/

@[expose] public section

open Finset

namespace SIRS.Unified.Unordered.Counterexample.Cert

theorem digits_unique {B : ℕ} : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i < B) → (∀ i < n, g i < B) →
    ∑ i ∈ range n, f i * B ^ i = ∑ i ∈ range n, g i * B ^ i → ∀ i < n, f i = g i := by
  intro n
  induction n with
  | zero => intro f g _ _ _ i hi; omega
  | succ n ih =>
    intro f g hf hg h
    have hB : 0 < B := (Nat.zero_le _).trans_lt (hf 0 n.succ_pos)
    have e : ∀ f : ℕ → ℕ, ∑ i ∈ range (n + 1), f i * B ^ i = f 0 + B * ∑ i ∈ range n, f (i + 1) * B ^ i :=
      fun f => by
        rw [sum_range_succ', mul_sum, add_comm]
        simp only [pow_zero, mul_one, pow_succ]
        congr 1; exact sum_congr rfl fun i _ => by ring
    rw [e, e] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 n.succ_pos),
        Nat.mod_eq_of_lt (hg 0 n.succ_pos)] using this
    have h1 := ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) (fun i hi => hf _ (by omega))
      (fun i hi => hg _ (by omega)) (Nat.eq_of_mul_eq_mul_left hB (by omega))
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact h1 i (by omega)

/-- Digits of a number below `B ^ n`. -/
theorem sum_digits (B : ℕ) : ∀ n X : ℕ, X < B ^ n → ∑ i ∈ range n, (X / B ^ i % B) * B ^ i = X := by
  intro n
  induction n with
  | zero => intro X hX; simp at hX; simp [hX]
  | succ n ih =>
    intro X hX
    have h := ih (X / B) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
    rw [sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have : ∑ i ∈ range n, (X / B ^ (i + 1) % B) * B ^ (i + 1) = B * (X / B) := by
      conv_rhs => rw [← h, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ']; ring
    rw [this]; exact Nat.div_add_mod X B

theorem hor_replicate (B a n : ℕ) : hor B (List.replicate n a) = ∑ i ∈ range n, a * B ^ i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, hor, ih, sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
    congr 1; exact sum_congr rfl fun i _ => by ring

theorem rep_eq (W n : ℕ) : rep W n = ∑ i ∈ range n, (2 ^ W) ^ i := by simp [rep, hor_replicate]

theorem rep_succ (W n : ℕ) : rep W (n + 1) = 1 + 2 ^ W * rep W n := rfl

/-- What `digOk` says. -/
theorem digOk_sound {W q : ℕ} (hq : q ≤ W) : ∀ {n N : ℕ}, digOk W q n N = true →
    N < (2 ^ W) ^ n ∧ ∀ i < n, N / (2 ^ W) ^ i % 2 ^ W < 2 ^ q := by
  have hp : (2 : ℕ) ^ q ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hq
  have hp0 : (0 : ℕ) < 2 ^ q := by positivity
  intro n
  induction n with
  | zero =>
    intro N h
    have h := Nat.eq_of_beq_eq_true h
    have : N = 0 := by rw [← h]; simp [rep, hor]
    exact ⟨by simp [this], by omega⟩
  | succ n ih =>
    intro N h
    have h := Nat.eq_of_beq_eq_true h
    change N &&& ((2 ^ q - 1) * rep W (n + 1)) = N at h
    have hs : 2 ^ q - 1 < 2 ^ W := by omega
    have hm : (2 ^ q - 1) * rep W (n + 1) = 2 ^ q - 1 + 2 ^ W * ((2 ^ q - 1) * rep W n) := by
      rw [rep_succ]; ring
    have h1 : N % 2 ^ W &&& (2 ^ q - 1) = N % 2 ^ W := by
      conv_rhs => rw [← h, Nat.and_mod_two_pow, hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have h2 : N / 2 ^ W &&& ((2 ^ q - 1) * rep W n) = N / 2 ^ W := by
      conv_rhs => rw [← h, Nat.and_div_two_pow, hm, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hs, zero_add]
    obtain ⟨i1, i2⟩ := ih (N := N / 2 ^ W) (by
      change Nat.beq (N / 2 ^ W &&& ((2 ^ q - 1) * rep W n)) _ = true
      rw [h2]; exact Nat.beq_refl _)
    refine ⟨by rw [pow_succ]; exact (Nat.div_lt_iff_lt_mul (by positivity)).1 i1, fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, ← h1, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ hp0
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact i2 i (by omega)

theorem subNatNat_eq (a b : ℕ) : Int.subNatNat a b = (a : ℤ) - b := Int.subNatNat_eq_coe

variable {W n : ℕ} {E : ℤ} {e : ℕ → ℤ}

/-- If two numbers with small digits add up to a known one, so do the digits. -/
theorem digit_add {W q : ℕ} (hq : q < W) {n N K : ℕ} {f : ℕ → ℕ} (hN : digOk W q n N = true)
    (hK : digOk W q n K = true) (hf : ∀ i < n, f i < 2 ^ W)
    (h : N + K = ∑ i ∈ range n, f i * (2 ^ W) ^ i) (i : ℕ) (hi : i < n) :
    N / (2 ^ W) ^ i % 2 ^ W + K / (2 ^ W) ^ i % 2 ^ W = f i := by
  obtain ⟨n1, n2⟩ := digOk_sound hq.le hN
  obtain ⟨k1, k2⟩ := digOk_sound hq.le hK
  have hp : 2 * 2 ^ q ≤ 2 ^ W := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hq
  refine digits_unique (n := n) (f := fun i => N / (2 ^ W) ^ i % 2 ^ W + K / (2 ^ W) ^ i % 2 ^ W)
    (fun i hi => by have := n2 i hi; have := k2 i hi; omega) hf ?_ i hi
  simp only [add_mul, sum_add_distrib]
  rw [sum_digits _ _ _ n1, sum_digits _ _ _ k1, h]

/-- `E` plus its offset, digit by digit. -/
theorem shifted (he : ∀ p < n, |e p| < 2 ^ (W - 2)) (hE : E = ∑ p ∈ range n, e p * (2 ^ W) ^ p) :
    Int.toNat (Int.add E (Int.ofNat (2 ^ (W - 2) * rep W n))) =
      ∑ p ∈ range n, (e p + 2 ^ (W - 2)).toNat * (2 ^ W) ^ p := by
  have h : E + ((2 ^ (W - 2) * rep W n : ℕ) : ℤ) =
      ((∑ p ∈ range n, (e p + 2 ^ (W - 2)).toNat * (2 ^ W) ^ p : ℕ) : ℤ) := by
    rw [hE, rep_eq]; push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have := (abs_lt.1 (he p (mem_range.1 hp))).1
    rw [Int.toNat_of_nonneg (by linarith)]; ring
  exact (congrArg Int.toNat h).trans (Int.toNat_natCast _)

theorem modEq_sum {k : ℕ} {f g : ℕ → ℕ} (n : ℕ) (h : ∀ p, f p ≡ g p [MOD k]) :
    ∑ p ∈ range n, f p ≡ ∑ p ∈ range n, g p [MOD k] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, sum_range_succ]; exact ih.add (h n)

theorem absOk_sound (hW : 12 ≤ W) (hn : n < 2 ^ 12) (he : ∀ p < n, |e p| < 2 ^ (W - 2))
    (hE : E = ∑ p ∈ range n, e p * (2 ^ W) ^ p) (h : absOk W n E = true) :
    ∑ p ∈ range n, |e p| ≤ absSum W n E := by
  simp only [absOk, Bool.and_eq_true, Nat.ble_eq] at h
  rw [shifted he hE] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [absSum]
  generalize absDig W n E = m at *
  have p1 : (2 : ℕ) ^ W = 4 * 2 ^ (W - 2) := by
    rw [show W = W - 2 + 2 by omega, pow_add]; simp; ring
  have p2 : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [show W = W - 1 + 1 by omega, pow_succ]; simp; ring
  have p3 : (2 : ℕ) ^ W = 2 ^ 12 * 2 ^ (W - 12) := by rw [← pow_add]; congr 1; omega
  obtain ⟨m1, m2⟩ := digOk_sound (by omega) h1
  obtain ⟨a1, a2⟩ := digOk_sound (by omega) h3
  obtain ⟨b1, b2⟩ := digOk_sound (by omega) h5
  have he' : ∀ p < n, ((e p + 2 ^ (W - 2)).toNat : ℤ) = e p + 2 ^ (W - 2) := fun p hp =>
    Int.toNat_of_nonneg (by linarith [(abs_lt.1 (he p hp)).1])
  have he2 : ∀ p < n, (e p + 2 ^ (W - 2)).toNat < 2 ^ (W - 1) := fun p hp => by
    zify; rw [he' p hp]
    have : ((2 : ℤ) ^ (W - 1)) = 2 * 2 ^ (W - 2) := by zify at p1 p2; linarith
    linarith [(abs_lt.1 (he p hp)).2]
  have ho : 2 ^ (W - 2) * rep W n = ∑ p ∈ range n, 2 ^ (W - 2) * (2 ^ W) ^ p := by rw [rep_eq, mul_sum]
  set y := ∑ p ∈ range n, (e p + 2 ^ (W - 2)).toNat * (2 ^ W) ^ p with hy
  have hm := sum_digits (2 ^ W) n m m1
  -- digits of `m` are at least `|e p|`
  have key : ∀ p < n, |e p| ≤ ((m / (2 ^ W) ^ p % 2 ^ W : ℕ) : ℤ) := by
    intro p hp
    have c1 := digits_unique (B := 2 ^ W) (n := n)
      (f := fun p => (e p + 2 ^ (W - 2)).toNat + (m + 2 ^ (W - 2) * rep W n - y) / (2 ^ W) ^ p % 2 ^ W)
      (g := fun p => m / (2 ^ W) ^ p % 2 ^ W + 2 ^ (W - 2))
      (fun p hp => by have := he2 p hp; have := a2 p hp; omega)
      (fun p hp => by have := m2 p hp; omega)
      (by simp only [add_mul, sum_add_distrib]
          rw [sum_digits _ _ _ a1, hm, ← ho, ← hy]; omega) p hp
    have c2 := digits_unique (B := 2 ^ W) (n := n)
      (f := fun p => 2 ^ (W - 2) + (m + y - 2 ^ (W - 2) * rep W n) / (2 ^ W) ^ p % 2 ^ W)
      (g := fun p => m / (2 ^ W) ^ p % 2 ^ W + (e p + 2 ^ (W - 2)).toNat)
      (fun p hp => by have := b2 p hp; omega)
      (fun p hp => by have := m2 p hp; have := he2 p hp; omega)
      (by simp only [add_mul, sum_add_distrib]
          rw [sum_digits _ _ _ b1, hm, ← ho, ← hy]; omega) p hp
    zify at c1 c2
    rw [he' p hp] at c1 c2
    have x1 : (0 : ℤ) ≤ ((m + 2 ^ (W - 2) * rep W n - y : ℕ) : ℤ) / (2 ^ W) ^ p % 2 ^ W := Int.emod_nonneg _ (by positivity)
    have x2 : (0 : ℤ) ≤ ((m + y - 2 ^ (W - 2) * rep W n : ℕ) : ℤ) / (2 ^ W) ^ p % 2 ^ W := Int.emod_nonneg _ (by positivity)
    push_cast at c1 c2 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the sum of the digits of `m` is `m` modulo `2 ^ W - 1`
  have hsum : ∑ p ∈ range n, m / (2 ^ W) ^ p % 2 ^ W < 2 ^ W - 1 := by
    have : ∑ p ∈ range n, m / (2 ^ W) ^ p % 2 ^ W ≤ n * (2 ^ (W - 12) - 1) := by
      refine (sum_le_card_nsmul _ _ (2 ^ (W - 12) - 1) fun p hp => ?_).trans (by simp)
      have := m2 p (mem_range.1 hp); omega
    have h1 : n * (2 ^ (W - 12) - 1) ≤ (2 ^ 12 - 1) * (2 ^ (W - 12) - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 0 < 2 ^ (W - 12) := by positivity
    refine this.trans_lt (h1.trans_lt ?_)
    rw [p3]; generalize 2 ^ (W - 12) = k at *; omega
  have hmod : m % (2 ^ W - 1) = ∑ p ∈ range n, m / (2 ^ W) ^ p % 2 ^ W := by
    have h1 : 2 ^ W ≡ 1 [MOD 2 ^ W - 1] := by
      have h0 : 0 < 2 ^ W := by positivity
      exact (Nat.modEq_iff_dvd' h0).2 dvd_rfl |>.symm
    have h2 : m ≡ ∑ p ∈ range n, m / (2 ^ W) ^ p % 2 ^ W [MOD 2 ^ W - 1] := by
      conv_lhs => rw [← hm]
      exact modEq_sum n fun p => by simpa using (Nat.ModEq.refl (m / (2 ^ W) ^ p % 2 ^ W)).mul (h1.pow p)
    rw [h2, Nat.mod_eq_of_lt hsum]
  rw [hmod, Nat.cast_sum]
  exact sum_le_sum fun p hp => key p (mem_range.1 hp)

theorem absLe_sound {S : ℕ} (hW : 12 ≤ W) (hn : n < 2 ^ 12) (he : ∀ p < n, |e p| < 2 ^ (W - 2))
    (hE : E = ∑ p ∈ range n, e p * (2 ^ W) ^ p) (h : absLe W n E S = true) : ∑ p ∈ range n, |e p| ≤ S := by
  simp only [absLe, Bool.and_eq_true, Nat.ble_eq] at h
  exact (absOk_sound hW hn he hE h.1).trans (by exact_mod_cast h.2)

/-! ## Lists -/

theorem dec_length (w : ℕ) : ∀ n N, (dec w n N).length = n
  | 0, _ => rfl
  | n + 1, N => by rw [dec, List.length_cons, dec_length]

theorem dec_lt (w : ℕ) : ∀ n N, ∀ a ∈ dec w n N, a < 2 ^ w
  | 0, _ => by simp [dec]
  | n + 1, N => by
    simp only [dec, List.mem_cons, forall_eq_or_imp]
    exact ⟨Nat.mod_lt _ (by positivity), dec_lt w n _⟩

variable {α β : Type}

theorem goPrev_sound {f : α → α → Bool} : ∀ {l : List α} {p : α}, goPrev f p l = true →
    ∀ (i : ℕ) (h : i < l.length), f (if _ : i = 0 then p else l[i - 1]'(by omega)) l[i] = true
  | [], _, _, i, h => by simp at h
  | a :: l, p, hp, i, h => by
    simp only [goPrev, Bool.and_eq_true] at hp
    cases i with
    | zero => simpa using hp.1
    | succ i =>
      have := goPrev_sound hp.2 i (by simpa using h)
      cases i with
      | zero => simpa using this
      | succ i => simpa using this

theorem lastD_eq (d : α) : ∀ (l : List α) (h : l ≠ []), lastD d l = l[l.length - 1]'(by
    have := List.length_pos_iff.2 h; omega)
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a :: b :: l, _ => by
    have := lastD_eq a (b :: l) (by simp)
    rw [lastD, this]; simp

/-- The cyclic form: every element and the preceding one, the last one precedes the first. -/
theorem cyc_sound {f : α → α → Bool} {l : List α} {d : α} (hl : l.length = 200) (h : goPrev f (lastD d l) l = true)
    (i j : ℕ) (hi : i < 200) (hj : j = if i = 0 then 199 else i - 1) :
    f (l[j]'(by split_ifs at hj <;> omega)) (l[i]'(by omega)) = true := by
  have := goPrev_sound h i (by omega)
  have hne : l ≠ [] := by rintro rfl; simp at hl
  subst hj
  split_ifs at this with h0
  · rw [lastD_eq d l hne] at this
    simpa [h0, hl] using this
  · simpa [h0] using this

theorem all2_sound {f : α → β → Bool} : ∀ {l : List α} {l' : List β}, all2 f l l' = true →
    l.length = l'.length ∧ ∀ (i : ℕ) (h : i < l.length) (h' : i < l'.length), f l[i] l'[i] = true
  | [], [], _ => ⟨rfl, by simp⟩
  | [], _ :: _, h => by simp [all2] at h
  | _ :: _, [], h => by simp [all2] at h
  | a :: l, b :: l', h => by
    simp only [all2, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := all2_sound h.2
    refine ⟨by simp [h1], fun i hi hi' => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => simpa using h2 i (by simpa using hi) (by simpa using hi')

end SIRS.Unified.Unordered.Counterexample.Cert
