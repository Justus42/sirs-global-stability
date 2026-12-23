import Mathlib

/-!
Feasibility probe, not part of the library. The check that `gen_matrix.py` lets the kernel evaluate is
sound: it bounds every entry of `s * 1 - A * D` for an integer matrix `A` stored as one natural number per
column (digits in base `2 ^ W`, shifted by `b`) and a sparse integer matrix `D`.
-/

open Finset

namespace Probe

/-- `∑ d * col k` over a sparse column. -/
def comb (col : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, d) :: r => d * col k + comb col r

def tot : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, d) :: r => d + tot r

/-- `∑ i < n, B ^ i` -/
def rep (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rep B n + B ^ n

def mask (W q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ W - 2 ^ q) + 2 ^ W * mask W q n

/-- The check for column `j`: `c.1` holds the positive, `c.2` the negative entries of column `j` of `D`. -/
def colOk (col : ℕ → ℕ) (W q n b β s j : ℕ) (c : List (ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  let l := comb col c.2 + (b * tot c.1 + β) * rep (2 ^ W) n + s * (2 ^ W) ^ j
  let r := comb col c.1 + (b * tot c.2) * rep (2 ^ W) n
  Nat.ble r l && Nat.beq ((l - r) &&& mask W q n) 0 && Nat.blt (l - r) ((2 ^ W) ^ n)

theorem rep_eq (B n : ℕ) : rep B n = ∑ i ∈ range n, B ^ i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep, ih, sum_range_succ]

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

theorem digit_lt_of_mask {W q : ℕ} (hq : q ≤ W) : ∀ {n X : ℕ}, X &&& mask W q n = 0 →
    ∀ i < n, X / (2 ^ W) ^ i % 2 ^ W < 2 ^ q := by
  intro n
  induction n with
  | zero => intro X _ i hi; omega
  | succ n ih =>
    intro X h
    have hs : 2 ^ W - 2 ^ q < 2 ^ W := Nat.sub_lt (by positivity) (by positivity)
    have hm : mask W q (n + 1) % 2 ^ W = 2 ^ W - 2 ^ q := by
      rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have hd : mask W q (n + 1) / 2 ^ W = mask W q n := by
      rw [mask, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add]
    have h1 : X % 2 ^ W &&& (2 ^ W - 2 ^ q) = 0 := by
      rw [← hm, ← Nat.and_mod_two_pow, h, Nat.zero_mod]
    have h2 : X / 2 ^ W &&& mask W q n = 0 := by
      rw [← hd, ← Nat.and_div_two_pow, h, Nat.zero_div]
    intro i hi
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one]
      have h3 : 2 ^ W - 2 ^ q = 2 ^ q * (2 ^ (W - q) - 1) := by
        rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hq, mul_one]
      have h4 := congrArg (· / 2 ^ q) h1
      simp only [Nat.and_div_two_pow, h3, Nat.zero_div,
        Nat.mul_div_cancel_left _ (show 0 < 2 ^ q by positivity), Nat.and_two_pow_sub_one_eq_mod] at h4
      have h5 : X % 2 ^ W / 2 ^ q < 2 ^ (W - q) :=
        Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hq]; exact Nat.mod_lt _ (by positivity))
      rw [Nat.mod_eq_of_lt h5] at h4
      exact (Nat.div_eq_zero_iff.1 h4).resolve_left (by positivity)
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih h2 i (by omega)

variable {W n : ℕ} {a : ℕ → ℕ → ℕ} {col : ℕ → ℕ}

/-- `∑ d * a k i` over a sparse column -/
def combD (a : ℕ → ℕ → ℕ) (i : ℕ) (c : List (ℕ × ℕ)) : ℕ := comb (fun k => a k i) c

theorem comb_eq (hcol : ∀ k, col k = ∑ i ∈ range n, a k i * (2 ^ W) ^ i) (c : List (ℕ × ℕ)) :
    comb col c = ∑ i ∈ range n, combD a i c * (2 ^ W) ^ i := by
  induction c with
  | nil => simp [comb, combD]
  | cons x c ih =>
    obtain ⟨k, d⟩ := x
    rw [comb, ih, hcol, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [combD, comb]; ring

/-- The entry `(i, j)` of `s * 1 - A * D`, where `A i k = a k i - b` and `c` lists column `j` of `D`. -/
def entry (a : ℕ → ℕ → ℕ) (b s i j : ℕ) (c : List (ℕ × ℕ) × List (ℕ × ℕ)) : ℤ :=
  (if i = j then (s : ℤ) else 0)
    - (((combD a i c.1 : ℤ) - b * tot c.1) - ((combD a i c.2 : ℤ) - b * tot c.2))

/-- **The check is sound.** With `A i k = a k i - b` and `D k j` the entries of `c`, the entry `(i, j)` of
`s * 1 - A * D` lies in `[-β, 2 ^ q - β)`. -/
theorem colOk_sound {q b β s j : ℕ} (hq : q ≤ W) (hj : j < n)
    (hcol : ∀ k, col k = ∑ i ∈ range n, a k i * (2 ^ W) ^ i) {c : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (hl : ∀ i < n, combD a i c.2 + (b * tot c.1 + β) + s < 2 ^ W)
    (hr : ∀ i < n, 2 ^ q + (combD a i c.1 + b * tot c.2) ≤ 2 ^ W)
    (h : colOk col W q n b β s j c = true) (i : ℕ) (hi : i < n) :
    -(β : ℤ) ≤ entry a b s i j c ∧ entry a b s i j c < 2 ^ q - β := by
  simp only [colOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  replace h2 := Nat.eq_of_beq_eq_true h2
  set l := comb col c.2 + (b * tot c.1 + β) * rep (2 ^ W) n + s * (2 ^ W) ^ j with hldef
  set r := comb col c.1 + (b * tot c.2) * rep (2 ^ W) n with hrdef
  have hx := digit_lt_of_mask hq h2
  have hl' : l = ∑ i ∈ range n, (combD a i c.2 + (b * tot c.1 + β) + if i = j then s else 0) * (2 ^ W) ^ i := by
    simp only [add_mul (_ + _), add_mul (combD _ _ _), sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq' (range n) j, ite_eq_left (mem_range.2 hj), ← mul_sum, ← rep_eq, ← comb_eq hcol]
  have hr' : l - r + r = ∑ i ∈ range n,
      ((l - r) / (2 ^ W) ^ i % 2 ^ W + (combD a i c.1 + b * tot c.2)) * (2 ^ W) ^ i := by
    simp only [add_mul, sum_add_distrib]
    rw [sum_digits _ _ _ h3, ← mul_sum, ← rep_eq, ← comb_eq hcol]
  have h4 := digits_unique (fun i hi => by have := hx i hi; have := hr i hi; omega)
    (fun i hi => by have := hl i hi; split_ifs <;> omega)
    (hr'.symm.trans ((Nat.sub_add_cancel h1).trans hl')) i hi
  have h5 := hx i hi
  generalize (l - r) / (2 ^ W) ^ i % 2 ^ W = x at h4 h5
  have h6 : (x : ℤ) < 2 ^ q := by exact_mod_cast h5
  rw [entry]
  split_ifs at h4 ⊢ <;> zify at h4 <;> constructor <;> linarith [Int.natCast_nonneg x]

end Probe

#print axioms Probe.colOk_sound
