module

public import SIRS.Unordered.Counterexample.CertificateData.Wave
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# What the checks of the derivative say

A row of the derivative is a list of `9` numbers (powers of `t`), each with `30` digits. `dgP u p` is the
polynomial in `t` that belongs to digit `p`.
-/

@[expose] public section

open Finset Polynomial

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-- Digit `p` of a row, without the offset. -/
def dg (N p : ℕ) : ℤ := if p < 30 then ((N / (2 ^ 104) ^ p % 2 ^ 104 : ℕ) : ℤ) - 2 ^ 38 else 0

noncomputable def dgP (u : List ℕ) (p : ℕ) : ℤ[X] := pol (u.map fun N => dg N p)

theorem dg_zero {N p : ℕ} (h : 30 ≤ p) : dg N p = 0 := ite_eq_right (by omega)

theorem dg_le {N : ℕ} (h : digOk 104 39 30 N = true) (p : ℕ) : |dg N p| ≤ (2 ^ 38 : ℕ) := by
  unfold dg
  split_ifs with hp
  · have := (digOk_sound (by norm_num) h).2 p hp
    generalize N / (2 ^ 104) ^ p % 2 ^ 104 = d at *
    exact abs_le.2 ⟨by push_cast at this ⊢; omega, by push_cast at this ⊢; omega⟩
  · norm_num

theorem dg_sum30 {N : ℕ} (h : digOk 104 39 30 N = true) :
    ∑ p ∈ range 30, dg N p * (2 ^ 104) ^ p = Int.subNatNat N O := by
  have h1 := sum_digits (2 ^ 104) 30 N (digOk_sound (by norm_num) h).1
  rw [subNatNat_eq, O, rep_eq]
  conv_rhs => rw [← h1]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [dg, ite_eq_left (mem_range.1 hp)]; push_cast; ring

theorem dg_sum {N : ℕ} (h : digOk 104 39 30 N = true) :
    ∑ p ∈ range 32, dg N p * (2 ^ 104) ^ p = Int.subNatNat N O := by
  rw [sum_range_succ, sum_range_succ, dg_sum30 h, dg_zero (by norm_num), dg_zero (by norm_num)]; simp

theorem pol_bd' {c : ℕ} : ∀ {l : List ℤ}, (∀ a ∈ l, |a| ≤ c) → Bd (pol l) l.length c
  | [], _ => ⟨fun i _ => by simp [pol], fun i => by simp [pol]⟩
  | a :: l, h => by
    have ih := pol_bd' fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by simp at hi; omega⟩
      simp only [pol, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
      exact ih.deg i (by simpa using hi)
    · cases i with
      | zero => simpa [pol] using h a List.mem_cons_self
      | succ i => simp only [pol, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]; exact ih.le i

theorem dgP_bd {u : List ℕ} (h : ∀ N ∈ u, digOk 104 39 30 N = true) (p : ℕ) : Bd (dgP u p) u.length (2 ^ 38) := by
  have := pol_bd' (c := 2 ^ 38) (l := u.map fun N => dg N p) (by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun N hN => dg_le (h N hN) p)
  rwa [List.length_map] at this

theorem dgP_zero (u : List ℕ) {p : ℕ} (hp : 30 ≤ p) : dgP u p = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have : dgP (a :: u) p = C (dg a p) + X * dgP u p := rfl
    rw [this, ih, dg_zero hp]; simp

/-- The packed polynomial is the sum of the digit polynomials. -/
theorem rows_poly : ∀ {u : List ℕ}, (∀ N ∈ u, digOk 104 39 30 N = true) →
    pol (cof O u) = ∑ p ∈ range 32, C ((2 ^ 104 : ℤ) ^ p) * dgP u p
  | [], _ => by simp [cof, pol, dgP]
  | a :: u, h => by
    have ih := rows_poly fun N hN => h N (List.mem_cons_of_mem _ hN)
    have ha := dg_sum (h a List.mem_cons_self)
    have e : ∀ p, dgP (a :: u) p = C (dg a p) + X * dgP u p := fun _ => rfl
    simp only [cof, pol, e, ih, ← ha, mul_add, sum_add_distrib, map_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun p _ => by rw [← C_mul]; ring_nf
    · exact sum_congr rfl fun p _ => by ring

/-- Digits moved up by two places. -/
noncomputable def sh (F : ℕ → ℤ[X]) (p : ℕ) : ℤ[X] := if p < 2 then 0 else F (p - 2)

theorem sum_sh {F : ℕ → ℤ[X]} (h1 : F 30 = 0) (h2 : F 31 = 0) :
    ∑ p ∈ range 32, C ((2 ^ 104 : ℤ) ^ p) * sh F p = C (2 ^ 208) * ∑ p ∈ range 32, C ((2 ^ 104 : ℤ) ^ p) * F p := by
  rw [sum_range_succ', sum_range_succ', sum_range_succ (n := 31), sum_range_succ (n := 30), h1, h2]
  simp only [sh, mul_zero, add_zero, mul_sum]
  simp only [show ∀ k, ¬(k + 1 + 1 < 2) from fun k => by omega, ite_false, show (0 : ℕ) + 1 < 2 from by norm_num,
    show (0 : ℕ) < 2 from by norm_num, ite_true, mul_zero, add_zero]
  refine sum_congr rfl fun p _ => ?_
  rw [show p + 1 + 1 - 2 = p by omega, ← mul_assoc, ← C_mul]
  congr 2; rw [pow_succ, pow_succ, mul_assoc, mul_comm]; norm_num

theorem pack_eval {Q : ℤ[X]} {P : ℕ → ℤ[X]} (h : Q = ∑ p ∈ range 32, C ((2 ^ 104 : ℤ) ^ p) * P p) :
    Q.eval ((2 ^ (104 * 32) : ℕ) : ℤ) = ∑ p ∈ range 32, (P p).eval ((2 ^ (104 * 32) : ℕ) : ℤ) * (2 ^ 104) ^ p := by
  rw [h, eval_finsetSum]
  exact sum_congr rfl fun p _ => by rw [eval_mul, eval_C, mul_comm]

/-- Entry `p` of a row, and its derivative. -/
noncomputable def ent (u : List ℕ) (p : ℕ) (t : ℝ) : ℝ := rl t (dgP u p) / 2 ^ 36
noncomputable def ent' (u : List ℕ) (p : ℕ) (t : ℝ) : ℝ := rl t (derivative (dgP u p)) / 2 ^ 36

theorem ent_deriv (u : List ℕ) (p : ℕ) (t : ℝ) : HasDerivAt (ent u p) (ent' u p t) t :=
  HasDerivAt.div_const (hasDerivAt_rl (dgP u p) t) _

theorem ent_zero (u : List ℕ) {p : ℕ} (hp : 30 ≤ p) (t : ℝ) : ent u p t = 0 ∧ ent' u p t = 0 := by
  simp [ent, ent', dgP_zero u hp]

/-- The two rows of an item are lists of nine numbers with thirty digits. -/
structure VItem.Good (i : VItem) : Prop where
  (u_len : i.u.length = 9) (v_len : i.v.length = 9)
  (u_dig : ∀ N ∈ i.u, digOk 104 39 30 N = true) (v_dig : ∀ N ∈ i.v, digOk 104 39 30 N = true)
  (g_len : i.g.length = 9) (a_len : i.a.length = 9) (b_len : i.b.length = 3) (y_len : i.y.length = 6)
  (g_lt : ∀ a ∈ i.g, a < 2 ^ 36) (a_lt : ∀ a ∈ i.a, a < 2 ^ 36) (b_lt : ∀ a ∈ i.b, a < 2 ^ 36)
  (y_lt : ∀ a ∈ i.y, a < 2 ^ 36)

/-- The linearised equation, digit by digit. -/
theorem var_sound {p i : VItem} (hp : p.Good) (hi : i.Good) (h : varOk p i = true) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∑ k ∈ range 32, |ent' i.u k t + rl t (ph i.a) / 2 ^ 36 * ent i.u k t -
      rl t (ph p.g) / 2 ^ 36 * (if k < 2 then 0 else 20 * ent p.u (k - 2) t + ent p.v (k - 2) t)| ≤ 5 / 10 ^ 7) ∧
    (∑ k ∈ range 32, |ent' i.v k t + (rl t (ph i.b) / 2 ^ 36 * ent i.v k t + rl t (ph i.y) / 2 ^ 36 * ent i.u k t)|
      ≤ 5 / 10 ^ 7) := by
  have bg := hp.g_len ▸ pol_bd (o := 2 ^ 35) (by norm_num) hp.g_lt
  have ba := hi.a_len ▸ pol_bd (o := 2 ^ 35) (by norm_num) hi.a_lt
  have bb := hi.b_len ▸ pol_bd (o := 2 ^ 35) (by norm_num) hi.b_lt
  have by' := hi.y_len ▸ pol_bd (o := 2 ^ 35) (by norm_num) hi.y_lt
  have bu := fun k => hi.u_len ▸ dgP_bd hi.u_dig k
  have bv := fun k => hi.v_len ▸ dgP_bd hi.v_dig k
  have bup := fun k => hp.u_len ▸ dgP_bd hp.u_dig k
  have bvp := fun k => hp.v_len ▸ dgP_bd hp.v_dig k
  simp only [varOk, absLe, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only [rv, hw, ← pol_eval hi.u_len, ← pol_eval hi.v_len, ← pol_eval hp.u_len, ← pol_eval hp.v_len,
    ← pol_eval hp.g_len, ← pol_eval hi.a_len, ← pol_eval hi.b_len, ← pol_eval hi.y_len,
    ← pol_deriv hi.u_len, ← pol_deriv hi.v_len, rows_poly hi.u_dig, rows_poly hi.v_dig, rows_poly hp.u_dig,
    rows_poly hp.v_dig] at h1 h2 h3 h4
  have bsh : ∀ k, Bd (sh (fun k => C 20 * dgP p.u k + dgP p.v k) k) 9 (21 * 2 ^ 38) := fun k => by
    unfold sh; split_ifs
    · exact ⟨by simp, by simp⟩
    · exact (((bup _).smul 20).add (bvp _)).mono (by norm_num) (by norm_num)
  have k1 := absOk_rows (W := 104) (m := 32) (n := 18) (c := 2 ^ 100)
    (P := fun k => C (2 ^ 36) * derivative (dgP i.u k) + ph i.a * dgP i.u k -
      ph p.g * sh (fun k => C 20 * dgP p.u k + dgP p.v k) k)
    (by norm_num) (by norm_num) (fun k _ => ((((bu k).deriv.smul _).add (ba.mul (bu k))).sub (bg.mul (bsh k))).mono
      (by norm_num) (by norm_num)) (by norm_num) (by
        have e := sum_sh (F := fun k => C 20 * dgP p.u k + dgP p.v k)
          (by simp [dgP_zero]) (by simp [dgP_zero])
        refine Eq.trans ?_ (pack_eval (Q := C (2 ^ 36) * derivative (∑ k ∈ range 32, C ((2 ^ 104 : ℤ) ^ k) * dgP i.u k) +
          ph i.a * (∑ k ∈ range 32, C ((2 ^ 104 : ℤ) ^ k) * dgP i.u k) -
          C (2 ^ 208) * (ph p.g * (C 20 * (∑ k ∈ range 32, C ((2 ^ 104 : ℤ) ^ k) * dgP p.u k) +
            (∑ k ∈ range 32, C ((2 ^ 104 : ℤ) ^ k) * dgP p.v k)))) ?_)
        · simp only [eval_add, eval_sub, eval_mul, eval_C]
        · rw [mul_sum (a := C 20), ← sum_add_distrib, ← mul_assoc, mul_comm (C (2 ^ 208)), mul_assoc,
            show ∑ k ∈ range 32, (C 20 * (C ((2 ^ 104 : ℤ) ^ k) * dgP p.u k) + C ((2 ^ 104 : ℤ) ^ k) * dgP p.v k) =
              ∑ k ∈ range 32, C ((2 ^ 104 : ℤ) ^ k) * (C 20 * dgP p.u k + dgP p.v k) from
              sum_congr rfl fun k _ => by ring, ← e]
          simp only [derivative_sum, derivative_C_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by ring) h1 ht
  have k2 := absOk_rows (W := 104) (m := 32) (n := 18) (c := 2 ^ 100)
    (P := fun k => C (2 ^ 36) * derivative (dgP i.v k) + (ph i.b * dgP i.v k + ph i.y * dgP i.u k))
    (by norm_num) (by norm_num) (fun k _ => (((bv k).deriv.smul _).add ((bb.mul (bv k)).add (by'.mul (bu k)))).mono
      (by norm_num) (by norm_num)) (by norm_num) (by
        refine Eq.trans ?_ (pack_eval (Q := C (2 ^ 36) * derivative (∑ k ∈ range 32, C ((2 ^ 104 : ℤ) ^ k) * dgP i.v k) +
          (ph i.b * (∑ k ∈ range 32, C ((2 ^ 104 : ℤ) ^ k) * dgP i.v k) +
            ph i.y * (∑ k ∈ range 32, C ((2 ^ 104 : ℤ) ^ k) * dgP i.u k))) ?_)
        · simp only [eval_add, eval_mul, eval_C]
        · simp only [derivative_sum, derivative_C_mul, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring) h3 ht
  have hS : ((2 ^ 72 / (2 * 10 ^ 6) : ℕ) : ℝ) / 2 ^ 72 ≤ 5 / 10 ^ 7 := by norm_num
  have hp72 : (0 : ℝ) < 2 ^ 72 := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right (k1.trans (Nat.cast_le.2 h2)) hp72.le).trans hS)
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [← abs_of_pos hp72, ← abs_div]
    congr 1
    simp only [ent, ent', sh]
    split_ifs <;> simp only [map_sub, map_add, map_mul, rl_C, map_zero] <;> push_cast <;> ring
  · refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right (k2.trans (Nat.cast_le.2 h4)) hp72.le).trans hS)
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [← abs_of_pos hp72, ← abs_div]
    congr 1
    simp only [ent, ent', map_add, map_mul, rl_C]
    push_cast; ring

/-- Two numbers with small signed digits are equal only if the digits are. -/
theorem signed_unique {W n : ℕ} {e f : ℕ → ℤ} (hW : 2 ≤ W) (he : ∀ p < n, |e p| < 2 ^ (W - 2))
    (hf : ∀ p < n, |f p| < 2 ^ (W - 2))
    (h : ∑ p ∈ range n, e p * (2 ^ W) ^ p = ∑ p ∈ range n, f p * (2 ^ W) ^ p) : ∀ p < n, e p = f p := by
  have h2 := (shifted he rfl).symm.trans ((congrArg (fun E : ℤ => Int.toNat (Int.add E (Int.ofNat (2 ^ (W - 2) * rep W n)))) h).trans
    (shifted hf rfl))
  have p1 : (2 : ℤ) ^ W = 4 * 2 ^ (W - 2) := by
    rw [show W = W - 2 + 2 by omega, pow_add]; simp; ring
  have b : ∀ g : ℤ, |g| < 2 ^ (W - 2) → (g + 2 ^ (W - 2)).toNat < 2 ^ W := fun g hg => by
    have := abs_lt.1 hg
    zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith
  intro p hp
  have := digits_unique (fun p hp => b _ (he p hp)) (fun p hp => b _ (hf p hp)) h2 p hp
  have h3 := abs_lt.1 (he p hp); have h4 := abs_lt.1 (hf p hp)
  zify at this
  rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)] at this
  linarith

theorem cof_eval (u : List ℕ) (hu : u.length = 6) : val B₂ O 6 u = (pol (cof O u)).eval (B₂ : ℤ) := (pol_eval hu).symm

/-- Row sums. -/
theorem row_sound {u : List ℕ} (hu : u.length = 9) (h : rowOk u = true) :
    (∀ N ∈ u, digOk 104 39 30 N = true) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ k ∈ range 32, |ent u k t| ≤ 26 / 10 := by
  match u, hu, h with
  | a :: b :: c :: r, hu, h =>
    simp only [rowOk, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hd, h0, h1, l1, h2, l2, h3, l3⟩ := h
    have hd' : ∀ N ∈ a :: b :: c :: r, digOk 104 39 30 N = true := List.all_eq_true.1 hd
    refine ⟨hd', fun t ht => ?_⟩
    have hr : r.length = 6 := by simpa using hu
    have hrd : ∀ N ∈ r, digOk 104 39 30 N = true := fun N hN => hd' N (by simp [hN])
    have da := hd' a (by simp); have db := hd' b (by simp); have dc := hd' c (by simp)
    have k0 := absOk_rows (W := 104) (m := 32) (n := 6) (c := 2 ^ 38) (P := dgP r)
      (by norm_num) (by norm_num) (fun k _ => hr ▸ dgP_bd hrd k) (by norm_num) (by
        rw [cof_eval r hr, rows_poly hrd]
        exact pack_eval rfl) h0 ht
    have k1 := absOk_sound (e := dg a) (by norm_num) (by norm_num)
      (fun p _ => (dg_le da p).trans_lt (by norm_num)) (dg_sum30 da).symm h1
    have k2 := absOk_sound (e := fun p => 2 * dg a p + dg b p) (by norm_num) (by norm_num)
      (fun p _ => by
        have x1 := abs_le.1 (dg_le da p); have x2 := abs_le.1 (dg_le db p)
        push_cast at x1 x2
        have hb : (5 : ℤ) * 2 ^ 38 ≤ 2 ^ (104 - 2) := by norm_num
        exact abs_lt.2 ⟨by linarith, by linarith⟩) (by
        rw [← dg_sum30 da, ← dg_sum30 db, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun p _ => by ring) h2
    have k3 := absOk_sound (e := fun p => dg a p + dg b p + dg c p) (by norm_num) (by norm_num)
      (fun p _ => by
        have x1 := abs_le.1 (dg_le da p); have x2 := abs_le.1 (dg_le db p); have x3 := abs_le.1 (dg_le dc p)
        push_cast at x1 x2 x3
        have hb : (5 : ℤ) * 2 ^ 38 ≤ 2 ^ (104 - 2) := by norm_num
        exact abs_lt.2 ⟨by linarith, by linarith⟩) (by
        rw [← dg_sum30 da, ← dg_sum30 db, ← dg_sum30 dc, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun p _ => by ring) h3
    generalize absSum 104 192 (val B₂ O 6 r) = s at *
    generalize absSum 104 30 (Int.subNatNat a O) = s1 at *
    generalize absSum 104 30 (2 * Int.subNatNat a O + Int.subNatNat b O) = s2 at *
    generalize absSum 104 30 (Int.subNatNat a O + Int.subNatNat b O + Int.subNatNat c O) = s3 at *
    have t0 := ht.1; have t1 : 0 ≤ 1 - t := by linarith [ht.2]
    have e1 := mul_nonneg t1 t1; have e2 := mul_nonneg t0 t1; have e3 := mul_nonneg t0 t0
    have k1 : ∑ p ∈ range 30, |(dg a p : ℝ)| ≤ s1 := by exact_mod_cast k1
    have k2 : ∑ p ∈ range 30, |2 * (dg a p : ℝ) + dg b p| ≤ s2 := by exact_mod_cast k2
    have k3 : ∑ p ∈ range 30, |(dg a p : ℝ) + dg b p + dg c p| ≤ s3 := by exact_mod_cast k3
    have l1 : (s1 : ℝ) + s ≤ 178670639513 := by norm_num at l1; exact_mod_cast l1
    have l2 : (s2 : ℝ) + 2 * s ≤ 2 * 178670639513 := by norm_num at l2; exact_mod_cast l2
    have l3 : (s3 : ℝ) + s ≤ 178670639513 := by norm_num at l3; exact_mod_cast l3
    have ec : ∀ p, rl t (dgP (a :: b :: c :: r) p) = (1 - t) * (1 - t) * dg a p +
        t * (1 - t) * (2 * (dg a p : ℝ) + dg b p) + t * t * ((dg a p : ℝ) + dg b p + dg c p) +
        t * (t * t) * rl t (dgP r p) := fun p => by
      simp only [dgP, List.map_cons, pol, map_add, map_mul, rl_C, rl_X]; ring
    have main : ∑ p ∈ range 32, |rl t (dgP (a :: b :: c :: r) p)| ≤ 178670639513 := by
      have s0 : (0 : ℝ) ≤ s := by positivity
      have hc : t * (t * t) ≤ 1 := by simpa [pow_succ, mul_assoc] using pow_le_one₀ (n := 3) ht.1 ht.2
      calc _ ≤ ∑ p ∈ range 32, ((1 - t) * (1 - t) * |(dg a p : ℝ)| + t * (1 - t) * |2 * (dg a p : ℝ) + dg b p| +
              t * t * |(dg a p : ℝ) + dg b p + dg c p| + |rl t (dgP r p)|) := by
            refine sum_le_sum fun p _ => ?_
            rw [ec]
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_three _ _ _).trans (le_of_eq ?_)) ?_)
            · rw [abs_mul, abs_mul (t * (1 - t)), abs_mul (t * t), abs_of_nonneg e1, abs_of_nonneg e2, abs_of_nonneg e3]
            · rw [abs_mul, abs_of_nonneg (mul_nonneg t0 e3)]
              exact mul_le_of_le_one_left (abs_nonneg _) hc
        _ = (1 - t) * (1 - t) * ∑ p ∈ range 30, |(dg a p : ℝ)| + t * (1 - t) * ∑ p ∈ range 30, |2 * (dg a p : ℝ) + dg b p| +
              t * t * ∑ p ∈ range 30, |(dg a p : ℝ) + dg b p + dg c p| + ∑ p ∈ range 32, |rl t (dgP r p)| := by
            rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
            congr 1; congr 1; congr 1
            all_goals
              congr 1
              rw [sum_range_succ, sum_range_succ]
              simp [dg_zero]
        _ ≤ (1 - t) * (1 - t) * s1 + t * (1 - t) * s2 + t * t * s3 + s := by gcongr
        _ ≤ _ := by
            linarith [mul_nonneg e1 (sub_nonneg.2 l1), mul_nonneg e2 (sub_nonneg.2 l2), mul_nonneg e3 (sub_nonneg.2 l3)]
    simp only [ent, abs_div, ← sum_div]
    rw [div_le_iff₀ (by positivity), abs_of_pos (by positivity)]
    exact main.trans (by norm_num)

end SIRS.Unified.Unordered.Counterexample.Cert
