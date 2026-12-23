module

public import SIRS.Unordered.Counterexample.CertificateData.Poly

/-!
# What the checks of the wave say

`Facts` lists the inequalities on one piece, for real `t ∈ [0, 1]`; `pieceW_sound` derives them from the
check. Time derivatives are with respect to `t`, that is, an eighth of the derivatives with respect to `s`.
-/

@[expose] public section

open Finset Polynomial

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-- Lengths and digits of an item. -/
structure Item.Good (i : Item) : Prop where
  (z_len : i.z.length = 20) (q_len : i.q.length = 15) (g_len : i.g.length = 9) (a_len : i.a.length = 9)
  (b_len : i.b.length = 3) (y_len : i.y.length = 6)
  (z_lt : ∀ a ∈ i.z, a < 2 ^ 72) (q_lt : ∀ a ∈ i.q, a < 2 ^ 72) (g_lt : ∀ a ∈ i.g, a < 2 ^ 36)
  (a_lt : ∀ a ∈ i.a, a < 2 ^ 36) (b_lt : ∀ a ∈ i.b, a < 2 ^ 36) (y_lt : ∀ a ∈ i.y, a < 2 ^ 36)

theorem item_good (N) : (item N).Good := by
  constructor <;> first | exact dec_length _ _ _ | exact dec_lt _ _ _

/-- The polynomial of a list of `72`-bit coefficients. -/
noncomputable abbrev pw (l : List ℕ) : ℤ[X] := pol (cof (2 ^ 71) l)
/-- The polynomial of a list of `36`-bit coefficients. -/
noncomputable abbrev ph (l : List ℕ) : ℤ[X] := pol (cof (2 ^ 35) l)

/-- The duration of the step. -/
noncomputable def tau : ℝ := T / 2 ^ 68

/-- The inequalities at one time for one pair and its predecessor (`zp`, `qp`, `gp`). -/
structure Facts (z z' q q' g a b y zp qp gp : ℝ) : Prop where
  z_mem : 8 / 100 ≤ z ∧ z ≤ 155 / 100
  q_mem : 92 / 100 ≤ q ∧ q ≤ 108 / 100
  z_eq : |z' * (qp * zp) - 399 * tau / 16000 * (qp * zp - z)| ≤ 7 / 10 ^ 17
  q_eq : |q' - 2847 * tau / 8000000 * (1 - q * z)| ≤ 5 / 10 ^ 16
  g_eq : |g * (q * z) - 399 * tau / 320000| ≤ 1 / 10 ^ 10
  a_eq : |a * z - 399 * tau / 16000| ≤ 1 / 10 ^ 10
  b_eq : |b * q - 2847 * tau / 8000000| ≤ 1 / 10 ^ 9
  y_eq : |y - 56940 * tau / 8000000 * z| ≤ 1 / 10 ^ 8
  speed : |a - 20 * gp| ≤ 18 / 100
  rate : 21 * gp - a ≤ 195 / 1000

namespace Item

variable (i : Item) (t : ℝ)

noncomputable def zf : ℝ := rl t (pw i.z) / 2 ^ 68
noncomputable def zf' : ℝ := rl t (derivative (pw i.z)) / 2 ^ 68
noncomputable def qf : ℝ := rl t (pw i.q) / 2 ^ 68
noncomputable def qf' : ℝ := rl t (derivative (pw i.q)) / 2 ^ 68
noncomputable def gf : ℝ := rl t (ph i.g) / 2 ^ 36
noncomputable def af : ℝ := rl t (ph i.a) / 2 ^ 36
noncomputable def bf : ℝ := rl t (ph i.b) / 2 ^ 36
noncomputable def yf : ℝ := rl t (ph i.y) / 2 ^ 36

end Item

theorem scaled {x s e : ℝ} {S : ℕ} (hs : 0 < s) (h : |x * s| ≤ S) (hS : (S : ℝ) ≤ e * s) : |x| ≤ e := by
  rw [abs_mul, abs_of_pos hs] at h
  exact le_of_mul_le_mul_right (h.trans hS) hs

theorem facts_of_ok {p i : Item} (hp : p.Good) (hi : i.Good) (h1 : waveOk p i = true) (h2 : hatOk i = true)
    (h3 : rangeOk p i = true) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Facts (i.zf t) (i.zf' t) (i.qf t) (i.qf' t) (i.gf t) (i.af t) (i.bf t) (i.yf t) (p.zf t) (p.qf t) (p.gf t) := by
  have bz := hi.z_len ▸ pol_bd (o := 2 ^ 71) (by norm_num) hi.z_lt
  have bq := hi.q_len ▸ pol_bd (o := 2 ^ 71) (by norm_num) hi.q_lt
  have bzp := hp.z_len ▸ pol_bd (o := 2 ^ 71) (by norm_num) hp.z_lt
  have bqp := hp.q_len ▸ pol_bd (o := 2 ^ 71) (by norm_num) hp.q_lt
  have bg := hi.g_len ▸ pol_bd (o := 2 ^ 35) (by norm_num) hi.g_lt
  have ba := hi.a_len ▸ pol_bd (o := 2 ^ 35) (by norm_num) hi.a_lt
  have bb := hi.b_len ▸ pol_bd (o := 2 ^ 35) (by norm_num) hi.b_lt
  have by' := hi.y_len ▸ pol_bd (o := 2 ^ 35) (by norm_num) hi.y_lt
  simp only [waveOk, hatOk, rangeOk, Bool.and_eq_true] at h1 h2 h3
  obtain ⟨w1, w2⟩ := h1
  obtain ⟨e1, e2, e3, e4⟩ := h2
  obtain ⟨r1, r2, r3, r4⟩ := h3
  simp only [zv, qv, hv, ← pol_eval hi.z_len, ← pol_eval hi.q_len, ← pol_eval hp.z_len, ← pol_eval hp.q_len,
    ← pol_eval hi.g_len, ← pol_eval hi.a_len, ← pol_eval hi.b_len, ← pol_eval hi.y_len,
    ← pol_deriv hi.z_len, ← pol_deriv hi.q_len] at w1 w2 e1 e2 e3 e4
  have k1 := absLe_poly (P := C 16000 * (derivative (pw i.z) * (pw p.q * pw p.z)) -
      C (399 * (T : ℤ)) * (pw p.q * pw p.z - C (2 ^ 68) * pw i.z)) (by norm_num) (by norm_num)
    ((((bz.deriv.mul (bqp.mul bzp)).smul _).sub (((bqp.mul bzp).sub (bz.smul _)).smul _)).mono (m := 64)
      (by norm_num) le_rfl) (by norm_num [T]) (by simp only [eval_sub, eval_mul, eval_C]) w1 ht
  have k2 := absLe_poly (P := C (8000000 * 2 ^ 136) * derivative (pw i.q) -
      C (2847 * (T : ℤ)) * (C (2 ^ 136) - pw i.q * pw i.z)) (by norm_num) (by norm_num)
    (((bq.deriv.smul _).sub (((Bd.const _).sub (bq.mul bz)).smul _)).mono (m := 64)
      (by norm_num) le_rfl) (by norm_num [T]) (by simp only [eval_sub, eval_mul, eval_C]) w2 ht
  have k3 := absLe_poly (P := C 320000 * (ph i.g * (pw i.q * pw i.z)) - C (2 ^ 104 * 399 * (T : ℤ)))
    (by norm_num) (by norm_num) ((((bg.mul (bq.mul bz)).smul _).sub (Bd.const _)).mono (m := 64)
      (by norm_num) le_rfl) (by norm_num [T]) (by simp only [eval_sub, eval_mul, eval_C]) e1 ht
  have k4 := absLe_poly (P := C 16000 * (ph i.a * pw i.z) - C (2 ^ 36 * 399 * (T : ℤ)))
    (by norm_num) (by norm_num) ((((ba.mul bz).smul _).sub (Bd.const _)).mono (m := 64)
      (by norm_num) le_rfl) (by norm_num [T]) (by simp only [eval_sub, eval_mul, eval_C]) e2 ht
  have k5 := absLe_poly (P := C 8000000 * (ph i.b * pw i.q) - C (2 ^ 36 * 2847 * (T : ℤ)))
    (by norm_num) (by norm_num) ((((bb.mul bq).smul _).sub (Bd.const _)).mono (m := 64)
      (by norm_num) le_rfl) (by norm_num [T]) (by simp only [eval_sub, eval_mul, eval_C]) e3 ht
  have k6 := absLe_poly (P := C (8000000 * 2 ^ 100) * ph i.y - C (56940 * (T : ℤ)) * pw i.z)
    (by norm_num) (by norm_num) (((by'.smul _).sub (bz.smul _)).mono (m := 64)
      (by norm_num) le_rfl) (by norm_num [T]) (by simp only [eval_sub, eval_mul, eval_C]) e4 ht
  have q1 := quadIn_sound r1 ht
  have q2 := quadIn_sound r2 ht
  have q3 := quadIn_sound r3 ht
  have q4 := quadIn_sound r4 ht
  rw [lc_pol _ _ (by rw [cof_length, cof_length, hi.a_len, hp.g_len])] at q3
  rw [lc_pol _ _ (by rw [cof_length, cof_length, hi.a_len, hp.g_len])] at q4
  simp only [map_sub, map_mul, map_add, rl_C] at k1 k2 k3 k4 k5 k6 q3 q4
  push_cast at k1 k2 k3 k4 k5 k6 q3 q4
  simp only [Item.zf, Item.zf', Item.qf, Item.qf', Item.gf, Item.af, Item.bf, Item.yf]
  replace q1 : 8 / 100 * 2 ^ 68 ≤ rl t (pw i.z) ∧ rl t (pw i.z) ≤ 155 / 100 * 2 ^ 68 := by
    revert q1; generalize rl t (pw i.z) = v; norm_num; intro a b; constructor <;> linarith
  replace q2 : 92 / 100 * 2 ^ 68 ≤ rl t (pw i.q) ∧ rl t (pw i.q) ≤ 108 / 100 * 2 ^ 68 := by
    revert q2; generalize rl t (pw i.q) = v; norm_num; intro a b; constructor <;> linarith
  generalize rl t (ph i.a) = va at *
  generalize rl t (ph p.g) = vg at *
  norm_num at q3 q4
  constructor
  · rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith [q1.1, q1.2]
  · rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith [q2.1, q2.2]
  · refine scaled (s := 16000 * 2 ^ 204) (by norm_num) (le_of_eq_of_le (congrArg _ ?_) k1) ?_
    · simp only [tau]; ring
    · norm_num
  · refine scaled (s := 8000000 * 2 ^ 204) (by norm_num) (le_of_eq_of_le (congrArg _ ?_) k2) ?_
    · simp only [tau]; ring
    · norm_num
  · refine scaled (s := 320000 * 2 ^ 172) (by norm_num) (le_of_eq_of_le (congrArg _ ?_) k3) ?_
    · simp only [tau]; ring
    · norm_num
  · refine scaled (s := 16000 * 2 ^ 104) (by norm_num) (le_of_eq_of_le (congrArg _ ?_) k4) ?_
    · simp only [tau]; ring
    · norm_num
  · refine scaled (s := 8000000 * 2 ^ 104) (by norm_num) (le_of_eq_of_le (congrArg _ ?_) k5) ?_
    · simp only [tau]; ring
    · norm_num
  · refine scaled (s := 8000000 * 2 ^ 136) (by norm_num) (le_of_eq_of_le (congrArg _ ?_) k6) ?_
    · simp only [tau]; ring
    · norm_num
  · rw [show ∀ x y : ℝ, x / 2 ^ 36 - 20 * (y / 2 ^ 36) = (x - 20 * y) / 2 ^ 36 from fun x y => by ring,
      abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 36 by positivity), div_le_iff₀ (by positivity)]
    exact abs_le.2 ⟨by linarith [q3.1], by linarith [q3.2]⟩
  · rw [show ∀ x y : ℝ, 21 * (x / 2 ^ 36) - y / 2 ^ 36 = (21 * x - y) / 2 ^ 36 from fun x y => by ring,
      div_le_iff₀ (by positivity)]
    linarith [q4.2]

end SIRS.Unified.Unordered.Counterexample.Cert
