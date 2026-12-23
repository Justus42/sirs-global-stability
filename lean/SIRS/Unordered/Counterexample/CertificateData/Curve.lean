module

public import SIRS.Unordered.Counterexample.CertificateData.Variation
public import SIRS.Unordered.Counterexample.CertificateData.Glue
public import SIRS.Unordered.Counterexample.Certificate

/-!
# The wave and the derivative of the step

`Data` collects the lists and the checks. From them this file builds the curves of `Certificate` and proves
all conditions that do not mention the inverse matrix.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-- The lists of the eight pieces, and what the kernel has checked. `S k` holds the derivative at the start
of piece `k`. -/
structure Data where
  l : ℕ → List Item
  S : ℕ → List (ℕ × ℕ)
  good : ∀ k < 8, ∀ i ∈ l k, i.Good
  len : ∀ k < 8, (l k).length = 200
  wave : ∀ k < 8, pieceW (l k) = true
  var : ∀ k < 8, pieceV (rows (l k) (S k)) (S k) (S (k + 1)) = true
  link : ∀ k < 7, all2 linkOk (l k) (l (k + 1)) = true
  close : goPrev closeOk (lastD (⟨[], [], [], [], [], []⟩, ⟨[], [], [], [], [], []⟩) ((l 0).zip (l 7))) ((l 0).zip (l 7)) = true
  S_start : S 0 = start
  S_end : ∀ s ∈ S 8, digOk 104 39 30 s.1 = true ∧ digOk 104 39 30 s.2 = true

theorem prev_val (j : Fin 200) : ((prev j : Fin 200) : ℕ) = if (j : ℕ) = 0 then 199 else (j : ℕ) - 1 := by
  change ((j - 1 : Fin 200) : ℕ) = _
  rw [Fin.val_sub]; change (200 - 1 + (j : ℕ)) % 200 = _
  split_ifs <;> omega

theorem getD_get {α : Type} (d : α) (l : List α) {i : ℕ} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem rl_one (l : List ℤ) : rl 1 (pol l) = (l.sum : ℤ) := by
  induction l with
  | nil => simp [pol]
  | cons a l ih => simp [pol, ih]

theorem rl_zero (a : ℤ) (l : List ℤ) : rl 0 (pol (a :: l)) = a := by simp [pol]

theorem cof_sum (o : ℕ) : ∀ l : List ℕ, (cof o l).sum = (l.sum : ℤ) - l.length * o
  | [] => by simp [cof]
  | a :: l => by rw [cof, List.sum_cons, cof_sum o l, subNatNat_eq, List.sum_cons, List.length_cons]; push_cast; ring

theorem cof_head {l : List ℕ} {n : ℕ} (hl : l.length = n + 1) : rl 0 (pw l) = (l.headD 0 : ℝ) - 2 ^ 71 := by
  cases l with
  | nil => simp at hl
  | cons a l => rw [pw, cof, rl_zero, subNatNat_eq, List.headD_cons]; norm_num

namespace Facts

variable {z z' q q' g a b y zp qp gp : ℝ} (h : Facts z z' q q' g a b y zp qp gp)
include h

theorem z_pos : 0 < z := by linarith [h.z_mem.1]
theorem q_pos : 0 < q := by linarith [h.q_mem.1]

theorem qz_ge : 736 / 10000 ≤ q * z := by nlinarith [h.z_mem.1, h.q_mem.1]

omit h in
theorem tau_near : |tau - 1| ≤ 1 / 10 ^ 4 := by norm_num [tau, T, abs_le]

omit h in
theorem quot {x d e k : ℝ} (hd : 0 < d) (hx : |x * d - k| ≤ e) {E : ℝ} (hE : e ≤ E * d) : |x - k / d| ≤ E := by
  rw [show x - k / d = (x * d - k) / d by field_simp, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact hx.trans hE

theorem a_near : |a - tau * m / (8 * z)| ≤ 13 / 10 ^ 10 := by
  have := quot h.z_pos (E := 13 / 10 ^ 10) h.a_eq (by nlinarith [h.z_mem.1])
  rwa [show 399 * tau / 16000 / z = tau * m / (8 * z) by unfold m; field_simp; ring] at this

theorem g_near : |g - tau * m / (160 * (q * z))| ≤ 14 / 10 ^ 10 := by
  have hq := h.qz_ge
  have hp : 0 < q * z := by linarith
  have := quot hp (E := 14 / 10 ^ 10) h.g_eq (by nlinarith)
  rwa [show 399 * tau / 320000 / (q * z) = tau * m / (160 * (q * z)) by unfold m; field_simp; ring] at this

theorem b_near : |b - tau * c / (8 * q)| ≤ 11 / 10 ^ 10 := by
  have := quot h.q_pos (E := 11 / 10 ^ 10) h.b_eq (by nlinarith [h.q_mem.1])
  rwa [show 2847 * tau / 8000000 / q = tau * c / (8 * q) by unfold c; field_simp; ring] at this

theorem y_near : |y - 20 * tau * c * z / 8| ≤ 1 / 10 ^ 8 := by
  have := h.y_eq
  rwa [show 56940 * tau / 8000000 * z = 20 * tau * c * z / 8 by unfold c; ring] at this

theorem z_defect (hz : 8 / 100 ≤ zp) (hq : 92 / 100 ≤ qp) :
    |8 * z' / z - tau * (m * (1 / z - 1 / (qp * zp)))| ≤ 1 / 10 ^ 13 := by
  have h0 := h.z_pos; have h1 := h.z_mem.1
  have h2 : 736 / 10000 ≤ qp * zp := by nlinarith
  have h3 : 0 < qp * zp := by linarith
  have h4 : 58 / 10000 ≤ z * (qp * zp) := by nlinarith
  rw [show 8 * z' / z - tau * (m * (1 / z - 1 / (qp * zp))) =
    8 * (z' * (qp * zp) - 399 * tau / 16000 * (qp * zp - z)) / (z * (qp * zp)) by unfold m; field_simp; ring,
    abs_div, abs_of_pos (mul_pos h0 h3), div_le_iff₀ (mul_pos h0 h3), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith [h.z_eq]

theorem q_defect : |20 * (8 * q' / q) - tau * (20 * c * (1 / q - z))| ≤ 1 / 10 ^ 13 := by
  have h0 := h.q_pos; have h1 := h.q_mem.1
  rw [show 20 * (8 * q' / q) - tau * (20 * c * (1 / q - z)) =
    160 * (q' - 2847 * tau / 8000000 * (1 - q * z)) / q by unfold c; field_simp; ring,
    abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 160)]
  linarith [h.q_eq]

/-- `gp` belongs to the preceding pair. -/
theorem speed_z {R : ℝ} (hg : |gp - tau * m / (160 * R)| ≤ 14 / 10 ^ 10) :
    |m * (1 / z - 1 / R)| ≤ 3 / 2 := by
  have ht := abs_le.1 tau_near
  have h1 := abs_le.1 h.a_near; have h2 := abs_le.1 hg; have h3 := abs_le.1 h.speed
  have e1 : tau * m / (8 * z) = tau * (m * (1 / z)) / 8 := by field_simp
  have e2 : 20 * (tau * m / (160 * R)) = tau * (m * (1 / R)) / 8 := by rcases eq_or_ne R 0 with rfl | hR <;> [simp; (field_simp; ring)]
  have e3 : |tau * (m * (1 / z - 1 / R))| ≤ 1441 / 1000 := by
    rw [mul_sub m, mul_sub tau]; exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (by linarith : 0 < tau)] at e3
  nlinarith [abs_nonneg (m * (1 / z - 1 / R))]

theorem speed_q : |20 * c * (1 / q - z)| ≤ 3 / 2 := by
  have h0 := h.q_pos
  have h1 : 0 < 1 / q := by positivity
  have h2 : 1 / q ≤ 2 := by rw [div_le_iff₀ h0]; linarith [h.q_mem.1]
  unfold c; exact abs_le.2 ⟨by linarith [h.z_mem.2], by linarith [h.z_mem.1]⟩

theorem growth_rate {R : ℝ} (hR : 0 < R) (hg : |gp - tau * m / (160 * R)| ≤ 14 / 10 ^ 10) :
    tau * (m * (21 / 20 / R - 1 / z)) ≤ 8 / 5 := by
  have h0 := h.z_pos
  have h1 := abs_le.1 h.a_near; have h2 := abs_le.1 hg; have h3 := h.rate
  have e : tau * (m * (21 / 20 / R - 1 / z)) = 8 * (21 * (tau * m / (160 * R)) - tau * m / (8 * z)) := by
    field_simp; ring
  rw [e]; linarith

end Facts

/-! ## The curves -/

namespace Data

variable (D : Data)

/-- Pair `j` on piece `k`. -/
def itm (k : ℕ) (j : Fin 200) : Item := (D.l k).getD j ⟨[], [], [], [], [], []⟩
/-- The rows of pair `j` on piece `k`. -/
def row (k : ℕ) (j : Fin 200) : VItem := (rows (D.l k) (D.S k)).getD j ⟨[], [], [], [], [], []⟩

variable {D} {k : ℕ}

theorem itm_mem (hk : k < 8) (j : Fin 200) : D.itm k j ∈ D.l k := by
  have hj : (j : ℕ) < (D.l k).length := by rw [D.len k hk]; exact j.2
  unfold itm; rw [getD_get _ _ hj]; exact List.getElem_mem hj

theorem itm_good (hk : k < 8) (j : Fin 200) : (D.itm k j).Good := D.good k hk _ (itm_mem hk j)

theorem facts (hk : k < 8) (j : Fin 200) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Facts ((D.itm k j).zf t) ((D.itm k j).zf' t) ((D.itm k j).qf t) ((D.itm k j).qf' t) ((D.itm k j).gf t)
      ((D.itm k j).af t) ((D.itm k j).bf t) ((D.itm k j).yf t) ((D.itm k (prev j)).zf t)
      ((D.itm k (prev j)).qf t) ((D.itm k (prev j)).gf t) := by
  have hl := D.len k hk
  have h := cyc_sound hl (D.wave k hk) j (prev j : Fin 200) j.2 (prev_val j)
  simp only [Bool.and_eq_true] at h
  have e : ∀ i : Fin 200, (D.l k)[(i : ℕ)]'(by rw [hl]; exact i.2) = D.itm k i := fun i => by
    unfold itm; rw [getD_get]
  rw [e j, e (prev j)] at h
  exact facts_of_ok (itm_good hk _) (itm_good hk _) h.1 h.2.1 h.2.2 ht

theorem S_len : ∀ k ≤ 8, (D.S k).length = 200
  | 0, _ => by rw [D.S_start, start, List.length_replicate]
  | k + 1, h => by
    have hv := D.var k (by omega)
    simp only [pieceV, Bool.and_eq_true] at hv
    exact (all2_sound hv.2.2.2).1.symm.trans ((all2_sound hv.2.2.1).1.trans (S_len k (by omega)))

theorem rows_len (hk : k < 8) : (rows (D.l k) (D.S k)).length = 200 := by
  have hv := D.var k hk
  simp only [pieceV, Bool.and_eq_true] at hv
  exact (all2_sound hv.2.2.1).1.trans (S_len k hk.le)

theorem row_eq (hk : k < 8) (j : Fin 200) : (rows (D.l k) (D.S k))[(j : ℕ)]'(by rw [rows_len hk]; exact j.2) = D.row k j := by
  unfold row; rw [getD_get]

theorem row_hat (hk : k < 8) (j : Fin 200) : (D.row k j).g = (D.itm k j).g ∧ (D.row k j).a = (D.itm k j).a ∧
    (D.row k j).b = (D.itm k j).b ∧ (D.row k j).y = (D.itm k j).y := by
  have hj : (j : ℕ) < (D.l k).length := by rw [D.len k hk]; exact j.2
  have e : (D.l k)[(j : ℕ)] = D.itm k j := by unfold itm; rw [getD_get]
  rw [← row_eq hk j, ← e]
  simp only [rows, List.getElem_zipWith]
  exact ⟨rfl, rfl, rfl, rfl⟩

variable (D) in
/-- The start of the rows of pair `j` on piece `k`. -/
def st (k : ℕ) (j : Fin 200) : ℕ × ℕ := (D.S k).getD j (0, 0)

theorem st_eq (hk : k ≤ 8) (j : Fin 200) : (D.S k)[(j : ℕ)]'(by rw [S_len _ hk]; exact j.2) = D.st k j := by
  unfold st; rw [getD_get]

/-- Everything `pieceV` says about one pair. -/
theorem row_ok (hk : k < 8) (j : Fin 200) : (lenOk (D.row k j) = true ∧ rowOk (D.row k j).u = true ∧
    rowOk (D.row k j).v = true) ∧ ((D.row k j).u.headD 0 = (D.st k j).1 ∧ (D.row k j).v.headD 0 = (D.st k j).2) ∧
    (D.row k j).u.sum = (D.st (k + 1) j).1 + 8 * O ∧ (D.row k j).v.sum = (D.st (k + 1) j).2 + 8 * O := by
  have hv := D.var k hk
  simp only [pieceV, Bool.and_eq_true] at hv
  obtain ⟨-, h1, h2, h3⟩ := hv
  have h1 := List.all_eq_true.1 h1 (D.row k j) (row_eq hk j ▸ List.getElem_mem _)
  have h2 := (all2_sound h2).2 j (by rw [rows_len hk]; exact j.2) (by rw [S_len _ hk.le]; exact j.2)
  have h3 := (all2_sound h3).2 j (by rw [rows_len hk]; exact j.2) (by rw [S_len _ (by omega)]; exact j.2)
  rw [row_eq hk j, st_eq hk.le] at h2
  rw [row_eq hk j, st_eq (by omega)] at h3
  simp only [Bool.and_eq_true] at h1 h2 h3
  exact ⟨h1, ⟨Nat.eq_of_beq_eq_true h2.1, Nat.eq_of_beq_eq_true h2.2⟩,
    Nat.eq_of_beq_eq_true h3.1, Nat.eq_of_beq_eq_true h3.2⟩

theorem row_good (hk : k < 8) (j : Fin 200) : (D.row k j).Good := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := row_ok (D := D) hk j
  simp only [lenOk, Bool.and_eq_true] at h1
  have l1 := Nat.eq_of_beq_eq_true h1.1; have l2 := Nat.eq_of_beq_eq_true h1.2
  obtain ⟨e1, e2, e3, e4⟩ := row_hat (D := D) hk j
  have g := itm_good (D := D) hk j
  exact ⟨l1, l2, (row_sound l1 h2).1, (row_sound l2 h3).1, e1 ▸ g.g_len, e2 ▸ g.a_len, e3 ▸ g.b_len, e4 ▸ g.y_len,
    e1 ▸ g.g_lt, e2 ▸ g.a_lt, e3 ▸ g.b_lt, e4 ▸ g.y_lt⟩

theorem row_sum (hk : k < 8) (j : Fin 200) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ p ∈ Finset.range 32, |ent (D.row k j).u p t| ≤ 26 / 10 ∧ ∑ p ∈ Finset.range 32, |ent (D.row k j).v p t| ≤ 26 / 10 :=
  have h := (row_ok hk j).1
  ⟨(row_sound (row_good hk j).u_len h.2.1).2 t ht, (row_sound (row_good hk j).v_len h.2.2).2 t ht⟩

theorem row_var (hk : k < 8) (j : Fin 200) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑ p ∈ Finset.range 32, |ent' (D.row k j).u p t + (D.itm k j).af t * ent (D.row k j).u p t -
      (D.itm k (prev j)).gf t * (if p < 2 then 0 else
        20 * ent (D.row k (prev j)).u (p - 2) t + ent (D.row k (prev j)).v (p - 2) t)| ≤ 5 / 10 ^ 7) ∧
    (∑ p ∈ Finset.range 32, |ent' (D.row k j).v p t + ((D.itm k j).bf t * ent (D.row k j).v p t +
      (D.itm k j).yf t * ent (D.row k j).u p t)| ≤ 5 / 10 ^ 7) := by
  have hv := D.var k hk
  simp only [pieceV, Bool.and_eq_true] at hv
  have h := cyc_sound (rows_len hk) hv.1 j (prev j : Fin 200) j.2 (prev_val j)
  rw [row_eq hk j, row_eq hk (prev j)] at h
  have := var_sound (row_good hk _) (row_good hk _) h ht
  rwa [(row_hat hk j).2.1, (row_hat hk j).2.2.1, (row_hat hk j).2.2.2, (row_hat hk (prev j)).1] at this

/-! ### From piece to piece -/

theorem head_dig {u : List ℕ} (hu : u.length = 9) (h : ∀ N ∈ u, digOk 104 39 30 N = true) :
    digOk 104 39 30 (u.headD 0) = true := by
  cases u with
  | nil => simp at hu
  | cons a u => exact h a (by simp)

theorem st_dig : ∀ k ≤ 8, ∀ j, digOk 104 39 30 (D.st k j).1 = true ∧ digOk 104 39 30 (D.st k j).2 = true := by
  intro k hk j
  rcases hk.lt_or_eq with hk | rfl
  · have g := row_good (D := D) hk j; have e := (row_ok (D := D) hk j).2.1
    rw [← e.1, ← e.2]
    exact ⟨head_dig g.u_len g.u_dig, head_dig g.v_len g.v_dig⟩
  · exact D.S_end _ (st_eq le_rfl j ▸ List.getElem_mem _)

theorem ent_start {u : List ℕ} (hu : u.length = 9) (p : ℕ) : ent u p 0 = dg (u.headD 0) p / 2 ^ 36 := by
  cases u with
  | nil => simp at hu
  | cons a u => simp only [ent, dgP, List.map_cons, rl_zero, List.headD_cons]

theorem sum_dig : ∀ {u : List ℕ}, (∀ N ∈ u, digOk 104 39 30 N = true) →
    ∑ p ∈ Finset.range 30, (u.map fun N => dg N p).sum * (2 ^ 104) ^ p = (u.sum : ℤ) - u.length * O
  | [], _ => by simp
  | a :: u, h => by
    have ih := sum_dig fun N hN => h N (List.mem_cons_of_mem _ hN)
    have ha := dg_sum30 (h a List.mem_cons_self)
    rw [subNatNat_eq] at ha
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, ha, List.length_cons]
    push_cast; ring

theorem sum_dig_le {p : ℕ} : ∀ {u : List ℕ}, (∀ N ∈ u, digOk 104 39 30 N = true) →
    |(u.map fun N => dg N p).sum| ≤ u.length * 2 ^ 38
  | [], _ => by simp
  | a :: u, h => by
    have ih := sum_dig_le (p := p) fun N hN => h N (List.mem_cons_of_mem _ hN)
    have ha := dg_le (h a List.mem_cons_self) p
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast at ha ⊢
    exact (abs_add_le _ _).trans (by linarith)

theorem ent_end {u : List ℕ} (hu : u.length = 9) (h : ∀ N ∈ u, digOk 104 39 30 N = true) {s : ℕ}
    (hs : digOk 104 39 30 s = true) (e : u.sum = s + 8 * O) (p : ℕ) : ent u p 1 = dg s p / 2 ^ 36 := by
  rcases le_or_gt 30 p with hp | hp
  · rw [(ent_zero u hp 1).1, dg_zero hp]; simp
  · have := signed_unique (W := 104) (n := 30) (e := fun p => (u.map fun N => dg N p).sum) (f := dg s) (by norm_num)
      (fun p _ => (sum_dig_le h).trans_lt (by rw [hu]; norm_num))
      (fun p _ => (dg_le hs p).trans_lt (by norm_num))
      (by rw [sum_dig h, dg_sum30 hs, subNatNat_eq, hu, e]; push_cast; ring) p hp
    rw [ent, dgP, rl_one, this]

theorem row_link (hk : k < 7) (j : Fin 200) (p : ℕ) :
    ent (D.row k j).u p 1 = ent (D.row (k + 1) j).u p 0 ∧ ent (D.row k j).v p 1 = ent (D.row (k + 1) j).v p 0 := by
  have g := row_good (D := D) (show k < 8 by omega) j; have g' := row_good (D := D) (show k + 1 < 8 by omega) j
  have e := (row_ok (D := D) (show k < 8 by omega) j).2.2; have e' := (row_ok (D := D) (show k + 1 < 8 by omega) j).2.1
  have d := st_dig (D := D) (k + 1) (by omega) j
  rw [ent_end g.u_len g.u_dig d.1 e.1, ent_end g.v_len g.v_dig d.2 e.2, ent_start g'.u_len, ent_start g'.v_len,
    e'.1, e'.2]
  exact ⟨rfl, rfl⟩

theorem cof_one {l : List ℕ} {n : ℕ} (hl : l.length = n) : rl 1 (pw l) = (l.sum : ℝ) - n * 2 ^ 71 := by
  rw [rl_one, cof_sum, hl]; generalize l.sum = s; push_cast; ring

theorem itm_link (hk : k < 7) (j : Fin 200) :
    (D.itm k j).zf 1 = (D.itm (k + 1) j).zf 0 ∧ (D.itm k j).qf 1 = (D.itm (k + 1) j).qf 0 := by
  have g := itm_good (D := D) (show k < 8 by omega) j; have g' := itm_good (D := D) (show k + 1 < 8 by omega) j
  have l1 : (j : ℕ) < (D.l k).length := by rw [D.len k (by omega)]; exact j.2
  have l2 : (j : ℕ) < (D.l (k + 1)).length := by rw [D.len (k + 1) (by omega)]; exact j.2
  have h := (all2_sound (D.link k hk)).2 j l1 l2
  rw [← getD_get ⟨[], [], [], [], [], []⟩ _ l1, ← getD_get ⟨[], [], [], [], [], []⟩ _ l2] at h
  change linkOk (D.itm k j) (D.itm (k + 1) j) = true at h
  simp only [linkOk, Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1; have h2 := Nat.eq_of_beq_eq_true h.2
  unfold Item.zf Item.qf
  rw [cof_one g.z_len, cof_one g.q_len, cof_head g'.z_len, cof_head g'.q_len, h1, h2]
  push_cast
  constructor <;> ring

theorem itm_close (j : Fin 200) : |(D.itm 7 j).zf 1 - (D.itm 0 (prev j)).zf 0| ≤ 4 / 10 ^ 15 ∧
    |(D.itm 7 j).qf 1 - (D.itm 0 (prev j)).qf 0| ≤ 4 / 10 ^ 15 := by
  have g := itm_good (D := D) (show 7 < 8 by omega) j; have g' := itm_good (D := D) (show 0 < 8 by omega) (prev j)
  have l0 := D.len 0 (by omega); have l7 := D.len 7 (by omega)
  have h := cyc_sound (by rw [List.length_zip, l0, l7]; rfl) D.close j (prev j : Fin 200) j.2 (prev_val j)
  simp only [List.getElem_zip] at h
  rw [← getD_get ⟨[], [], [], [], [], []⟩ (D.l 0) (i := (prev j : Fin 200)) (by omega),
    ← getD_get ⟨[], [], [], [], [], []⟩ (D.l 7) (i := j) (by omega)] at h
  change closeOk (D.itm 0 (prev j), _) (_, D.itm 7 j) = true at h
  simp only [closeOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Item.zf Item.qf
  rw [cof_one g.z_len, cof_one g.q_len, cof_head g'.z_len, cof_head g'.q_len, ← sub_div, ← sub_div, abs_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 68), div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have h1 : ((D.itm 7 j).z.sum : ℝ) ≤ (D.itm 0 (prev j)).z.headD 0 + 19 * 2 ^ 71 + 10 ^ 6 := by exact_mod_cast h1
  have h2 : ((D.itm 0 (prev j)).z.headD 0 : ℝ) + 19 * 2 ^ 71 ≤ (D.itm 7 j).z.sum + 10 ^ 6 := by exact_mod_cast h2
  have h3 : ((D.itm 7 j).q.sum : ℝ) ≤ (D.itm 0 (prev j)).q.headD 0 + 14 * 2 ^ 71 + 10 ^ 6 := by exact_mod_cast h3
  have h4 : ((D.itm 0 (prev j)).q.headD 0 : ℝ) + 14 * 2 ^ 71 ≤ (D.itm 7 j).q.sum + 10 ^ 6 := by exact_mod_cast h4
  generalize (D.itm 7 j).z.sum = s1 at *
  generalize (D.itm 7 j).q.sum = s2 at *
  push_cast
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

end Data

end SIRS.Unified.Unordered.Counterexample.Cert
