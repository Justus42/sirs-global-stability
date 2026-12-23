module

public import SIRS.Unordered.Counterexample.CertificateData.MatrixInverse

/-!
# From the rounded matrix to Newton's matrix at the end of the step
-/

@[expose] public section

open Finset

namespace SIRS.Unified.Unordered.Counterexample.Cert

theorem vh_near (N p : ℕ) : |(dg N p : ℝ) / 2 ^ 36 - vx N p| ≤ if p < 30 then 1 / 2 ^ 24 else 0 := by
  unfold dg vx vh
  split_ifs with hp
  · generalize N / (2 ^ 104) ^ p % 2 ^ 104 = d
    have h1 : ((d / 2 ^ 12 : ℕ) : ℝ) * 2 ^ 12 ≤ d := by exact_mod_cast Nat.div_mul_le_self d (2 ^ 12)
    have h2 : (d : ℝ) ≤ ((d / 2 ^ 12 : ℕ) : ℝ) * 2 ^ 12 + 2 ^ 12 := by
      have := Nat.div_add_mod d (2 ^ 12); have := Nat.mod_lt d (show 2 ^ 12 > 0 by norm_num)
      exact_mod_cast (by omega : d ≤ d / 2 ^ 12 * 2 ^ 12 + 2 ^ 12)
    rw [subNatNat_eq]
    generalize d / 2 ^ 12 = r at *
    push_cast
    rw [show ((d : ℝ) - 274877906944) / 2 ^ 36 - ((r : ℝ) - 67108864) / 2 ^ 24 = (d - r * 2 ^ 12) / 2 ^ 36 by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 36), abs_of_nonneg (by linarith), div_le_iff₀ (by positivity)]
    linarith
  · simp

/-- The bound for the inverse survives a small change of the matrix. -/
theorem inv_near {κ : Type*} [Fintype κ] [DecidableEq κ] {A M M' : Matrix κ κ ℝ} {a r e : ℝ}
    (ha : ∀ i, ∑ k, |A i k| ≤ a) (hr : ∀ k, ∑ c, |M k c - M' k c| ≤ r) (h0 : 0 ≤ r)
    (h : ∀ i, ∑ c, |(1 - A * M') i c| ≤ e) (i : κ) : ∑ c, |(1 - A * M) i c| ≤ e + a * r := by
  have h1 : ∀ c, (1 - A * M) i c = (1 - A * M') i c - ∑ k, A i k * (M k c - M' k c) := fun c => by
    simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, sum_sub_distrib]; ring
  calc _ ≤ ∑ c, (|(1 - A * M') i c| + ∑ k, |A i k| * |M k c - M' k c|) := sum_le_sum fun c _ => by
        rw [h1]
        refine (abs_sub _ _).trans (add_le_add_right ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) _)
        exact sum_congr rfl fun k _ => abs_mul _ _
    _ = ∑ c, |(1 - A * M') i c| + ∑ k, |A i k| * ∑ c, |M k c - M' k c| := by
        rw [sum_add_distrib, sum_comm]; simp only [mul_sum]
    _ ≤ e + ∑ k, |A i k| * r := add_le_add (h i) (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr k) (abs_nonneg _))
    _ ≤ _ := by rw [← sum_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_right (ha i) h0) _

theorem mitems_get {A S : List (ℕ × ℕ)} (hA : A.length = 200) (hS : S.length = 200) (j : Fin 200) :
    ((mitems A S).getD j z₀).u = (S.getD j (0, 0)).1 ∧ ((mitems A S).getD j z₀).v = (S.getD j (0, 0)).2 := by
  have h1 : (j : ℕ) < (mitems A S).length := by rw [mitems, List.length_zipWith, hA, hS]; exact j.2
  rw [getD_get _ _ h1, getD_get _ _ (by rw [hS]; exact j.2)]
  simp only [mitems, List.getElem_zipWith, and_self]

/-- What `speedOk` says. -/
theorem speed_sound {z q zp qp : ℝ} {Z Y ZP YP : ℤ} {N N' : ℕ} (hz : z = (Z : ℝ) / 2 ^ 68) (hq : q = (Y : ℝ) / 2 ^ 68)
    (hzp : zp = (ZP : ℝ) / 2 ^ 68) (hqp : qp = (YP : ℝ) / 2 ^ 68) (z0 : 0 < z) (q0 : 0 < q) (zp0 : 0 < zp) (qp0 : 0 < qp)
    (h1 : 2000 * (wI N * (Z * (YP * ZP))) - 2 ^ 18 * 399 * (2 ^ 68 * (YP * ZP) - 2 ^ 136 * Z) ≤ 2000 * (Z * (YP * ZP)))
    (h2 : -(2000 * (Z * (YP * ZP))) ≤ 2000 * (wI N * (Z * (YP * ZP))) - 2 ^ 18 * 399 * (2 ^ 68 * (YP * ZP) - 2 ^ 136 * Z))
    (h3 : 1000000 * 2 ^ 68 * (wI N' * Y) - 2 ^ 18 * 56940 * (2 ^ 136 - Z * Y) ≤ 1000000 * 2 ^ 68 * Y)
    (h4 : -(1000000 * 2 ^ 68 * Y) ≤ 1000000 * 2 ^ 68 * (wI N' * Y) - 2 ^ 18 * 56940 * (2 ^ 136 - Z * Y)) :
    |m * (1 / z - 1 / (qp * zp)) - (wI N : ℝ) / 2 ^ 18| ≤ 1 / 2 ^ 18 ∧
    |20 * c * (1 / q - z) - (wI N' : ℝ) / 2 ^ 18| ≤ 1 / 2 ^ 18 := by
  have e : (0 : ℝ) < 2 ^ 68 := by positivity
  have hZ : (Z : ℝ) = 2 ^ 68 * z := by rw [hz]; field_simp
  have hY : (Y : ℝ) = 2 ^ 68 * q := by rw [hq]; field_simp
  have hZP : (ZP : ℝ) = 2 ^ 68 * zp := by rw [hzp]; field_simp
  have hYP : (YP : ℝ) = 2 ^ 68 * qp := by rw [hqp]; field_simp
  have h1 : 2000 * ((wI N : ℝ) * (Z * (YP * ZP))) - 2 ^ 18 * 399 * (2 ^ 68 * (YP * ZP) - 2 ^ 136 * Z) ≤ 2000 * (Z * (YP * ZP)) := by
    exact_mod_cast h1
  have h2 : -(2000 * ((Z : ℝ) * (YP * ZP))) ≤ 2000 * ((wI N : ℝ) * (Z * (YP * ZP))) - 2 ^ 18 * 399 * (2 ^ 68 * (YP * ZP) - 2 ^ 136 * Z) := by
    exact_mod_cast h2
  have h3 : 1000000 * 2 ^ 68 * ((wI N' : ℝ) * Y) - 2 ^ 18 * 56940 * (2 ^ 136 - Z * Y) ≤ 1000000 * 2 ^ 68 * Y := by exact_mod_cast h3
  have h4 : -(1000000 * 2 ^ 68 * (Y : ℝ)) ≤ 1000000 * 2 ^ 68 * ((wI N' : ℝ) * Y) - 2 ^ 18 * 56940 * (2 ^ 136 - Z * Y) := by exact_mod_cast h4
  rw [hZ, hYP, hZP] at h1 h2
  rw [hZ, hY] at h3 h4
  generalize (wI N : ℝ) = x at *
  generalize (wI N' : ℝ) = y at *
  constructor
  · have p : 0 < 2 ^ 204 * 2000 * (z * (qp * zp)) := by positivity
    have e1 : m * (1 / z - 1 / (qp * zp)) - x / 2 ^ 18 = -(2000 * (x * (2 ^ 68 * z * (2 ^ 68 * qp * (2 ^ 68 * zp)))) -
        2 ^ 18 * 399 * (2 ^ 68 * (2 ^ 68 * qp * (2 ^ 68 * zp)) - 2 ^ 136 * (2 ^ 68 * z))) / (2 ^ 204 * 2000 * (z * (qp * zp))) / 2 ^ 18 := by
      unfold m; field_simp; ring
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 18)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_div, abs_of_pos p, div_le_one p, abs_neg]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have p : 0 < 2 ^ 136 * 1000000 * q := by positivity
    have e1 : 20 * c * (1 / q - z) - y / 2 ^ 18 = -(1000000 * 2 ^ 68 * (y * (2 ^ 68 * q)) -
        2 ^ 18 * 56940 * (2 ^ 136 - 2 ^ 68 * z * (2 ^ 68 * q))) / (2 ^ 136 * 1000000 * q) / 2 ^ 18 := by
      unfold c; field_simp; ring
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 18)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_div, abs_of_pos p, div_le_one p, abs_neg]
    exact abs_le.2 ⟨by linarith, by linarith⟩

namespace Data

variable (D : Data)

theorem VC_end (j : Fin 200) (c : Fin 200 ⊕ Fin 200) :
    D.VC 1 (.inl j) c = dg (D.st 8 j).1 (pos j c) / 2 ^ 36 ∧ D.VC 1 (.inr j) c = dg (D.st 8 j).2 (pos j c) / 2 ^ 36 := by
  have h7 : (7 : ℕ) < 8 := by norm_num
  have g := row_good (D := D) h7 j; have e := (row_ok (D := D) h7 j).2.2; have d := st_dig (D := D) 8 le_rfl j
  constructor
  · change ent (D.row (pc 1) j).u (pos j c) (lt 1) = _
    rw [pc_one.1, pc_one.2, ent_end g.u_len g.u_dig d.1 e.1]
  · change ent (D.row (pc 1) j).v (pos j c) (lt 1) = _
    rw [pc_one.1, pc_one.2, ent_end g.v_len g.v_dig d.2 e.2]

/-- The speed at the end, from the check of the rounded one. -/
theorem speed_end {w : List WItem} (hw : w.length = 200) {d : Item × WItem}
    (h : goPrev speedOk (lastD d ((D.l 7).zip w)) ((D.l 7).zip w) = true) (i : Fin 200 ⊕ Fin 200) :
    |rhs prev (D.zC 1) (D.qC 1) i - mw w i| ≤ 1 / 2 ^ 18 := by
  have l7 := D.len 7 (by omega)
  have key : ∀ j : Fin 200, _ := fun j : Fin 200 => cyc_sound (by rw [List.length_zip, l7, hw]; rfl) h j (prev j : Fin 200) j.2 (prev_val j)
  have fin : ∀ j : Fin 200, |rhs prev (D.zC 1) (D.qC 1) (.inl j) - mw w (.inl j)| ≤ 1 / 2 ^ 18 ∧
      |rhs prev (D.zC 1) (D.qC 1) (.inr j) - mw w (.inr j)| ≤ 1 / 2 ^ 18 := fun j => by
    have h := key j
    simp only [List.getElem_zip] at h
    rw [← getD_get ⟨[], [], [], [], [], []⟩ (D.l 7) (i := (prev j : Fin 200)) (by omega),
      ← getD_get ⟨[], [], [], [], [], []⟩ (D.l 7) (i := j) (by omega), ← getD_get y₀ w (i := j) (by omega)] at h
    change speedOk (D.itm 7 (prev j), _) (D.itm 7 j, _) = true at h
    simp only [speedOk, Bool.and_eq_true, Int.ble'_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hs : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have g := itm_good (D := D) (show 7 < 8 by omega) j; have g' := itm_good (D := D) (show 7 < 8 by omega) (prev j)
    have ez : ∀ k, D.zC 1 k = ((Int.subNatNat (D.itm 7 k).z.sum (20 * 2 ^ 71) : ℤ) : ℝ) / 2 ^ 68 := fun k => by
      rw [(D.zC_ends k).1, Item.zf, cof_one (itm_good (D := D) (show 7 < 8 by omega) k).z_len, subNatNat_eq]
      generalize (D.itm 7 k).z.sum = s; push_cast; ring
    have eq : ∀ k, D.qC 1 k = ((Int.subNatNat (D.itm 7 k).q.sum (15 * 2 ^ 71) : ℤ) : ℝ) / 2 ^ 68 := fun k => by
      rw [(D.zC_ends k).2.2.1, Item.qf, cof_one (itm_good (D := D) (show 7 < 8 by omega) k).q_len, subNatNat_eq]
      generalize (D.itm 7 k).q.sum = s; push_cast; ring
    exact speed_sound (ez j) (eq j) (ez (prev j)) (eq (prev j)) (D.fact hs j).z_pos (D.fact hs j).q_pos
      (D.fact hs (prev j)).z_pos (D.fact hs (prev j)).q_pos h1 h2 h3 h4
  rcases i with j | j
  exacts [(fin j).1, (fin j).2]

theorem A_inv {A : List (ℕ × ℕ)} {w : List WItem} {e ce : ℕ} {d : Item × WItem} (hA : A.length = 200)
    (h : matrixOk (mitems A (D.S 8)) w e ce = true)
    (hs : goPrev speedOk (lastD d ((D.l 7).zip w)) ((D.l 7).zip w) = true) :
    (∀ i, ∑ k, |mA (mitems A (D.S 8)) e i k| ≤ 3600) ∧
    ∀ i, ∑ k, |(1 - mA (mitems A (D.S 8)) e * newtonMatrix prev (D.VC 1) (rhs prev (D.zC 1) (D.qC 1)) phase) i k| ≤ 1 / 5 := by
  have hS := S_len (D := D) 8 le_rfl
  have hR : (mitems A (D.S 8)).length = 200 := by rw [mitems, List.length_zipWith, hA, hS]; rfl
  have ok := mok hR h
  refine ⟨ok.A_le, fun i => ?_⟩
  refine (inv_near (r := 30 / 2 ^ 24 + 1 / 2 ^ 18) ok.A_le (fun k => ?_) (by positivity) (near_one ok hR) i).trans (by norm_num)
  have near : ∀ (N : ℕ) (j : Fin 200), ∑ c, |(dg N (pos j c) : ℝ) / 2 ^ 36 - vx N (pos j c)| ≤ 30 / 2 ^ 24 := fun N j => by
    rw [sum_pos (F := fun p => |(dg N p : ℝ) / 2 ^ 36 - vx N p|) (fun p hp => by
      rw [dg_zero (by omega), vx_zero _ (by omega)]; simp) j]
    refine (sum_le_sum fun p _ => vh_near N p).trans (le_of_eq ?_)
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun p hp => ite_eq_left (mem_range.1 hp)]
    norm_num
  rw [Fintype.sum_sum_type]
  simp only [univ_unique, sum_singleton]
  rcases k with k | k
  · simp only [newtonMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.of_apply,
      sub_sub_sub_cancel_right]
    refine add_le_add ?_ (D.speed_end ok.len hs k)
    rcases k with j | j
    · simp only [(D.VC_end j _).1, mV, (mitems_get hA hS j).1]; exact near _ j
    · simp only [(D.VC_end j _).2, mV, (mitems_get hA hS j).2]; exact near _ j
  · simp only [newtonMatrix, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, sub_self, abs_zero, sum_const_zero, add_zero]
    positivity

end Data

end SIRS.Unified.Unordered.Counterexample.Cert
