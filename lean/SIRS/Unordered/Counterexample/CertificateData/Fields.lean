module

public import SIRS.Unordered.Counterexample.CertificateData.Curve

/-!
# The conditions of `Certificate` that do not mention the inverse matrix
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-- The digit that belongs to a column of the derivative, in the rows of pair `j`. -/
def pos (j : Fin 200) : Fin 200 ⊕ Fin 200 → ℕ
  | .inl l => 2 * ((j - l : Fin 200) : ℕ)
  | .inr l => 2 * ((j - l : Fin 200) : ℕ) + 1

theorem sum_pairs (F : ℕ → ℝ) : ∀ n, ∑ p ∈ Finset.range (2 * n), F p =
    ∑ d ∈ Finset.range n, F (2 * d) + ∑ d ∈ Finset.range n, F (2 * d + 1)
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, sum_pairs F n,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- A sum over the columns is a sum over the digits. -/
theorem sum_pos {F : ℕ → ℝ} (hF : ∀ p, 32 ≤ p → F p = 0) (j : Fin 200) :
    ∑ c, F (pos j c) = ∑ p ∈ Finset.range 32, F p := by
  rw [Fintype.sum_sum_type]
  simp only [pos]
  have h1 : ∑ l, F (2 * ((j - l : Fin 200) : ℕ)) = _ :=
    Equiv.sum_comp (Equiv.subLeft j) (fun d : Fin 200 => F (2 * (d : ℕ)))
  have h2 : ∑ l, F (2 * ((j - l : Fin 200) : ℕ) + 1) = _ :=
    Equiv.sum_comp (Equiv.subLeft j) (fun d : Fin 200 => F (2 * (d : ℕ) + 1))
  rw [h1, h2, Fin.sum_univ_eq_sum_range (fun d => F (2 * d)), Fin.sum_univ_eq_sum_range (fun d => F (2 * d + 1)), ← sum_pairs]
  exact (Finset.sum_subset (Finset.range_subset_range.2 (by norm_num)) fun p _ hp => hF p (by simpa using hp)).symm

/-- The row of the preceding pair is shifted by two digits. -/
theorem pos_prev {F : ℕ → ℝ} (hF : ∀ p, 30 ≤ p → F p = 0) (j : Fin 200) (c : Fin 200 ⊕ Fin 200) :
    F (pos (prev j) c) = if pos j c < 2 then 0 else F (pos j c - 2) := by
  have h : ∀ l : Fin 200, ((prev j - l : Fin 200) : ℕ) =
      if ((j - l : Fin 200) : ℕ) = 0 then 199 else ((j - l : Fin 200) : ℕ) - 1 := fun l => by
    rw [← prev_val, show prev j - l = prev (j - l) from sub_right_comm j 1 l]
  have aux : ∀ d e, e < 2 → F (2 * (if d = 0 then 199 else d - 1) + e) =
      if 2 * d + e < 2 then 0 else F (2 * d + e - 2) := fun d e he => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [ite_eq_left (by omega : 2 * 0 + e < 2)]
      exact hF _ (by simp only [ite_true]; omega)
    · rw [ite_eq_right (by omega : ¬d = 0), ite_eq_right (by omega : ¬2 * d + e < 2)]
      congr 1; omega
  rcases c with l | l <;> simp only [pos, h]
  · exact aux _ 0 (by norm_num)
  · exact aux _ 1 (by norm_num)

theorem dg_start : (∀ p < 30, dg (O + 2 ^ 36) p = if p = 0 then 2 ^ 36 else 0) ∧
    ∀ p < 30, dg (O + 2 ^ 36 * 2 ^ 104) p = if p = 1 then 2 ^ 36 else 0 := by
  constructor <;> decide +kernel

theorem dg_start_one (p : ℕ) : (dg (O + 2 ^ 36) p : ℝ) / 2 ^ 36 = if p = 0 then 1 else 0 := by
  rcases lt_or_ge p 30 with hp | hp
  · rw [dg_start.1 p hp]; split_ifs <;> norm_num
  · rw [dg_zero hp, ite_eq_right (by omega)]; simp

theorem dg_start_two (p : ℕ) : (dg (O + 2 ^ 36 * 2 ^ 104) p : ℝ) / 2 ^ 36 = if p = 1 then 1 else 0 := by
  rcases lt_or_ge p 30 with hp | hp
  · rw [dg_start.2 p hp]; split_ifs <;> norm_num
  · rw [dg_zero hp, ite_eq_right (by omega)]; simp

/-- From an exact row to one with approximate coefficients. -/
theorem sum_near {F G H : ℕ → ℝ} {A B : ℝ} (hA : ∑ p ∈ Finset.range 32, |G p| ≤ A)
    (hB : ∑ p ∈ Finset.range 32, H p ≤ B) (h : ∀ p, |F p| ≤ 8 * |G p| + H p) :
    ∑ p ∈ Finset.range 32, |F p| ≤ 8 * A + B := by
  refine (Finset.sum_le_sum fun p _ => h p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith

namespace Data

variable (D : Data)

noncomputable def zC (s : ℝ) (j : Fin 200) : ℝ := glue (fun k => (D.itm k j).zf) s
noncomputable def zC' (s : ℝ) (j : Fin 200) : ℝ := 8 * (D.itm (pc s) j).zf' (lt s)
noncomputable def qC (s : ℝ) (j : Fin 200) : ℝ := glue (fun k => (D.itm k j).qf) s
noncomputable def qC' (s : ℝ) (j : Fin 200) : ℝ := 8 * (D.itm (pc s) j).qf' (lt s)

noncomputable def VC (s : ℝ) : Matrix (Fin 200 ⊕ Fin 200) (Fin 200 ⊕ Fin 200) ℝ
  | .inl j, c => glue (fun k => ent (D.row k j).u (pos j c)) s
  | .inr j, c => glue (fun k => ent (D.row k j).v (pos j c)) s

noncomputable def VC' (s : ℝ) : Matrix (Fin 200 ⊕ Fin 200) (Fin 200 ⊕ Fin 200) ℝ
  | .inl j, c => 8 * ent' (D.row (pc s) j).u (pos j c) (lt s)
  | .inr j, c => 8 * ent' (D.row (pc s) j).v (pos j c) (lt s)

theorem rl_cont (P : Polynomial ℤ) (a : ℝ) : Continuous fun t => rl t P / a :=
  (continuous_iff_continuousAt.2 fun t => (hasDerivAt_rl P t).continuousAt).div_const a

theorem zC_cont (j : Fin 200) : ContinuousOn (fun s => D.zC s j) (Icc 0 1) :=
  glue_cont (fun _ _ => rl_cont _ _) fun _ hk => (itm_link hk j).1

theorem qC_cont (j : Fin 200) : ContinuousOn (fun s => D.qC s j) (Icc 0 1) :=
  glue_cont (fun _ _ => rl_cont _ _) fun _ hk => (itm_link hk j).2

theorem VC_cont (i c : Fin 200 ⊕ Fin 200) : ContinuousOn (fun s => D.VC s i c) (Icc 0 1) := by
  rcases i with j | j
  · exact glue_cont (fun _ _ => rl_cont _ _) fun _ hk => (row_link hk j _).1
  · exact glue_cont (fun _ _ => rl_cont _ _) fun _ hk => (row_link hk j _).2

theorem zC_deriv {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (j : Fin 200) :
    HasDerivWithinAt (fun s => D.zC s j) (D.zC' s j) (Ici s) s :=
  glue_deriv (f := fun k => (D.itm k j).zf) (f' := fun k => (D.itm k j).zf')
    (fun _ _ t => HasDerivAt.div_const (hasDerivAt_rl _ t) _) hs

theorem qC_deriv {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (j : Fin 200) :
    HasDerivWithinAt (fun s => D.qC s j) (D.qC' s j) (Ici s) s :=
  glue_deriv (f := fun k => (D.itm k j).qf) (f' := fun k => (D.itm k j).qf')
    (fun _ _ t => HasDerivAt.div_const (hasDerivAt_rl _ t) _) hs

theorem VC_deriv {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (i c : Fin 200 ⊕ Fin 200) :
    HasDerivWithinAt (fun s => D.VC s i c) (D.VC' s i c) (Ici s) s := by
  rcases i with j | j
  · exact glue_deriv (f := fun k => ent (D.row k j).u (pos j c)) (f' := fun k => ent' (D.row k j).u (pos j c))
      (fun _ _ t => ent_deriv _ _ t) hs
  · exact glue_deriv (f := fun k => ent (D.row k j).v (pos j c)) (f' := fun k => ent' (D.row k j).v (pos j c))
      (fun _ _ t => ent_deriv _ _ t) hs

variable {s : ℝ}

/-- The inequalities at time `s`. -/
theorem fact (hs : s ∈ Icc (0 : ℝ) 1) (j : Fin 200) :
    Facts (D.zC s j) ((D.itm (pc s) j).zf' (lt s)) (D.qC s j) ((D.itm (pc s) j).qf' (lt s))
      ((D.itm (pc s) j).gf (lt s)) ((D.itm (pc s) j).af (lt s)) ((D.itm (pc s) j).bf (lt s))
      ((D.itm (pc s) j).yf (lt s)) (D.zC s (prev j)) (D.qC s (prev j)) ((D.itm (pc s) (prev j)).gf (lt s)) :=
  facts (pc_lt s) j (lt_mem hs)

theorem in_range (hs : s ∈ Icc (0 : ℝ) 1) : InRange (D.zC s) (D.qC s) :=
  ⟨fun j => (D.fact hs j).z_mem.1, fun j => (D.fact hs j).z_mem.2, fun j => (D.fact hs j).q_mem.1,
    fun j => (D.fact hs j).q_mem.2⟩

theorem z_defect (hs : s ∈ Ico (0 : ℝ) 1) (j : Fin 200) :
    |D.zC' s j / D.zC s j - tau * rhs prev (D.zC s) (D.qC s) (.inl j)| ≤ 1 / 10 ^ 13 := by
  have hs := Ico_subset_Icc_self hs
  exact (D.fact hs j).z_defect (D.fact hs (prev j)).z_mem.1 (D.fact hs (prev j)).q_mem.1

theorem q_defect (hs : s ∈ Ico (0 : ℝ) 1) (j : Fin 200) :
    |20 * (D.qC' s j / D.qC s j) - tau * rhs prev (D.zC s) (D.qC s) (.inr j)| ≤ 1 / 10 ^ 13 :=
  (D.fact (Ico_subset_Icc_self hs) j).q_defect

theorem speed (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 200 ⊕ Fin 200) : |rhs prev (D.zC s) (D.qC s) i| ≤ 3 / 2 := by
  rcases i with j | j
  · exact (D.fact hs j).speed_z (D.fact hs (prev j)).g_near
  · exact (D.fact hs j).speed_q

theorem growth_rate (hs : s ∈ Ico (0 : ℝ) 1) (j : Fin 200) :
    tau * (m * (21 / 20 / (D.qC s (prev j) * D.zC s (prev j)) - 1 / D.zC s j)) ≤ 8 / 5 := by
  have hs := Ico_subset_Icc_self hs
  have h := D.fact hs (prev j)
  exact (D.fact hs j).growth_rate (mul_pos h.q_pos h.z_pos) h.g_near

theorem zC_ends (j : Fin 200) : D.zC 1 j = (D.itm 7 j).zf 1 ∧ D.zC 0 j = (D.itm 0 j).zf 0 ∧
    D.qC 1 j = (D.itm 7 j).qf 1 ∧ D.qC 0 j = (D.itm 0 j).qf 0 := by
  simp only [zC, qC, glue, pc_one, pc_zero, and_self]

theorem z_close (j : Fin 200) : |D.zC 1 j - D.zC 0 (prev j)| ≤ 5 / 10 ^ 15 := by
  rw [(D.zC_ends j).1, (D.zC_ends _).2.1]; exact (itm_close j).1.trans (by norm_num)

theorem q_close (j : Fin 200) : |D.qC 1 j - D.qC 0 (prev j)| ≤ 4 / 10 ^ 15 := by
  rw [(D.zC_ends j).2.2.1, (D.zC_ends _).2.2.2]; exact (itm_close j).2

theorem VC_zero : D.VC 0 = 1 := by
  have hst : ∀ j, D.st 0 j = (O + 2 ^ 36, O + 2 ^ 36 * 2 ^ 104) := fun j => by
    unfold st
    rw [getD_get _ _ (by rw [S_len _ (by norm_num)]; exact j.2)]
    simp only [D.S_start, start, List.getElem_replicate]
  have h0 : (0 : ℕ) < 8 := by norm_num
  ext i c
  rcases i with j | j
  · change ent (D.row (pc 0) j).u (pos j c) (lt 0) = _
    rw [pc_zero.1, pc_zero.2, ent_start (row_good h0 j).u_len, (row_ok h0 j).2.1.1, hst, dg_start_one, Matrix.one_apply]
    congr 1
    rcases c with l | l <;> simp [pos, sub_eq_zero, Fin.ext_iff]
  · change ent (D.row (pc 0) j).v (pos j c) (lt 0) = _
    rw [pc_zero.1, pc_zero.2, ent_start (row_good h0 j).v_len, (row_ok h0 j).2.1.2, hst, dg_start_two, Matrix.one_apply]
    congr 1
    rcases c with l | l <;> simp [pos, sub_eq_zero, Fin.ext_iff]

theorem VC_le (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 200 ⊕ Fin 200) : ∑ c, |D.VC s i c| ≤ 26 / 10 := by
  rcases i with j | j
  · refine (sum_pos (F := fun p => |ent (D.row (pc s) j).u p (lt s)|) (fun p hp => ?_) j).trans_le
      (row_sum (pc_lt s) j (lt_mem hs)).1
    rw [(ent_zero _ (by omega) _).1, abs_zero]
  · refine (sum_pos (F := fun p => |ent (D.row (pc s) j).v p (lt s)|) (fun p hp => ?_) j).trans_le
      (row_sum (pc_lt s) j (lt_mem hs)).2
    rw [(ent_zero _ (by omega) _).1, abs_zero]

theorem sum_shift {F : ℕ → ℝ} (hF : ∀ p, 30 ≤ p → F p = 0) :
    ∑ p ∈ Finset.range 32, (if p < 2 then 0 else F (p - 2)) = ∑ p ∈ Finset.range 32, F p := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ _ 31, Finset.sum_range_succ _ 30,
    hF 30 le_rfl, hF 31 (by norm_num)]
  simp

theorem V_defect (hs : s ∈ Ico (0 : ℝ) 1) (i : Fin 200 ⊕ Fin 200) :
    ∑ c, |D.VC' s i c - tau * lin prev (D.zC s) (D.qC s) (fun k => D.VC s k c) i| ≤ 1 / 10 ^ 5 := by
  have hs := Ico_subset_Icc_self hs
  have ht := lt_mem hs
  have hk := pc_lt s
  rcases i with j | j
  · have f := D.fact hs j; have fp := D.fact hs (prev j)
    have g1 := f.a_near; have g2 := fp.g_near
    have n1 := (row_sum (D := D) hk j ht).1
    have n2 := row_sum (D := D) hk (prev j) ht
    have n3 := (row_var (D := D) hk j ht).1
    set x := fun p => ent (D.row (pc s) j).u p (lt s)
    set x' := fun p => ent' (D.row (pc s) j).u p (lt s)
    set u := fun p => ent (D.row (pc s) (prev j)).u p (lt s)
    set v := fun p => ent (D.row (pc s) (prev j)).v p (lt s)
    have zx : ∀ p, 30 ≤ p → x p = 0 := fun p hp => (ent_zero _ hp _).1
    have zx' : ∀ p, 30 ≤ p → x' p = 0 := fun p hp => (ent_zero _ hp _).2
    have zu : ∀ p, 30 ≤ p → u p = 0 := fun p hp => (ent_zero _ hp _).1
    have zv : ∀ p, 30 ≤ p → v p = 0 := fun p hp => (ent_zero _ hp _).1
    set zz := D.zC s j
    set R := D.qC s (prev j) * D.zC s (prev j)
    set a := (D.itm (pc s) j).af (lt s)
    set g := (D.itm (pc s) (prev j)).gf (lt s)
    let w := fun p => 20 * u p + v p
    have zw : ∀ p, 30 ≤ p → w p = 0 := fun p hp => by simp only [w, zu p hp, zv p hp]; norm_num
    let F := fun p => 8 * x' p - tau * (m * ((if p < 2 then 0 else w (p - 2)) / 20 / R - x p / zz))
    have e : ∀ c, D.VC' s (.inl j) c - tau * lin prev (D.zC s) (D.qC s) (fun k => D.VC s k c) (.inl j) = F (pos j c) := by
      intro c
      have := pos_prev zw j c
      simp only [F, ← this]
      change 8 * x' (pos j c) - tau * (m * ((u (pos (prev j) c) + v (pos (prev j) c) / 20) / R - x (pos j c) / zz)) = _
      simp only [w]; ring
    simp only [e]
    rw [sum_pos (F := fun p => |F p|) (fun p hp => by
      simp only [F, zx p (by omega), zx' p (by omega), zw (p - 2) (by omega), ite_self]; simp) j]
    have hw : ∑ p ∈ Finset.range 32, |w p| ≤ 21 * (26 / 10) := by
      calc _ ≤ ∑ p ∈ Finset.range 32, (20 * |u p| + |v p|) := Finset.sum_le_sum fun p _ => by
            refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul]; norm_num
        _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith [n2.1, n2.2]
    refine (sum_near (B := 8 * (13 / 10 ^ 10) * (26 / 10) + 8 * (14 / 10 ^ 10) * (21 * (26 / 10)))
      (H := fun p => 8 * (13 / 10 ^ 10) * |x p| + 8 * (14 / 10 ^ 10) * (if p < 2 then 0 else |w (p - 2)|))
      n3 ?_ fun p => ?_).trans (by norm_num)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_shift (F := fun p => |w p|) fun p hp => by
        rw [zw p hp, abs_zero]]
      exact add_le_add (mul_le_mul_of_nonneg_left n1 (by norm_num)) (mul_le_mul_of_nonneg_left hw (by norm_num))
    · change |F p| ≤ 8 * |x' p + a * x p - g * (if p < 2 then 0 else w (p - 2))| + _
      have ew : (if p < 2 then 0 else |w (p - 2)|) = |if p < 2 then 0 else w (p - 2)| := by split_ifs <;> simp
      simp only [ew, F]
      generalize (if p < 2 then 0 else w (p - 2)) = y
      rw [show 8 * x' p - tau * (m * (y / 20 / R - x p / zz)) = 8 * (x' p + a * x p - g * y) -
        8 * ((a - tau * m / (8 * zz)) * x p) + 8 * ((g - tau * m / (160 * R)) * y) by
          rw [mul_comm 8 zz, mul_comm 160 R, ← div_div, ← div_div]; ring]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add_left (abs_sub _ _) _).trans ?_
      rw [abs_mul 8, abs_mul 8, abs_mul 8, abs_mul (a - _), abs_mul (g - _), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h1 := mul_le_mul_of_nonneg_right g1 (abs_nonneg (x p))
      have h2 := mul_le_mul_of_nonneg_right g2 (abs_nonneg y)
      linarith
  · have f := D.fact hs j
    have g1 := f.b_near; have g2 := f.y_near
    have n1 := row_sum (D := D) hk j ht
    have n3 := (row_var (D := D) hk j ht).2
    set x := fun p => ent (D.row (pc s) j).u p (lt s)
    set y := fun p => ent (D.row (pc s) j).v p (lt s)
    set y' := fun p => ent' (D.row (pc s) j).v p (lt s)
    have zx : ∀ p, 30 ≤ p → x p = 0 := fun p hp => (ent_zero _ hp _).1
    have zy : ∀ p, 30 ≤ p → y p = 0 := fun p hp => (ent_zero _ hp _).1
    have zy' : ∀ p, 30 ≤ p → y' p = 0 := fun p hp => (ent_zero _ hp _).2
    set zz := D.zC s j
    set qq := D.qC s j
    set b := (D.itm (pc s) j).bf (lt s)
    set r := (D.itm (pc s) j).yf (lt s)
    let F := fun p => 8 * y' p - tau * (-c * (y p / qq) - 20 * c * (zz * x p))
    change ∑ d, |F (pos j d)| ≤ _
    rw [sum_pos (F := fun p => |F p|) (fun p hp => by
      simp only [F, zx p (by omega), zy' p (by omega), zy p (by omega)]; simp) j]
    refine (sum_near (B := 8 * (11 / 10 ^ 10) * (26 / 10) + 8 * (1 / 10 ^ 8) * (26 / 10))
      (H := fun p => 8 * (11 / 10 ^ 10) * |y p| + 8 * (1 / 10 ^ 8) * |x p|)
      n3 ?_ fun p => ?_).trans (by norm_num)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left n1.2 (by norm_num)) (mul_le_mul_of_nonneg_left n1.1 (by norm_num))
    · change |F p| ≤ 8 * |y' p + (b * y p + r * x p)| + _
      simp only [F]
      rw [show 8 * y' p - tau * (-c * (y p / qq) - 20 * c * (zz * x p)) = 8 * (y' p + (b * y p + r * x p)) -
        8 * ((b - tau * c / (8 * qq)) * y p) + -(8 * ((r - 20 * tau * c * zz / 8) * x p)) by
          rw [mul_comm 8 qq, ← div_div]; ring]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add_left (abs_sub _ _) _).trans ?_
      rw [abs_neg, abs_mul 8, abs_mul 8, abs_mul 8, abs_mul (b - _), abs_mul (r - _), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h1 := mul_le_mul_of_nonneg_right g1 (abs_nonneg (y p))
      have h2 := mul_le_mul_of_nonneg_right g2 (abs_nonneg (x p))
      linarith

end Data

end SIRS.Unified.Unordered.Counterexample.Cert
