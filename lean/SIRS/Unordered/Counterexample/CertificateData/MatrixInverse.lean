module

public import SIRS.Unordered.Counterexample.CertificateData.MatrixSound

/-!
# The approximate inverse of Newton's matrix

`mA` is the matrix that is stored. `mV` and `mw` are the derivative and the speed at the end of the step,
rounded as in `MatrixCheck`.
-/

@[expose] public section

open Finset

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-- The number of an unknown. -/
def ix : (Fin 200 ⊕ Fin 200) ⊕ Unit → ℕ
  | .inl (.inl j) => j
  | .inl (.inr j) => 200 + j
  | .inr _ => 400

theorem ix_lt (i) : ix i < 401 := by rcases i with (j | j) | j <;> simp only [ix] <;> omega

theorem ix_inj {i k} (h : ix i = ix k) : i = k := by
  rcases i with (j | j) | j <;> rcases k with (l | l) | l <;> simp only [ix] at h <;> try first | omega | rfl
  · rw [Fin.ext h]
  · rw [Fin.ext (by omega : (j : ℕ) = l)]

noncomputable def mA (R : List MItem) (e : ℕ) : Matrix ((Fin 200 ⊕ Fin 200) ⊕ Unit) ((Fin 200 ⊕ Fin 200) ⊕ Unit) ℝ
  | i, .inl (.inl j) => (aD (R.getD j z₀).a (ix i) : ℝ) / 2 ^ 13
  | i, .inl (.inr j) => (aD (R.getD j z₀).b (ix i) : ℝ) / 2 ^ 13
  | i, .inr _ => (aD e (ix i) : ℝ) / 2 ^ 13

/-- The phase is fixed by pair `199`. -/
noncomputable def phase (c : Fin 200 ⊕ Fin 200) : ℝ := if c = .inl 199 then 1 else 0

noncomputable def vx (N p : ℕ) : ℝ := if p < 30 then (vh N p : ℝ) / 2 ^ 24 else 0

noncomputable def mV (R : List MItem) : Matrix (Fin 200 ⊕ Fin 200) (Fin 200 ⊕ Fin 200) ℝ
  | .inl j, c => vx (R.getD j z₀).u (pos j c)
  | .inr j, c => vx (R.getD j z₀).v (pos j c)

noncomputable def mw (w : List WItem) : Fin 200 ⊕ Fin 200 → ℝ
  | .inl j => (wI (w.getD j y₀).w : ℝ) / 2 ^ 18
  | .inr j => (wI (w.getD j y₀).w' : ℝ) / 2 ^ 18

/-- A column of the derivative meets only `15` pairs. -/
theorem sum_band {F : Fin 200 → ℕ → ℝ} (hF : ∀ j p, 30 ≤ p → F j p = 0) (l : Fin 200) (κ : ℕ) :
    ∑ j : Fin 200, F j (2 * ((j - l : Fin 200) : ℕ) + κ) = ∑ d ∈ range 15, F (l + Fin.ofNat 200 d) (2 * d + κ) := by
  rw [← Equiv.sum_comp (Equiv.addLeft l)]
  have h : ∀ d : Fin 200, F (Equiv.addLeft l d) (2 * ((Equiv.addLeft l d - l : Fin 200) : ℕ) + κ) =
      (fun d : ℕ => F (l + Fin.ofNat 200 d) (2 * d + κ)) d := fun d => by
    have : Fin.ofNat 200 (d : ℕ) = d := Fin.ext (Nat.mod_eq_of_lt d.2)
    simp only [Equiv.coe_addLeft, add_sub_cancel_left, this]
  rw [sum_congr rfl fun d _ => h d, Fin.sum_univ_eq_sum_range (fun d : ℕ => F (l + Fin.ofNat 200 d) (2 * d + κ)) 200]
  exact (sum_subset (range_subset_range.2 (by norm_num)) fun d _ hd => hF _ _ (by simp at hd; omega)).symm

theorem getD_twice {R : List MItem} (hR : R.length = 200) (l : Fin 200) {d : ℕ} (hd : d < 200) :
    ((R ++ R).drop l).getD d z₀ = R.getD ((l + Fin.ofNat 200 d : Fin 200) : ℕ) z₀ := by
  have hl := l.2
  have e : ((l + Fin.ofNat 200 d : Fin 200) : ℕ) = if (l : ℕ) + d < 200 then (l : ℕ) + d else l + d - 200 := by
    rw [Fin.val_add]; change ((l : ℕ) + d % 200) % 200 = _
    split_ifs <;> omega
  simp only [List.getD, List.getElem?_drop, e]
  split_ifs with h
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), hR]

variable {R : List MItem} {w : List WItem} {e ce : ℕ}

/-- The check, sorted. -/
structure MOk (R : List MItem) (w : List WItem) (e ce : ℕ) : Prop where
  cols : ∀ l : Fin 200, colOk e l (R.getD ((l + 1 : Fin 200) : ℕ) z₀) ((R ++ R).drop l) = true
  bounds : ∀ j : Fin 200, boundOk (R.getD j z₀) (w.getD j y₀) = true
  len : w.length = 200
  last : digOk 48 19 401 e = true
  last' : mxOk 48 401 (aI e) ce = true
  sum : sumC w + ce ≤ 3600 * 2 ^ 13
  speed : l1W w ≤ 2 ^ 26
  colw : mxOk 48 401 (2 ^ 31 * (2 ^ 48) ^ 400 - combW R w) (2 ^ 31 / 50) = true

theorem mok (hR : R.length = 200) (h : matrixOk R w e ce = true) : MOk R w e ce := by
  simp only [matrixOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨l1, h2⟩ := all2_sound h2
  refine ⟨fun l => ?_, fun j => ?_, by omega, h3, h4, h5, h6, h7⟩
  · have := cols_sound h1 l l.2
    rw [zero_add] at this
    have e := getD_twice hR l (d := 1) (by norm_num)
    rw [show l + Fin.ofNat 200 1 = l + 1 from rfl] at e
    rw [← e]
    have e' : ((R ++ R).drop l).getD 1 z₀ = (R ++ R).getD (l + 1) z₀ := by simp [List.getD, List.getElem?_drop]
    rw [e']; exact this
  · have := h2 j (by omega) (by omega)
    rwa [getD_get _ _ (by omega), getD_get _ _ (by omega)]

namespace MOk

variable (h : MOk R w e ce)
include h

theorem dig (j : Fin 200) : digOk 48 19 401 (R.getD j z₀).a = true ∧ digOk 48 19 401 (R.getD j z₀).b = true := by
  have := h.bounds j; simp only [boundOk, Bool.and_eq_true] at this; exact ⟨this.1, this.2.1⟩

theorem c_le (j : Fin 200) : (w.getD j y₀).c + (w.getD j y₀).c' + ce ≤ 3600 * 2 ^ 13 := by
  have h1 := h.sum; rw [sumC_eq, h.len] at h1
  have := single_le_sum (f := fun d => (w.getD d y₀).c + (w.getD d y₀).c') (fun _ _ => Nat.zero_le _) (mem_range.2 j.2)
  omega

theorem entry (j : Fin 200) {i : ℕ} (hi : i < 401) :
    |aD (R.getD j z₀).a i| ≤ (w.getD j y₀).c ∧ |aD (R.getD j z₀).b i| ≤ (w.getD j y₀).c' := by
  have hc := h.c_le j
  have hb := h.bounds j; simp only [boundOk, Bool.and_eq_true] at hb
  have d := h.dig j
  have s : (2 : ℤ) ^ 18 < 2 ^ (48 - 2) := by norm_num
  have s' : 3600 * 2 ^ 13 < 2 ^ (48 - 2) := by norm_num
  exact ⟨mx_sound (by norm_num) (by omega) (fun p hp => (aD_le d.1 hp).trans_lt s) (aI_col d.1) hb.2.2.1 i hi,
    mx_sound (by norm_num) (by omega) (fun p hp => (aD_le d.2 hp).trans_lt s) (aI_col d.2) hb.2.2.2 i hi⟩

theorem entry_last {i : ℕ} (hi : i < 401) : |aD e i| ≤ ce := by
  have hc := h.c_le 0
  have s : (2 : ℤ) ^ 18 < 2 ^ (48 - 2) := by norm_num
  have s' : 3600 * 2 ^ 13 < 2 ^ (48 - 2) := by norm_num
  exact mx_sound (by norm_num) (by omega) (fun p hp => (aD_le h.last hp).trans_lt s) (aI_col h.last) h.last' i hi

theorem A_le (i) : ∑ k, |mA R e i k| ≤ 3600 := by
  have h1 := h.sum; rw [sumC_eq, h.len] at h1
  have b1 : ∀ (x : ℤ) (c : ℕ), |x| ≤ c → |(x : ℝ) / 2 ^ 13| ≤ (c : ℝ) / 2 ^ 13 := fun x c hx => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 13)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hx) (by positivity)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mA, univ_unique, sum_singleton]
  have a := sum_le_sum fun j (_ : j ∈ univ) => b1 _ _ (h.entry j (ix_lt i)).1
  have b := sum_le_sum fun j (_ : j ∈ univ) => b1 _ _ (h.entry j (ix_lt i)).2
  have c := b1 _ _ (h.entry_last (ix_lt i))
  refine (add_le_add (add_le_add a b) c).trans ?_
  rw [← sum_add_distrib, Fin.sum_univ_eq_sum_range (fun d => ((w.getD d y₀).c : ℝ) / 2 ^ 13 + ((w.getD d y₀).c' : ℝ) / 2 ^ 13)]
  simp only [← add_div]
  rw [← sum_div, ← add_div, div_le_iff₀ (by positivity)]
  exact_mod_cast h1

omit h in
theorem prev_ite (f : Fin 200 → ℝ) (l : Fin 200) : ∑ j, f j * (if prev j = l then 1 else 0) = f (l + 1) := by
  rw [sum_eq_single (l + 1)]
  · simp [prev]
  · intro j _ hj
    rw [ite_eq_right, mul_zero]
    rintro rfl; exact hj (by simp [prev])
  · simp

/-- What `mxOk` says about a column of the derivative, in the order of the digits. -/
theorem col (hR : R.length = 200) (l : Fin 200) {i : ℕ} (hi : i < 401) :
    |(if i = l then (2 : ℤ) ^ 37 else 0) - (∑ d ∈ range 15, (aD (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).a i *
      vh (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).u (2 * d + 0) + aD (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).b i *
      vh (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).v (2 * d + 0)) - 2 ^ 24 * aD (R.getD (l + 1 : Fin 200) z₀).a i +
      (if (l : ℕ) = 199 then 2 ^ 24 else 0) * aD e i)| ≤ ((2 ^ 37 / 4010 : ℕ) : ℤ) ∧
    |(if i = 200 + l then (2 : ℤ) ^ 37 else 0) - (∑ d ∈ range 15, (aD (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).a i *
      vh (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).u (2 * d + 1) + aD (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).b i *
      vh (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).v (2 * d + 1)) - 2 ^ 24 * aD (R.getD (l + 1 : Fin 200) z₀).b i +
      0 * aD e i)| ≤ ((2 ^ 37 / 4010 : ℕ) : ℤ) := by
  have hL : 15 ≤ ((R ++ R).drop l).length := by simp only [List.length_drop, List.length_append, hR]; omega
  have hg : ∀ d ∈ range 15, ((R ++ R).drop l).getD d z₀ = R.getD (l + Fin.ofNat 200 d : Fin 200) z₀ := fun d hd =>
    getD_twice hR l (by simp at hd; omega)
  have hc := h.cols l
  simp only [colOk, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have h1 : ((l1 15 0 ((R ++ R).drop l) : ℕ) : ℤ) ≤ 2 ^ 27 := by exact_mod_cast h1
  have h2 : ((l1 15 1 ((R ++ R).drop l) : ℕ) : ℤ) ≤ 2 ^ 27 := by exact_mod_cast h2
  rw [l1_eq _ _ _ hL, sum_congr rfl fun d hd => by rw [hg d hd]] at h1 h2
  rw [comb_eq _ _ _ hL, sum_congr rfl fun d hd => by rw [hg d hd]] at h3 h4
  have h4' := h4
  rw [← add_zero (_ - 2 ^ 24 * _), ← zero_mul (aI e)] at h4'
  have hl := l.2
  exact ⟨col_sound (k := 37) (fun d _ => (h.dig _).1) (fun d _ => (h.dig _).2) (h.dig _).1 h.last le_rfl
      (by split_ifs <;> norm_num) (by omega) (by norm_num) h1 (by norm_num) h3 i hi,
    col_sound (k := 37) (fun d _ => (h.dig _).1) (fun d _ => (h.dig _).2) (h.dig _).2 h.last le_rfl
      (by norm_num) (by omega) (by norm_num) h2 (by norm_num) h4' i hi⟩

theorem colw_le (hR : R.length = 200) {i : ℕ} (hi : i < 401) :
    |(if i = 400 then (2 : ℤ) ^ 31 else 0) - ∑ d ∈ range 200, (aD (R.getD d z₀).a i * wI (w.getD d y₀).w +
      aD (R.getD d z₀).b i * wI (w.getD d y₀).w')| ≤ ((2 ^ 31 / 50 : ℕ) : ℤ) := by
  have h1 : ((l1W w : ℕ) : ℤ) ≤ 2 ^ 26 := by exact_mod_cast h.speed
  have h2 := h.colw
  rw [l1W_eq, h.len] at h1
  rw [combW_eq _ _ (by rw [hR, h.len]), hR, ← sub_zero (∑ d ∈ range 200, _), ← zero_mul (aI e), ← add_zero (_ - 0 * aI e),
    ← zero_mul (aI e)] at h2
  have := col_sound (k := 31) (fun d hd => (h.dig ⟨d, hd⟩).1) (fun d hd => (h.dig ⟨d, hd⟩).2) h.last h.last (by norm_num)
      (by norm_num) (by omega) (by norm_num) (h1.trans (by norm_num)) (by norm_num) h2 i hi
  simpa using this

end MOk

/-- From the integers to the entries of the matrix. -/
theorem scale {x : ℤ} {y : ℝ} {k c : ℕ} {b : ℝ} (h : |x| ≤ (c : ℤ)) (e : y = (x : ℝ) / 2 ^ k) (hb : (c : ℝ) / 2 ^ k ≤ b) :
    |y| ≤ b := by
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans hb

theorem vx_mul (x : ℤ) (N p : ℕ) (hp : p < 30) : (x : ℝ) / 2 ^ 13 * vx N p = ((x * vh N p : ℤ) : ℝ) / 2 ^ 37 := by
  rw [vx, ite_eq_left hp]; push_cast; ring

theorem vx_zero (N : ℕ) {p : ℕ} (hp : 30 ≤ p) : vx N p = 0 := ite_eq_right (by omega)

variable (h : MOk R w e ce) (hR : R.length = 200)
include h hR

theorem near_one (i) : ∑ c, |(1 - mA R e * newtonMatrix prev (mV R) (mw w) phase) i c| ≤ 400 * (1 / 4010) + 1 / 50 := by
  have hi := ix_lt i
  have i1 : ∀ l, ix (.inl (.inl l)) = l := fun _ => rfl
  have i2 : ∀ l, ix (.inl (.inr l)) = 200 + l := fun _ => rfl
  have i3 : ix (.inr ()) = 400 := rfl
  have band : ∀ (l : Fin 200) (κ : ℕ), κ < 2 →
      ∑ j : Fin 200, (aD (R.getD j z₀).a (ix i) : ℝ) / 2 ^ 13 * vx (R.getD j z₀).u (2 * ((j - l : Fin 200) : ℕ) + κ) +
      ∑ j : Fin 200, (aD (R.getD j z₀).b (ix i) : ℝ) / 2 ^ 13 * vx (R.getD j z₀).v (2 * ((j - l : Fin 200) : ℕ) + κ) =
      ((∑ d ∈ range 15, (aD (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).a (ix i) *
      vh (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).u (2 * d + κ) + aD (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).b (ix i) *
      vh (R.getD (l + Fin.ofNat 200 d : Fin 200) z₀).v (2 * d + κ)) : ℤ) : ℝ) / 2 ^ 37 := fun l κ hκ => by
    rw [sum_band (F := fun j p => (aD (R.getD j z₀).a (ix i) : ℝ) / 2 ^ 13 * vx (R.getD j z₀).u p)
        (fun j p hp => by rw [vx_zero _ hp, mul_zero]),
      sum_band (F := fun j p => (aD (R.getD j z₀).b (ix i) : ℝ) / 2 ^ 13 * vx (R.getD j z₀).v p)
        (fun j p hp => by rw [vx_zero _ hp, mul_zero]), ← sum_add_distrib, Int.cast_sum, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hd := mem_range.1 hd
    rw [vx_mul _ _ _ (by omega), vx_mul _ _ _ (by omega), ← add_div, Int.cast_add]
  have one : ∀ k, (1 : Matrix ((Fin 200 ⊕ Fin 200) ⊕ Unit) ((Fin 200 ⊕ Fin 200) ⊕ Unit) ℝ) i k =
      if ix i = ix k then 1 else 0 := fun k => by
    rw [Matrix.one_apply]
    by_cases hk : i = k
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right fun h => hk (ix_inj h)]
  have hl : ∀ l : Fin 200, |(1 - mA R e * newtonMatrix prev (mV R) (mw w) phase) i (.inl (.inl l))| ≤ 1 / 4010 := fun l => by
    refine scale (k := 37) (h.col hR l hi).1 ?_ (by norm_num)
    have b := band l 0 (by norm_num)
    rw [Matrix.sub_apply, one, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [newtonMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.of_apply, mA, mV,
      univ_unique, sum_singleton, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq, ite_false, sub_zero, mul_sub,
      sum_sub_distrib, MOk.prev_ite, pos, phase, i1]
    simp only [add_zero] at b ⊢
    rw [sub_add_eq_add_sub, b]
    have h199 : (l = 199) = ((l : ℕ) = 199) := propext Fin.ext_iff
    simp only [h199]
    push_cast
    split_ifs <;> ring
  have hr : ∀ l : Fin 200, |(1 - mA R e * newtonMatrix prev (mV R) (mw w) phase) i (.inl (.inr l))| ≤ 1 / 4010 := fun l => by
    refine scale (k := 37) (h.col hR l hi).2 ?_ (by norm_num)
    have b := band l 1 (by norm_num)
    rw [Matrix.sub_apply, one, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [newtonMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.of_apply, mA, mV,
      univ_unique, sum_singleton, Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq, ite_false, sub_zero, mul_sub,
      sum_sub_distrib, MOk.prev_ite, pos, phase, i2]
    rw [← add_sub_assoc, b]
    push_cast
    split_ifs <;> ring
  have hu : |(1 - mA R e * newtonMatrix prev (mV R) (mw w) phase) i (.inr ())| ≤ 1 / 50 := by
    refine scale (k := 31) (h.colw_le hR hi) ?_ (by norm_num)
    rw [Matrix.sub_apply, one, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [newtonMatrix, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, mA, mw,
      univ_unique, sum_singleton, i3, Matrix.zero_apply, mul_zero, add_zero]
    rw [← sum_add_distrib, Fin.sum_univ_eq_sum_range (fun d => (aD (R.getD d z₀).a (ix i) : ℝ) / 2 ^ 13 * ((wI (w.getD d y₀).w : ℝ) / 2 ^ 18) +
      (aD (R.getD d z₀).b (ix i) : ℝ) / 2 ^ 13 * ((wI (w.getD d y₀).w' : ℝ) / 2 ^ 18)), Int.cast_sub, Int.cast_sum, sub_div, sum_div]
    congr 1
    · split_ifs <;> norm_num
    · exact sum_congr rfl fun d _ => by push_cast; ring
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [univ_unique, sum_singleton]
  have a := sum_le_card_nsmul univ _ _ fun l _ => hl l
  have b := sum_le_card_nsmul univ _ _ fun l _ => hr l
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at a b
  refine (add_le_add (add_le_add a b) hu).trans (by norm_num)

end SIRS.Unified.Unordered.Counterexample.Cert
