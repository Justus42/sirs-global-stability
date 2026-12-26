module

public import SIRS.AgeGroups.Statement

@[expose] public section

/-!
# At most three age groups: at most one equilibrium with infection

Let `s` and `s'` be two equilibria with infection in every group and `e i`, `e' i` the new infections in group
`i`. Let `p` be the group with the largest ratio `e' i / e i` and `m` the one with the smallest. The contacts
average these ratios. Hence in group `p` there are at least as many susceptible people in `s'` as in `s`, and in
group `m` at most as many. If the equilibria differ, the ratio is above `1` in `p` and below `1` in `m`. Then
neither `p` nor `m` is the first group, and `p` and `m` are not neighbours. So there are at least four groups.
-/

open Set

namespace SIRS.AgeGroups

/-- Induction over the groups, from the youngest to the oldest. -/
theorem group_induction {n : ℕ} {Q : Fin n → Prop}
    (h : ∀ i : Fin n, (∀ _ : i.val ≠ 0, Q ⟨i.val - 1, by omega⟩) → Q i) (i : Fin n) : Q i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact h _ fun h0 => absurd rfl h0
  | succ k ih => exact h _ fun _ => ih (by omega)

theorem before_zero {n : ℕ} (a : ℝ) (x : Fin n → ℝ) {i : Fin n} (h : i.val = 0) : before a x i = a :=
  dite_eq_left h

theorem before_pos {n : ℕ} (a : ℝ) (x : Fin n → ℝ) {i : Fin n} (h : i.val ≠ 0) :
    before a x i = x ⟨i.val - 1, by omega⟩ := dite_eq_right h

/-- An inequality for all groups holds for the groups before. -/
theorem before_le {n : ℕ} {a b : ℝ} {x y : Fin n → ℝ} {i : Fin n} (h0 : a ≤ b)
    (h : ∀ _ : i.val ≠ 0, x ⟨i.val - 1, by omega⟩ ≤ y ⟨i.val - 1, by omega⟩) :
    before a x i ≤ before b y i := by
  by_cases hi : i.val = 0
  · rwa [before_zero _ _ hi, before_zero _ _ hi]
  · rw [before_pos _ _ hi, before_pos _ _ hi]
    exact h hi

theorem before_sub {n : ℕ} (a b : ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    before a x i - before b y i = before (a - b) (fun j => x j - y j) i := by
  by_cases hi : i.val = 0
  · simp only [before_zero _ _ hi]
  · simp only [before_pos _ _ hi]

theorem before_mul {n : ℕ} (c a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    c * before a x i = before (c * a) (fun j => c * x j) i := by
  by_cases hi : i.val = 0
  · simp only [before_zero _ _ hi]
  · simp only [before_pos _ _ hi]

section Compare

variable {n : ℕ} {d k E D : Fin n → ℝ}

/-- Fewer new infections everywhere: more susceptible people everywhere. -/
theorem nonneg_of_nonpos (hd : ∀ i, 0 < d i) (hk : ∀ i, 0 < k i)
    (h : ∀ i, d i * before 0 D i = k i * D i + E i) (hE : ∀ i, E i ≤ 0) (i : Fin n) : 0 ≤ D i := by
  induction i using group_induction with
  | h i ih =>
    have h1 : 0 ≤ before 0 D i := by
      by_cases hi : i.val = 0
      · rw [before_zero _ _ hi]
      · rw [before_pos _ _ hi]
        exact ih hi
    have h2 : 0 ≤ k i * D i := by linarith [h i, hE i, mul_nonneg (hd i).le h1]
    exact nonneg_of_mul_nonneg_right h2 (hk i)

/-- If in addition there are not more susceptible people in group `m`, then nothing changes there. -/
theorem eq_zero_of_nonpos (hd : ∀ i, 0 < d i) (hk : ∀ i, 0 < k i)
    (h : ∀ i, d i * before 0 D i = k i * D i + E i) (hE : ∀ i, E i ≤ 0) {m : Fin n} (hm : D m ≤ 0) :
    E m = 0 := by
  have h0 := nonneg_of_nonpos hd hk h hE
  have h1 : 0 ≤ before 0 D m := by
    by_cases hi : m.val = 0
    · rw [before_zero _ _ hi]
    · rw [before_pos _ _ hi]
      exact h0 _
  have h2 := mul_nonneg (hd m).le h1
  have h3 := mul_nonpos_of_nonneg_of_nonpos (hk m).le hm
  linarith [h m, hE m]

/-- With at most three groups the signs of `E` and `D` in the groups `p` and `m` do not fit together. -/
theorem no_signs (hn : n ≤ 3) (hd : ∀ i, 0 < d i) (hk : ∀ i, 0 < k i)
    (h : ∀ i, d i * before 0 D i = k i * D i + E i) {p m : Fin n} (hp : 0 ≤ D p) (hm : D m ≤ 0)
    (hEp : 0 < E p) (hEm : E m < 0) : False := by
  have hp1 := mul_nonneg (hk p).le hp
  have hm1 := mul_nonpos_of_nonneg_of_nonpos (hk m).le hm
  have p0 : p.val ≠ 0 := fun h0 => by
    have := h p
    rw [before_zero _ _ h0] at this
    linarith
  have m0 : m.val ≠ 0 := fun h0 => by
    have := h m
    rw [before_zero _ _ h0] at this
    linarith
  have hne : p.val ≠ m.val := fun h0 => by
    rw [Fin.ext h0] at hEp
    linarith
  rcases (by omega : p.val = m.val - 1 ∨ m.val = p.val - 1) with h0 | h0
  · have h1 := h m
    rw [before_pos _ _ m0, show (⟨m.val - 1, by omega⟩ : Fin n) = p from Fin.ext h0.symm] at h1
    linarith [mul_nonneg (hd m).le hp]
  · have h1 := h p
    rw [before_pos _ _ p0, show (⟨p.val - 1, by omega⟩ : Fin n) = m from Fin.ext h0.symm] at h1
    linarith [mul_nonpos_of_nonneg_of_nonpos (hd p).le hm]

end Compare

namespace Params

variable {n : ℕ} {P : Params n}

theorem Valid.leave_pos (hP : P.Valid) (i : Fin n) : 0 < P.ρ i + P.μ i := by
  rw [← hP.balance i]
  refine div_pos ?_ (hP.N_pos i)
  by_cases hi : i.val = 0
  · rw [before_zero _ _ hi]
    exact hP.births_pos
  · rw [before_pos _ _ hi]
    exact mul_pos (hP.ρ_pos _ (by simp only; omega)) (hP.N_pos _)

/-- The inflow from the group before, written with the rate of leaving the group. -/
theorem Valid.inflow (hP : P.Valid) (a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    before (a * P.births) (fun j => P.ρ j * P.N j * x j) i / P.N i
      = (P.ρ i + P.μ i) * before a x i := by
  rw [← hP.balance i]
  by_cases hi : i.val = 0
  · simp only [before_zero _ _ hi]
    ring
  · simp only [before_pos _ _ hi]
    ring

/-- The equations of an equilibrium with lifelong immunity. -/
theorem IsEquilibrium.eqs (hP : P.Valid) (hL : P.Lifelong) {s : State n} (hs : P.IsEquilibrium s) (i : Fin n) :
    (P.ρ i + P.μ i) * before (1 - P.φ) s.1 i = (P.ρ i + P.μ i + P.θ i) * s.1 i + P.force s.2 i * s.1 i ∧
      (P.ρ i + P.μ i) * before 0 s.2 i + P.force s.2 i * s.1 i = (P.ρ i + P.μ i + P.γ i) * s.2 i := by
  have h1 := congrFun (congrArg Prod.fst hs) i
  have h2 := congrFun (congrArg Prod.snd hs) i
  simp only [field, hP.inflow, hL i, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1 h2
  have h3 := hP.inflow 0 s.2 i
  rw [zero_mul] at h3
  rw [h3] at h2
  constructor <;> linarith

theorem Valid.weight_nonneg (hP : P.Valid) (i j : Fin n) : 0 ≤ P.lam i j * (P.N j / P.N i) :=
  mul_nonneg (hP.lam_nonneg i j) (div_pos (hP.N_pos j) (hP.N_pos i)).le

theorem Valid.force_nonneg (hP : P.Valid) {I : Fin n → ℝ} (hI : ∀ i, 0 ≤ I i) (i : Fin n) : 0 ≤ P.force I i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hP.weight_nonneg i j) (hI j)

theorem Valid.force_le (hP : P.Valid) {I I' : Fin n → ℝ} {c c' : ℝ} (h : ∀ i, c * I i ≤ c' * I' i) (i : Fin n) :
    c * P.force I i ≤ c' * P.force I' i := by
  simp only [force, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := mul_le_mul_of_nonneg_left (h j) (hP.weight_nonneg i j)
  linarith

/-- Whether people of group `i` can be infected depends only on the contacts. -/
theorem Valid.force_eq_zero (hP : P.Valid) {I I' : Fin n → ℝ} (hI : ∀ i, 0 < I i) {i : Fin n}
    (h : P.force I i = 0) : P.force I' i = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hP.weight_nonneg i j) (hI j).le).1 h j hj
  rw [(mul_eq_zero.1 h1).resolve_right (hI j).ne', zero_mul]

/-- If new infections satisfy an inequality, so do the infective. -/
theorem Valid.infective_le (hP : P.Valid) (hL : P.Lifelong) {s s' : State n} (hs : P.IsEquilibrium s)
    (hs' : P.IsEquilibrium s') {c c' : ℝ}
    (h : ∀ i, c * (P.force s.2 i * s.1 i) ≤ c' * (P.force s'.2 i * s'.1 i)) (i : Fin n) :
    c * s.2 i ≤ c' * s'.2 i := by
  induction i using group_induction with
  | h i ih =>
    have hd := hP.leave_pos i
    have h1 := (hs.eqs hP hL i).2
    have h2 := (hs'.eqs hP hL i).2
    have h3 : c * before 0 s.2 i ≤ c' * before 0 s'.2 i := by
      rw [before_mul, before_mul]
      exact before_le (by simp) ih
    have h4 := mul_le_mul_of_nonneg_left h3 hd.le
    have hg : 0 < P.ρ i + P.μ i + P.γ i := by linarith [hP.γ_nonneg i]
    refine le_of_mul_le_mul_left ?_ hg
    linear_combination h4 + h i - c * h1 + c' * h2

/-- In an equilibrium with infection there are susceptible people in every group. -/
theorem Valid.susceptible_pos (hP : P.Valid) (hL : P.Lifelong) {s : State n} (hs : P.IsEquilibrium s)
    (hI : ∀ i, 0 < s.2 i) (i : Fin n) : 0 < s.1 i := by
  have hk : ∀ i, 0 < P.ρ i + P.μ i + P.θ i + P.force s.2 i := fun i => by
    linarith [hP.leave_pos i, hP.θ_nonneg i, hP.force_nonneg (fun i => (hI i).le) i]
  have hφ : P.φ ≠ 1 := fun h => by
    have h0 : ∀ i, s.1 i = 0 := fun i => by
      induction i using group_induction with
      | h i ih =>
        have h1 := (hs.eqs hP hL i).1
        have h2 : before (1 - P.φ) s.1 i = 0 := by
          by_cases hi : i.val = 0
          · rw [before_zero _ _ hi, h, sub_self]
          · rw [before_pos _ _ hi]
            exact ih hi
        rw [h2, mul_zero, ← add_mul] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left (hk i).ne'
    have h3 := hP.infective_le hL hs hs (c := 1) (c' := 0) (fun i => by simp [h0 i]) i
    linarith [hI i]
  induction i using group_induction with
  | h i ih =>
    have h1 := (hs.eqs hP hL i).1
    have h2 : 0 < before (1 - P.φ) s.1 i := by
      by_cases hi : i.val = 0
      · rw [before_zero _ _ hi]
        exact sub_pos.2 (lt_of_le_of_ne hP.φ_mem.2 hφ)
      · rw [before_pos _ _ hi]
        exact ih hi
    have h3 := mul_pos (hP.leave_pos i) h2
    rw [h1, ← add_mul] at h3
    exact (pos_iff_pos_of_mul_pos h3).1 (hk i)

end Params

open SIRS.AgeGroups.Params in
/-- **(a) At most three groups: at most one equilibrium** with infection in every group. -/
theorem at_most_three : AtMostThreeTheorem := by
  intro n hn P hP hL s s' hs hs' hI hI'
  have hS := hP.susceptible_pos hL hs hI
  have hS' := hP.susceptible_pos hL hs' hI'
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e = fun i => P.force s.2 i * s.1 i := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : Fin n → ℝ, e' = fun i => P.force s'.2 i * s'.1 i := ⟨_, rfl⟩
  have hei : ∀ i, P.force s.2 i * s.1 i = e i := fun i => (congrFun he i).symm
  have hei' : ∀ i, P.force s'.2 i * s'.1 i = e' i := fun i => (congrFun he' i).symm
  have hJ := hP.force_nonneg fun i => (hI i).le
  have he0 : ∀ i, 0 ≤ e i := fun i => hei i ▸ mul_nonneg (hJ i) (hS i).le
  have hee : ∀ i, ¬ 0 < e i → e i = 0 ∧ e' i = 0 := fun i h => by
    have h1 : e i = 0 := le_antisymm (not_lt.1 h) (he0 i)
    have h2 := (mul_eq_zero.1 ((hei i).trans h1)).resolve_right (hS i).ne'
    exact ⟨h1, by rw [← hei' i, hP.force_eq_zero hI h2, zero_mul]⟩
  -- the differences of the susceptible and of the new infections
  have hd := hP.leave_pos
  have hk : ∀ i, 0 < P.ρ i + P.μ i + P.θ i := fun i => by linarith [hd i, hP.θ_nonneg i]
  have hD : ∀ i, (P.ρ i + P.μ i) * before 0 (fun j => s'.1 j - s.1 j) i
      = (P.ρ i + P.μ i + P.θ i) * (s'.1 i - s.1 i) + (e' i - e i) := fun i => by
    have h1 := (hs.eqs hP hL i).1
    have h2 := (hs'.eqs hP hL i).1
    have h3 := before_sub (1 - P.φ) (1 - P.φ) s'.1 s.1 i
    rw [sub_self] at h3
    rw [← h3]
    rw [hei] at h1
    rw [hei'] at h2
    linear_combination h2 - h1
  have hD' : ∀ i, (P.ρ i + P.μ i) * before 0 (fun j => s.1 j - s'.1 j) i
      = (P.ρ i + P.μ i + P.θ i) * (s.1 i - s'.1 i) + (e i - e' i) := fun i => by
    have h1 := (hs.eqs hP hL i).1
    have h2 := (hs'.eqs hP hL i).1
    have h3 := before_sub (1 - P.φ) (1 - P.φ) s.1 s'.1 i
    rw [sub_self] at h3
    rw [← h3]
    rw [hei] at h1
    rw [hei'] at h2
    linear_combination h1 - h2
  -- it is enough that the new infections agree
  have hfin : (∀ i, e i = e' i) → s = s' := fun h => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h1 := nonneg_of_nonpos hd hk hD (fun i => by rw [h i, sub_self]) i
      have h2 := nonneg_of_nonpos hd hk hD' (fun i => by rw [h i, sub_self]) i
      linarith
    · have h1 := hP.infective_le hL hs hs' (c := 1) (c' := 1) (fun i => by rw [hei, hei', h i]) i
      have h2 := hP.infective_le hL hs' hs (c := 1) (c' := 1) (fun i => by rw [hei, hei', h i]) i
      linarith
  by_cases hT : (Finset.univ.filter fun i => 0 < e i).Nonempty
  swap
  · refine hfin fun i => ?_
    have h1 : ¬ 0 < e i := fun h => hT ⟨i, by simpa using h⟩
    rw [(hee i h1).1, (hee i h1).2]
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image _ (fun i => e' i / e i) hT
  obtain ⟨m, hm, hmmin⟩ := Finset.exists_min_image _ (fun i => e' i / e i) hT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hm hpmax hmmin
  obtain ⟨C, hC⟩ : ∃ C, C = e' p / e p := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = e' m / e m := ⟨_, rfl⟩
  rw [← hC] at hpmax
  rw [← hc] at hmmin
  have hCp : e' p = C * e p := by rw [hC, div_mul_cancel₀ _ hp.ne']
  have hcm : e' m = c * e m := by rw [hc, div_mul_cancel₀ _ hm.ne']
  have hup : ∀ i, e' i ≤ C * e i := fun i => by
    by_cases h : 0 < e i
    · exact (div_le_iff₀ h).1 (hpmax i h)
    · rw [(hee i h).1, (hee i h).2, mul_zero]
  have hlo : ∀ i, c * e i ≤ e' i := fun i => by
    by_cases h : 0 < e i
    · exact (le_div_iff₀ h).1 (hmmin i h)
    · rw [(hee i h).1, (hee i h).2, mul_zero]
  -- the contacts average the ratios
  have hforce : ∀ i, 0 < e i → 0 < P.force s.2 i := fun i h =>
    (hJ i).lt_of_ne fun h0 => by rw [← hei i, ← h0, zero_mul] at h; exact lt_irrefl _ h
  have hforce' : ∀ i, 0 < e i → 0 < P.force s'.2 i := fun i h =>
    (hP.force_nonneg (fun i => (hI' i).le) i).lt_of_ne fun h0 =>
      (hforce i h).ne' (hP.force_eq_zero hI' h0.symm)
  have hFup : ∀ i, P.force s'.2 i ≤ C * P.force s.2 i := fun i => by
    have := hP.force_le (hP.infective_le hL hs' hs (c := 1) (c' := C) fun i => by
      rw [hei, hei', one_mul]; exact hup i) i
    linarith
  have hFlo : ∀ i, c * P.force s.2 i ≤ P.force s'.2 i := fun i => by
    have := hP.force_le (hP.infective_le hL hs hs' (c := c) (c' := 1) fun i => by
      rw [hei, hei', one_mul]; exact hlo i) i
    linarith
  have hSp : 0 ≤ s'.1 p - s.1 p := by
    have h1 := mul_le_mul_of_nonneg_right (hFup p) (hS p).le
    rw [mul_assoc, hei, ← hCp, ← hei' p] at h1
    linarith [le_of_mul_le_mul_left h1 (hforce' p hp)]
  have hSm : s'.1 m - s.1 m ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_right (hFlo m) (hS m).le
    rw [mul_assoc, hei, ← hcm, ← hei' m] at h1
    linarith [le_of_mul_le_mul_left h1 (hforce' m hm)]
  refine hfin fun i => ?_
  rcases le_or_gt C 1 with hC1 | hC1
  · have hE : ∀ i, e' i - e i ≤ 0 := fun i => by
      linarith [hup i, mul_le_mul_of_nonneg_right hC1 (he0 i)]
    have h1 := eq_zero_of_nonpos hd hk hD hE hSm
    have h2 : c = 1 := by
      have : (c - 1) * e m = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right hm.ne']
    have h3 := hlo i
    rw [h2, one_mul] at h3
    linarith [hE i]
  rcases le_or_gt 1 c with hc1 | hc1
  · have hE : ∀ i, e i - e' i ≤ 0 := fun i => by
      linarith [hlo i, mul_le_mul_of_nonneg_right hc1 (he0 i)]
    have h1 := eq_zero_of_nonpos hd hk hD' hE (m := p) (by linarith)
    have : (C - 1) * e p = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right hp.ne']
  · refine (no_signs hn hd hk hD hSp hSm ?_ ?_).elim
    · linarith [mul_pos (sub_pos.2 hC1) hp]
    · linarith [mul_pos (sub_pos.2 hc1) hm]

end SIRS.AgeGroups
