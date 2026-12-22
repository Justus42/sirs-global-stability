module

public import SIRS.Demography.Fractions
public import SIRS.Demography.Reduction

@[expose] public section

/-!
# Births and deaths: solutions, positivity

For all valid rates and any number of cities:

* `Demography.exists_unique_solution`: every admissible start has exactly one solution, and it stays
  admissible;
* `Demography.inner_of_infected`: if a single city is infected at time `0`, then at every time
  `t > 0` all fractions `x i`, `y i`, `z i` of all cities are positive;
* `Demography.no_infection`: without infection at time `0` there is none later.
-/

open Set Filter Topology

namespace SIRS.Demography

variable {ι : Type*} [Fintype ι]

/-- The fractions `x i`, `y i`, `z i` of a state. -/
def fractions (ι : Type*) [Fintype ι] : Fractions (State ι) (ι × Fin 3) where
  q k s := ![s.x k.1, s.y k.1, s.z k.1] k.2
  dq k s := ![-(s.y k.1 + s.z k.1), s.y k.1, s.z k.1] k.2
  hasDeriv := by
    rintro ⟨i, l⟩ u u' S t h
    fin_cases l
    · exact State.hasDerivWithinAt_x h i
    · exact State.hasDerivWithinAt_y h i
    · exact State.hasDerivWithinAt_z h i
  smooth := by
    rintro ⟨i, l⟩
    fin_cases l
    · change ContDiff ℝ 1 fun s : State ι => 1 - s.1 i - s.2 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.1 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.2 i
      fun_prop
  continuous_dq := by
    rintro ⟨i, l⟩
    fin_cases l
    · exact ((State.continuous_y i).add (State.continuous_z i)).neg
    · exact State.continuous_y i
    · exact State.continuous_z i
  inj s s' h := Prod.ext (funext fun i => h (i, 1)) (funext fun i => h (i, 2))
  compact := by
    convert isCompact_admissible (ι := ι) using 1
    ext s
    exact ⟨fun h => ⟨fun i => h (i, 0), fun i => h (i, 1), fun i => h (i, 2)⟩, fun h k => by
      obtain ⟨i, l⟩ := k
      fin_cases l
      · exact h.x_nonneg i
      · exact h.y_nonneg i
      · exact h.z_nonneg i⟩
  le_one s h := by
    have h' : s.Admissible := ⟨fun i => h (i, 0), fun i => h (i, 1), fun i => h (i, 2)⟩
    rintro ⟨i, l⟩
    fin_cases l
    · exact h'.x_le_one i
    · exact h'.y_le_one i
    · exact h'.z_le_one i

theorem adm_eq : (fractions ι).adm = admissible ι := by
  ext s
  simp [Fractions.adm, admissible, fractions, Prod.forall, Fin.forall_fin_succ]

theorem mem_inner {s : State ι} :
    s ∈ (fractions ι).inner ↔ ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i := by
  simp [Fractions.inner, fractions, Prod.forall, Fin.forall_fin_succ]

variable {P : Params ι} {u : ℝ → State ι}

theorem Params.contDiff_field (P : Params ι) : ContDiff ℝ 1 P.field := by
  unfold field dy dz State.x State.y State.z
  fun_prop

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution (hP : P.Valid) {s : State ι} (hs : s ∈ admissible ι) :
    ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ admissible ι) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t := by
  rw [← adm_eq] at hs ⊢
  obtain ⟨u, hu0, hu, hadm⟩ := (fractions ι).exists_solution (F := P.field)
    (G := fun p => (fun i => p (i, 0) * ∑ j, P.W i j * p (j, 1) - (P.γ i + P.μ i) * p (i, 1),
      fun i => P.γ i * p (i, 1) - (P.δ i + P.μ i) * p (i, 2)))
    (by fun_prop) (fun s => rfl) (fun p hp k hk => by
      obtain ⟨i, l⟩ := k
      have hf : 0 ≤ ∑ j, P.W i j * p (j, 1) := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hP.rates.irreducible.nonneg i j) (hp _)
      fin_cases l
      · replace hk : p (i, 0) = 0 := hk
        change 0 ≤ -(p (i, 0) * ∑ j, P.W i j * p (j, 1) - (P.γ i + P.μ i) * p (i, 1)
          + (P.γ i * p (i, 1) - (P.δ i + P.μ i) * p (i, 2)))
        have h1 := mul_nonneg (hP.μ_nonneg i) (hp (i, 1))
        have h2 := mul_nonneg ((hP.δμ_pos i).le) (hp (i, 2))
        rw [hk]
        linarith
      · replace hk : p (i, 1) = 0 := hk
        change 0 ≤ p (i, 0) * ∑ j, P.W i j * p (j, 1) - (P.γ i + P.μ i) * p (i, 1)
        have h1 := mul_nonneg (hp (i, 0)) hf
        rw [hk]
        linarith
      · replace hk : p (i, 2) = 0 := hk
        change 0 ≤ P.γ i * p (i, 1) - (P.δ i + P.μ i) * p (i, 2)
        have h1 := mul_nonneg (hP.rates.γ_pos i).le (hp (i, 1))
        rw [hk]
        linarith) hs
  exact ⟨u, hu0, hu, hadm, fun v hv0 hv t ht =>
    hv.eq_of_eq P.contDiff_field.locallyLipschitz hu (hv0.trans hu0.symm) ht⟩

/-- Solutions stay admissible. -/
theorem stays_admissible (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) {t : ℝ}
    (ht : 0 ≤ t) : u t ∈ admissible ι := by
  obtain ⟨v, -, -, hv, huniq⟩ := exists_unique_solution hP h0
  exact huniq u rfl hu t ht ▸ hv t ht

/-- **The infection reaches every city at once.** If `y i ≠ 0` for one city at time `0`, then at
every time `t > 0` all fractions of all cities are positive. -/
theorem inner_of_infected (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∈ infected ι) {t : ℝ} (ht : 0 < t) : u t ∈ (fractions ι).inner := by
  have hadm : ∀ t, 0 ≤ t → u t ∈ (fractions ι).adm := fun t ht => by
    rw [adm_eq]; exact stays_admissible hP hu h0 ht
  have hadm' : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => stays_admissible hP hu h0 ht
  have hf : ∀ s ∈ admissible ι, ∀ i, 0 ≤ ∑ j, P.W i j * s.y j := fun s hs i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hP.rates.irreducible.nonneg i j) (hs j).2.1
  -- what the vanishing of a fraction at time `t` implies
  have hz : ∀ i, (u t).z i = 0 → (u t).y i = 0 := fun i hi => by
    have h1 : P.dz (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 2)) hu hadm ht hi
    simp only [Params.dz, hi, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hP.rates.γ_pos i).ne'
  have hx : ∀ i, (u t).x i ≠ 0 := fun i hi => by
    have h1 : -(P.dy (u t) i + P.dz (u t) i) = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 0)) hu hadm ht hi
    rw [Params.dx_eq, hi, zero_mul, sub_zero, sub_zero, mul_one] at h1
    have h2 := mul_nonneg (hP.rates.δ_pos i).le (hadm' t ht.le i).2.2
    have h3 := hP.μ_nonneg i
    have h4 : (u t).z i = 0 :=
      (mul_eq_zero.1 (by linarith : P.δ i * (u t).z i = 0)).resolve_left (hP.rates.δ_pos i).ne'
    have h5 := (u t).x_add_y_add_z i
    rw [hi, h4, hz i h4] at h5
    norm_num at h5
  have hy : ∀ i j, 0 < P.W i j → (u t).y i = 0 → (u t).y j = 0 := fun i j hW hi => by
    have h1 : P.dy (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 1)) hu hadm ht hi
    simp only [Params.dy, hi, mul_zero, sub_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hP.rates.irreducible.nonneg i k) (hadm' t ht.le k).2.1).1
      ((mul_eq_zero.1 h1).resolve_left (hx i)) j (Finset.mem_univ j)
    exact (mul_eq_zero.1 h2).resolve_left hW.ne'
  -- the city infected at time `0` is still infected
  obtain ⟨j₀, hj₀⟩ := hI
  have hj₁ : 0 < (u t).y j₀ := Fractions.pos_of_pos (C := fractions ι) (k := (j₀, 1))
    (c := P.γ j₀ + P.μ j₀) hu hadm (fun s hs => by
      rw [adm_eq] at hs
      change -((P.γ j₀ + P.μ j₀) * s.y j₀) ≤ P.dy s j₀
      have := mul_nonneg (hs j₀).1 (hf s hs j₀)
      simp only [Params.dy]
      linarith) ((h0 j₀).2.1.lt_of_ne' hj₀) ht.le
  have hy' : ∀ i, (u t).y i ≠ 0 := fun i hi => by
    let _ := Matrix.toQuiver P.W
    obtain ⟨p, -⟩ := hP.rates.irreducible.connected i j₀
    have hall : ∀ {b : ι} (_ : Quiver.Path i b), (u t).y b = 0 := by
      intro b p
      induction p with
      | nil => exact hi
      | cons _ a ih => exact hy _ _ a.down ih
    exact hj₁.ne' (hall p)
  exact mem_inner.2 fun i => ⟨(hadm' t ht.le i).1.lt_of_ne' (hx i),
    (hadm' t ht.le i).2.1.lt_of_ne' (hy' i),
    (hadm' t ht.le i).2.2.lt_of_ne' fun h => hy' i (hz i h)⟩

/-- **Without infection at time `0` there is none later.** -/
theorem no_infection (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∉ infected ι) {t : ℝ} (ht : 0 ≤ t) (i : ι) : (u t).y i = 0 := by
  have hadm : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => stays_admissible hP hu h0 ht
  have hI' : ∀ i, (u 0).y i = 0 := fun i => by_contra fun h => hI ⟨i, h⟩
  have hW := hP.rates.irreducible.nonneg
  refine le_antisymm (neg_nonneg.1 ?_) (hadm t ht i).2.1
  refine nonneg_of_quasipositive (f := fun i t => -(u t).y i) (f' := fun i t => -P.dy (u t) i)
    (C := ∑ i, ∑ j, P.W i j) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j)
    (fun i t ht => (State.hasDerivWithinAt_y (hu t ht) i).neg) (fun i => by simp [hI' i])
    (fun i t ht _ => ?_) i ht
  have hs := hadm t ht
  simp only [neg_neg]
  have h1 : ∑ j, P.W i j * (u t).y j ≤ (∑ i, ∑ j, P.W i j) * ∑ l, max ((u t).y l) 0 := by
    calc ∑ j, P.W i j * (u t).y j ≤ ∑ j, P.W i j * ∑ l, max ((u t).y l) 0 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hW i j)
          exact (le_max_left _ 0).trans (Finset.single_le_sum (f := fun l => max ((u t).y l) 0)
            (fun _ _ => le_max_right _ _) (Finset.mem_univ j))
      _ = (∑ j, P.W i j) * ∑ l, max ((u t).y l) 0 := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ∑ j, P.W i j)
            (fun i _ => Finset.sum_nonneg fun j _ => hW i j) (Finset.mem_univ i))
          (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have h2 : (u t).x i ≤ 1 := by linarith [(u t).x_add_y_add_z i, (hs i).2.1, (hs i).2.2]
  have h3 : 0 ≤ ∑ j, P.W i j * (u t).y j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (hs j).2.1
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 := mul_nonneg ((hP.γμ_pos i).le) (hs i).2.1
  simp only [Params.dy]
  linarith

end SIRS.Demography
