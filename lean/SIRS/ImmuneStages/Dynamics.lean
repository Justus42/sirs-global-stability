module

public import SIRS.Latency.Dynamics
public import SIRS.ImmuneStages.Reduction

@[expose] public section

/-!
# Two stages of immunity: solutions, positivity

For all valid rates and any number of cities:

* `ImmuneStages.exists_unique_solution`: every admissible start has exactly one solution, and it
  stays admissible;
* `ImmuneStages.inner_of_infected`: if a single city is infected at time `0`, then at every time
  `t > 0` all fractions of all cities are positive;
* `ImmuneStages.no_infection`: without infection at time `0` there is none later.
-/

open Set Filter Topology

namespace SIRS.ImmuneStages

variable {ι : Type*}

theorem State.sum_eq_one (s : State ι) (i : ι) : s.x i + s.y i + s.z₁ i + s.z₂ i = 1 := by
  simp only [State.x]; ring

theorem State.continuous_y (i : ι) : Continuous fun s : State ι => s.y i :=
  (continuous_apply i).comp continuous_fst

theorem State.continuous_z₁ (i : ι) : Continuous fun s : State ι => s.z₁ i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

theorem State.continuous_z₂ (i : ι) : Continuous fun s : State ι => s.z₂ i :=
  (continuous_apply i).comp (continuous_snd.comp continuous_snd)

theorem isCompact_admissible : IsCompact (admissible ι) := Latency.isCompact_admissible

variable [Fintype ι]

section Derivatives

variable {u : ℝ → State ι} {u' : State ι} {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt u u' S t)

include h

theorem State.hasDerivWithinAt_y (i : ι) : HasDerivWithinAt (fun τ => (u τ).y i) (u'.y i) S t :=
  hasDerivWithinAt_pi.1 h.fst i

theorem State.hasDerivWithinAt_z₁ (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).z₁ i) (u'.z₁ i) S t :=
  hasDerivWithinAt_pi.1 h.snd.fst i

theorem State.hasDerivWithinAt_z₂ (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).z₂ i) (u'.z₂ i) S t :=
  hasDerivWithinAt_pi.1 h.snd.snd i

end Derivatives

/-- The fractions `x i`, `y i`, `z₁ i`, `z₂ i` of a state, numbered `(i, 0)` to `(i, 3)`. As a list
of four numbers per city with sum `1`, a state is the same as in the model with a latent period. -/
abbrev fractions (ι : Type*) [Fintype ι] : Fractions (State ι) (ι × Fin 4) := Latency.fractions ι

theorem adm_eq : (fractions ι).adm = admissible ι := Latency.adm_eq

theorem mem_inner {s : State ι} : s ∈ (fractions ι).inner ↔
    ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z₁ i ∧ 0 < s.z₂ i := Latency.mem_inner

variable {P : Params ι} {u : ℝ → State ι}

theorem Params.contDiff_field (P : Params ι) : ContDiff ℝ 1 P.field := by
  unfold field dy dz₁ dz₂ State.x State.y State.z₁ State.z₂
  fun_prop

theorem Params.Valid.force_nonneg (hP : P.Valid) {s : State ι} (hs : s ∈ admissible ι) (i : ι) :
    0 ≤ ∑ j, P.W i j * s.y j :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hP.W_nonneg i j) (hs j).2.1

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution (hP : P.Valid) {s : State ι} (hs : s ∈ admissible ι) :
    ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ admissible ι) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t := by
  rw [← adm_eq] at hs ⊢
  obtain ⟨u, hu0, hu, hadm⟩ := (fractions ι).exists_solution (F := P.field)
    (G := fun p => (fun i => p (i, 0) * ∑ j, P.W i j * p (j, 1) - P.γ i * p (i, 1),
      fun i => P.γ i * p (i, 1) - P.δ₁ i * p (i, 2),
      fun i => P.δ₁ i * p (i, 2) - P.δ₂ i * p (i, 3)))
    (by fun_prop) (fun s => rfl) (fun p hp k hk => by
      obtain ⟨i, l⟩ := k
      have hf : 0 ≤ ∑ j, P.W i j * p (j, 1) := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hP.W_nonneg i j) (hp _)
      fin_cases l
      · replace hk : p (i, 0) = 0 := hk
        change 0 ≤ -(p (i, 0) * ∑ j, P.W i j * p (j, 1) - P.γ i * p (i, 1)
          + (P.γ i * p (i, 1) - P.δ₁ i * p (i, 2)) + (P.δ₁ i * p (i, 2) - P.δ₂ i * p (i, 3)))
        have h3 := mul_nonneg (hP.δ₂_pos i).le (hp (i, 3))
        rw [hk]
        linarith
      · replace hk : p (i, 1) = 0 := hk
        change 0 ≤ p (i, 0) * ∑ j, P.W i j * p (j, 1) - P.γ i * p (i, 1)
        have h1 := mul_nonneg (hp (i, 0)) hf
        rw [hk]
        linarith
      · replace hk : p (i, 2) = 0 := hk
        change 0 ≤ P.γ i * p (i, 1) - P.δ₁ i * p (i, 2)
        have h1 := mul_nonneg (hP.γ_pos i).le (hp (i, 1))
        rw [hk]
        linarith
      · replace hk : p (i, 3) = 0 := hk
        change 0 ≤ P.δ₁ i * p (i, 2) - P.δ₂ i * p (i, 3)
        have h1 := mul_nonneg (hP.δ₁_pos i).le (hp (i, 2))
        rw [hk]
        linarith) hs
  exact ⟨u, hu0, hu, hadm, fun v hv0 hv t ht =>
    hv.eq_of_eq P.contDiff_field.locallyLipschitz hu (hv0.trans hu0.symm) ht⟩

/-- Solutions stay admissible. -/
theorem stays_admissible (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) {t : ℝ}
    (ht : 0 ≤ t) : u t ∈ admissible ι := by
  obtain ⟨v, -, -, hv, huniq⟩ := exists_unique_solution hP h0
  exact huniq u rfl hu t ht ▸ hv t ht

/-- **The infection reaches every city at once.** If one city is infected at time `0`, then at every
time `t > 0` all fractions of all cities are positive. -/
theorem inner_of_infected (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∈ infected ι) {t : ℝ} (ht : 0 < t) : u t ∈ (fractions ι).inner := by
  have hadm' : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => stays_admissible hP hu h0 ht
  have hadm : ∀ t, 0 ≤ t → u t ∈ (fractions ι).adm := fun t ht => by
    rw [adm_eq]; exact hadm' t ht
  have hs := hadm' t ht.le
  -- what the vanishing of a fraction at time `t` implies
  have hz₂ : ∀ i, (u t).z₂ i = 0 → (u t).z₁ i = 0 := fun i hi => by
    have h1 : P.dz₂ (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 3)) hu hadm ht hi
    simp only [Params.dz₂, hi, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hP.δ₁_pos i).ne'
  have hz₁ : ∀ i, (u t).z₁ i = 0 → (u t).y i = 0 := fun i hi => by
    have h1 : P.dz₁ (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 2)) hu hadm ht hi
    simp only [Params.dz₁, hi, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hP.γ_pos i).ne'
  have hx : ∀ i, (u t).x i ≠ 0 := fun i hi => by
    have h1 : -(P.dy (u t) i + P.dz₁ (u t) i + P.dz₂ (u t) i) = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 0)) hu hadm ht hi
    rw [Params.dx_eq, hi, zero_mul, sub_zero] at h1
    have h4 : (u t).z₂ i = 0 := (mul_eq_zero.1 h1).resolve_left (hP.δ₂_pos i).ne'
    have h5 := (u t).sum_eq_one i
    rw [hi, h4, hz₂ i h4, hz₁ i (hz₂ i h4)] at h5
    norm_num at h5
  have hy : ∀ i j, 0 < P.W i j → (u t).y i = 0 → (u t).y j = 0 := fun i j hW hi => by
    have h1 : P.dy (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 1)) hu hadm ht hi
    simp only [Params.dy, hi, mul_zero, sub_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hP.W_nonneg i k) (hs k).2.1).1
      ((mul_eq_zero.1 h1).resolve_left (hx i)) j (Finset.mem_univ j)
    exact (mul_eq_zero.1 h2).resolve_left hW.ne'
  -- the city infected at time `0` is still infected
  obtain ⟨j₀, hj₀⟩ := hI
  have hj₁ : (u t).y j₀ ≠ 0 := by
    refine (Fractions.pos_of_pos (C := fractions ι) (k := (j₀, 1)) (c := P.γ j₀) hu hadm
      (fun s hs => ?_) ((h0 j₀).2.1.lt_of_ne' hj₀) ht.le).ne'
    rw [adm_eq] at hs
    change -(P.γ j₀ * s.y j₀) ≤ P.dy s j₀
    have := mul_nonneg (hs j₀).1 (hP.force_nonneg hs j₀)
    simp only [Params.dy]
    linarith
  have hy' : ∀ i, (u t).y i ≠ 0 := fun i hi => by
    let _ := Matrix.toQuiver P.W
    have hall : ∀ {b : ι} (_ : Quiver.Path i b), (u t).y b = 0 := by
      intro b p
      induction p with
      | nil => exact hi
      | cons _ a ih => exact hy _ _ a.down ih
    exact hj₁ (hall (hP.irreducible.connected i j₀).choose)
  exact mem_inner.2 fun i => ⟨(hs i).1.lt_of_ne' (hx i), (hs i).2.1.lt_of_ne' (hy' i),
    (hs i).2.2.1.lt_of_ne' fun h => hy' i (hz₁ i h),
    (hs i).2.2.2.lt_of_ne' fun h => hy' i (hz₁ i (hz₂ i h))⟩

/-- **Without infection at time `0` there is none later.** -/
theorem no_infection (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∉ infected ι) {t : ℝ} (ht : 0 ≤ t) (i : ι) : (u t).y i = 0 := by
  have hadm : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => stays_admissible hP hu h0 ht
  have hIy : ∀ i, (u 0).y i = 0 := fun i => by_contra fun h => hI ⟨i, h⟩
  have hW := hP.W_nonneg
  have key : ∀ i t, 0 ≤ t → 0 ≤ -(u t).y i := by
    refine fun i t ht => nonneg_of_quasipositive (f := fun i t => -(u t).y i)
      (f' := fun i t => -P.dy (u t) i) (C := ∑ i, ∑ j, P.W i j)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j)
      (fun i t ht => (State.hasDerivWithinAt_y (hu t ht) i).neg)
      (fun i => (neg_eq_zero.2 (hIy i)).ge) (fun i t ht _ => ?_) i ht
    have hs := hadm t ht
    set S := ∑ l, max (- -(u t).y l) 0 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hle : ∀ l, (u t).y l ≤ S := fun l => (neg_neg ((u t).y l)).ge.trans
      ((le_max_left _ 0).trans (Finset.single_le_sum (f := fun l => max (- -(u t).y l) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ l)))
    have h1 : ∑ j, P.W i j * (u t).y j ≤ (∑ i, ∑ j, P.W i j) * S := by
      calc ∑ j, P.W i j * (u t).y j ≤ ∑ j, P.W i j * S :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (hW i j)
        _ = (∑ j, P.W i j) * S := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, P.W i j)
            (fun i _ => Finset.sum_nonneg fun j _ => hW i j) (Finset.mem_univ i)) hS0
    have h2 : (u t).x i ≤ 1 := by
      linarith [(u t).sum_eq_one i, (hs i).2.1, (hs i).2.2.1, (hs i).2.2.2]
    have h3 := mul_le_mul_of_nonneg_right h2 (hP.force_nonneg hs i)
    have h4 := mul_nonneg (hP.γ_pos i).le (hs i).2.1
    simp only [Params.dy]
    linarith
  exact le_antisymm (neg_nonneg.1 (key i t ht)) (hadm t ht i).2.1

end SIRS.ImmuneStages
