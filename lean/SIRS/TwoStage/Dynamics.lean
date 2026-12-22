module

public import SIRS.Latency.Dynamics
public import SIRS.TwoStage.Reduction

@[expose] public section

/-!
# Two infectious stages: solutions, positivity

For all valid rates and any number of cities:

* `TwoStage.exists_unique_solution`: every admissible start has exactly one solution, and it stays
  admissible;
* `TwoStage.inner_of_infected`: if at time `0` somebody in a single city can still infect others,
  then at every time `t > 0` all fractions of all cities are positive;
* `TwoStage.no_infection`: if nobody can infect others at time `0`, nobody can later.
-/

open Set Filter Topology

namespace SIRS.TwoStage

open Latency (admissible fractions adm_eq mem_inner)

variable {ι : Type*} [Fintype ι] {P : Params ι} {u : ℝ → State ι}

theorem Params.contDiff_field (P : Params ι) : ContDiff ℝ 1 P.field := by
  unfold field da dy dz force Latency.State.x Latency.State.a Latency.State.y Latency.State.z
  fun_prop

theorem Params.Valid.force_nonneg (hP : P.Valid) {s : State ι} (hs : s ∈ admissible ι) (i : ι) :
    0 ≤ P.force s i :=
  Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (hP.WA_nonneg i j) (hs j).2.1)
    (mul_nonneg (hP.WI_nonneg i j) (hs j).2.2.1)

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution (hP : P.Valid) {s : State ι} (hs : s ∈ admissible ι) :
    ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ admissible ι) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t := by
  rw [← adm_eq] at hs ⊢
  obtain ⟨u, hu0, hu, hadm⟩ := (fractions ι).exists_solution (F := P.field)
    (G := fun p => (fun i => p (i, 0) * ∑ j, (P.WA i j * p (j, 1) + P.WI i j * p (j, 2))
        - (P.α i + P.κ i + P.μ i) * p (i, 1),
      fun i => P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2),
      fun i => P.κ i * p (i, 1) + P.γ i * p (i, 2) - (P.δ i + P.μ i) * p (i, 3)))
    (by fun_prop) (fun s => rfl) (fun p hp k hk => by
      obtain ⟨i, l⟩ := k
      have hf : 0 ≤ ∑ j, (P.WA i j * p (j, 1) + P.WI i j * p (j, 2)) :=
        Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (hP.WA_nonneg i j) (hp _))
          (mul_nonneg (hP.WI_nonneg i j) (hp _))
      have hκ := mul_nonneg (hP.κ_nonneg i) (hp (i, 1))
      fin_cases l
      · replace hk : p (i, 0) = 0 := hk
        change 0 ≤ -(p (i, 0) * ∑ j, (P.WA i j * p (j, 1) + P.WI i j * p (j, 2))
            - (P.α i + P.κ i + P.μ i) * p (i, 1)
          + (P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2))
          + (P.κ i * p (i, 1) + P.γ i * p (i, 2) - (P.δ i + P.μ i) * p (i, 3)))
        have h1 := mul_nonneg (hP.μ_nonneg i) (hp (i, 1))
        have h2 := mul_nonneg (hP.μ_nonneg i) (hp (i, 2))
        have h3 := mul_nonneg (hP.δμ_pos i).le (hp (i, 3))
        rw [hk]
        linarith
      · replace hk : p (i, 1) = 0 := hk
        change 0 ≤ p (i, 0) * ∑ j, (P.WA i j * p (j, 1) + P.WI i j * p (j, 2))
          - (P.α i + P.κ i + P.μ i) * p (i, 1)
        have h1 := mul_nonneg (hp (i, 0)) hf
        rw [hk]
        linarith
      · replace hk : p (i, 2) = 0 := hk
        change 0 ≤ P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2)
        have h1 := mul_nonneg (hP.α_pos i).le (hp (i, 1))
        rw [hk]
        linarith
      · replace hk : p (i, 3) = 0 := hk
        change 0 ≤ P.κ i * p (i, 1) + P.γ i * p (i, 2) - (P.δ i + P.μ i) * p (i, 3)
        have h1 := mul_nonneg (hP.γ_pos i).le (hp (i, 2))
        rw [hk]
        linarith) hs
  exact ⟨u, hu0, hu, hadm, fun v hv0 hv t ht =>
    hv.eq_of_eq P.contDiff_field.locallyLipschitz hu (hv0.trans hu0.symm) ht⟩

/-- Solutions stay admissible. -/
theorem stays_admissible (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) {t : ℝ}
    (ht : 0 ≤ t) : u t ∈ admissible ι := by
  obtain ⟨v, -, -, hv, huniq⟩ := exists_unique_solution hP h0
  exact huniq u rfl hu t ht ▸ hv t ht

/-- **The infection reaches every city at once.** If in one city somebody can still infect others at
time `0`, then at every time `t > 0` all fractions of all cities are positive. -/
theorem inner_of_infected (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∈ P.infected) {t : ℝ} (ht : 0 < t) : u t ∈ (fractions ι).inner := by
  have hadm' : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => stays_admissible hP hu h0 ht
  have hadm : ∀ t, 0 ≤ t → u t ∈ (fractions ι).adm := fun t ht => by
    rw [adm_eq]; exact hadm' t ht
  have hs := hadm' t ht.le
  -- what the vanishing of a fraction at time `t` implies
  have hz : ∀ i, (u t).z i = 0 → (u t).y i = 0 := fun i hi => by
    have h1 : P.dz (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 3)) hu hadm ht hi
    simp only [Params.dz, hi, mul_zero, sub_zero] at h1
    have h2 := mul_nonneg (hP.κ_nonneg i) (hs i).2.1
    have h3 := mul_nonneg (hP.γ_pos i).le (hs i).2.2.1
    exact (mul_eq_zero.1 (by linarith : P.γ i * (u t).y i = 0)).resolve_left (hP.γ_pos i).ne'
  have hy : ∀ i, (u t).y i = 0 → (u t).a i = 0 := fun i hi => by
    have h1 : P.dy (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 2)) hu hadm ht hi
    simp only [Params.dy, hi, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hP.α_pos i).ne'
  have hx : ∀ i, (u t).x i ≠ 0 := fun i hi => by
    have h1 : -(P.da (u t) i + P.dy (u t) i + P.dz (u t) i) = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 0)) hu hadm ht hi
    rw [Params.dx_eq, hi, zero_mul, sub_zero, sub_zero, mul_one] at h1
    have h2 := mul_nonneg (hP.δ_pos i).le (hs i).2.2.2
    have h3 := hP.μ_nonneg i
    have h4 : (u t).z i = 0 :=
      (mul_eq_zero.1 (by linarith : P.δ i * (u t).z i = 0)).resolve_left (hP.δ_pos i).ne'
    have h5 := (u t).sum_eq_one i
    rw [hi, h4, hz i h4, hy i (hz i h4)] at h5
    norm_num at h5
  -- where nobody is in the first stage, nobody who infects this city is left anywhere
  have hf : ∀ i, (u t).a i = 0 → ∀ j, P.WA i j * (u t).a j = 0 ∧ P.WI i j * (u t).y j = 0 := by
    intro i hi j
    have h1 : P.da (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 1)) hu hadm ht hi
    simp only [Params.da, hi, mul_zero, sub_zero] at h1
    have hA := fun k => mul_nonneg (hP.WA_nonneg i k) (hs k).2.1
    have hB := fun k => mul_nonneg (hP.WI_nonneg i k) (hs k).2.2.1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => add_nonneg (hA k) (hB k)).1
      ((mul_eq_zero.1 h1).resolve_left (hx i)) j (Finset.mem_univ j)
    exact ⟨by linarith [hA j, hB j], by linarith [hA j, hB j]⟩
  have ha : ∀ i j, 0 < P.W i j → (u t).a i = 0 → (u t).a j = 0 := fun i j hW hi => by
    rcases (hP.W_pos_iff i j).1 hW with h | h
    · exact (mul_eq_zero.1 (hf i hi j).1).resolve_left h.ne'
    · exact hy j ((mul_eq_zero.1 (hf i hi j).2).resolve_left h.ne')
  have ha' : ∀ i, (u t).a i ≠ 0 := fun i hi => by
    let _ := Matrix.toQuiver P.W
    have hall : ∀ {b : ι} (_ : Quiver.Path i b), (u t).a b = 0 := by
      intro b p
      induction p with
      | nil => exact hi
      | cons _ a ih => exact ha _ _ a.down ih
    have hzero : ∀ j, (u t).a j = 0 := fun j =>
      hall (hP.W_isIrreducible.connected i j).choose
    -- in the city infected at time `0` somebody is still infected
    obtain ⟨j₀, h | ⟨h, k, hk⟩⟩ := hI
    · refine (Fractions.pos_of_pos (C := fractions ι) (k := (j₀, 1))
        (c := P.α j₀ + P.κ j₀ + P.μ j₀) hu hadm
        (fun s hs => ?_) ((h0 j₀).2.1.lt_of_ne' h) ht.le).ne' (hzero j₀)
      rw [adm_eq] at hs
      change -((P.α j₀ + P.κ j₀ + P.μ j₀) * s.a j₀) ≤ P.da s j₀
      have := mul_nonneg (hs j₀).1 (hP.force_nonneg hs j₀)
      simp only [Params.da]
      linarith
    · refine (Fractions.pos_of_pos (C := fractions ι) (k := (j₀, 2)) (c := P.γ j₀ + P.μ j₀) hu hadm
        (fun s hs => ?_) ((h0 j₀).2.2.1.lt_of_ne' h) ht.le).ne'
        ((mul_eq_zero.1 (hf k (hzero k) j₀).2).resolve_left hk.ne')
      rw [adm_eq] at hs
      change -((P.γ j₀ + P.μ j₀) * s.y j₀) ≤ P.dy s j₀
      have := mul_nonneg (hP.α_pos j₀).le (hs j₀).2.1
      simp only [Params.dy]
      linarith
  have hy' : ∀ i, (u t).y i ≠ 0 := fun i h => ha' i (hy i h)
  exact mem_inner.2 fun i => ⟨(hs i).1.lt_of_ne' (hx i), (hs i).2.1.lt_of_ne' (ha' i),
    (hs i).2.2.1.lt_of_ne' (hy' i), (hs i).2.2.2.lt_of_ne' fun h => hy' i (hz i h)⟩

/-- **If nobody can infect others at time `0`, nobody can later.** -/
theorem no_infection (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∉ P.infected) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    (u t).a i = 0 ∧ (∑ k, P.WI k i) * (u t).y i = 0 := by
  have hadm : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => stays_admissible hP hu h0 ht
  let q : ι → ℝ := fun i => ∑ k, P.WI k i
  have hq : ∀ i, 0 ≤ q i := fun i => Finset.sum_nonneg fun k _ => hP.WI_nonneg k i
  have hIa : ∀ i, (u 0).a i = 0 := fun i => by_contra fun h => hI ⟨i, Or.inl h⟩
  have hIy : ∀ i, q i * (u 0).y i = 0 := fun i => by
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    exact hI ⟨i, Or.inr ⟨h2, k, (hP.WI_nonneg k i).lt_of_ne' hk⟩⟩
  have hC1 : 0 ≤ ∑ i, ∑ j, P.WA i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hP.WA_nonneg i j
  have hC2 : 0 ≤ ∑ i, q i * P.α i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (hP.α_pos i).le
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  let f : ι ⊕ ι → ℝ → ℝ := Sum.elim (fun i t => -(u t).a i) fun i t => -(q i * (u t).y i)
  have key : ∀ k t, 0 ≤ t → 0 ≤ f k t := by
    intro k t ht
    refine nonneg_of_quasipositive (f := f)
      (f' := Sum.elim (fun i t => -P.da (u t) i) fun i t => -(q i * P.dy (u t) i))
      (C := ∑ i, ∑ j, P.WA i j + Fintype.card ι + ∑ i, q i * P.α i)
      (add_nonneg (add_nonneg hC1 hn) hC2) ?_ ?_ ?_ k ht
    · rintro (i | i) t ht
      · exact (Latency.State.hasDerivWithinAt_a (hu t ht) i).neg
      · exact ((Latency.State.hasDerivWithinAt_y (hu t ht) i).const_mul (q i)).neg
    · rintro (i | i)
      · exact (neg_eq_zero.2 (hIa i)).ge
      · exact (neg_eq_zero.2 (hIy i)).ge
    · intro k t ht _
      have hs := hadm t ht
      set S := ∑ l, max (-f l t) 0 with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have hle : ∀ l, -f l t ≤ S := fun l => (le_max_left _ 0).trans
        (Finset.single_le_sum (f := fun l => max (-f l t) 0) (fun _ _ => le_max_right _ _)
          (Finset.mem_univ l))
      have ha : ∀ j, (u t).a j ≤ S := fun j => (neg_neg ((u t).a j)).ge.trans (hle (Sum.inl j))
      have hy : ∀ j, q j * (u t).y j ≤ S := fun j =>
        (neg_neg (q j * (u t).y j)).ge.trans (hle (Sum.inr j))
      have h4 := mul_nonneg hC1 hS0
      have h5 := mul_nonneg hC2 hS0
      have h6 := mul_nonneg hn hS0
      rcases k with i | i
      · change _ ≤ -P.da (u t) i
        have h1 : ∑ j, P.WA i j * (u t).a j ≤ (∑ i, ∑ j, P.WA i j) * S := by
          calc ∑ j, P.WA i j * (u t).a j ≤ ∑ j, P.WA i j * S :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ha j) (hP.WA_nonneg i j)
            _ = (∑ j, P.WA i j) * S := (Finset.sum_mul _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, P.WA i j)
                (fun i _ => Finset.sum_nonneg fun j _ => hP.WA_nonneg i j) (Finset.mem_univ i)) hS0
        have h2 : ∑ j, P.WI i j * (u t).y j ≤ Fintype.card ι * S := by
          calc ∑ j, P.WI i j * (u t).y j ≤ ∑ _j : ι, S := Finset.sum_le_sum fun j _ =>
                (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun k => P.WI k j)
                  (fun k _ => hP.WI_nonneg k j) (Finset.mem_univ i)) (hs j).2.2.1).trans (hy j)
            _ = _ := by simp
        have h3 : P.force (u t) i ≤ (∑ i, ∑ j, P.WA i j) * S + Fintype.card ι * S := by
          rw [Params.force, Finset.sum_add_distrib]
          exact add_le_add h1 h2
        have h7 : (u t).x i ≤ 1 := by
          linarith [(u t).sum_eq_one i, (hs i).2.1, (hs i).2.2.1, (hs i).2.2.2]
        have h8 := mul_le_mul_of_nonneg_right h7 (hP.force_nonneg hs i)
        have h9 := mul_nonneg (hP.r_pos i).le (hs i).2.1
        simp only [Params.da]
        linarith
      · change _ ≤ -(q i * P.dy (u t) i)
        have h1 := mul_le_mul_of_nonneg_left (ha i) (mul_nonneg (hq i) (hP.α_pos i).le)
        have h2 := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => q i * P.α i)
          (fun i _ => mul_nonneg (hq i) (hP.α_pos i).le) (Finset.mem_univ i)) hS0
        have h3 := mul_nonneg (hq i) (mul_nonneg (hP.γμ_pos i).le (hs i).2.2.1)
        simp only [Params.dy]
        linarith
  exact ⟨le_antisymm (neg_nonneg.1 (key (Sum.inl i) t ht)) (hadm t ht i).2.1,
    le_antisymm (neg_nonneg.1 (key (Sum.inr i) t ht)) (mul_nonneg (hq i) (hadm t ht i).2.2.1)⟩

end SIRS.TwoStage
