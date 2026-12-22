module

public import SIRS.Demography.Fractions
public import SIRS.Latency.Reduction

@[expose] public section

/-!
# Latent period: solutions, positivity

For all valid rates and any number of cities:

* `Latency.exists_unique_solution`: every admissible start has exactly one solution, and it stays
  admissible;
* `Latency.inner_of_infected`: if a single city has latent or infectious people at time `0`, then at
  every time `t > 0` all fractions of all cities are positive;
* `Latency.no_infection`: without infection at time `0` there is none later.
-/

open Set Filter Topology

namespace SIRS.Latency

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem State.sum_eq_one (s : State ι) (i : ι) : s.x i + s.a i + s.y i + s.z i = 1 := by
  simp only [State.x]; ring

omit [Fintype ι] in
theorem State.continuous_a (i : ι) : Continuous fun s : State ι => s.a i :=
  (continuous_apply i).comp continuous_fst

omit [Fintype ι] in
theorem State.continuous_y (i : ι) : Continuous fun s : State ι => s.y i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

omit [Fintype ι] in
theorem State.continuous_z (i : ι) : Continuous fun s : State ι => s.z i :=
  (continuous_apply i).comp (continuous_snd.comp continuous_snd)

omit [Fintype ι] in
theorem State.continuous_x (i : ι) : Continuous fun s : State ι => s.x i :=
  ((continuous_const.sub (State.continuous_a i)).sub (State.continuous_y i)).sub
    (State.continuous_z i)

section Derivatives

variable {u : ℝ → State ι} {u' : State ι} {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt u u' S t)

include h

theorem State.hasDerivWithinAt_a (i : ι) : HasDerivWithinAt (fun τ => (u τ).a i) (u'.a i) S t :=
  hasDerivWithinAt_pi.1 h.fst i

theorem State.hasDerivWithinAt_y (i : ι) : HasDerivWithinAt (fun τ => (u τ).y i) (u'.y i) S t :=
  hasDerivWithinAt_pi.1 h.snd.fst i

theorem State.hasDerivWithinAt_z (i : ι) : HasDerivWithinAt (fun τ => (u τ).z i) (u'.z i) S t :=
  hasDerivWithinAt_pi.1 h.snd.snd i

theorem State.hasDerivWithinAt_x (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).x i) (-(u'.a i + u'.y i + u'.z i)) S t :=
  ((((State.hasDerivWithinAt_a h i).const_sub 1).sub (State.hasDerivWithinAt_y h i)).sub
    (State.hasDerivWithinAt_z h i)).congr_deriv (by ring)

end Derivatives

omit [Fintype ι] in
/-- The admissible states form a compact set. -/
theorem isCompact_admissible : IsCompact (admissible ι) := by
  refine (isCompact_Icc (a := (0 : State ι)) (b := 1)).of_isClosed_subset ?_ fun s hs => ?_
  · have : admissible ι = ⋂ i, ({s | 0 ≤ s.x i} ∩ ({s | 0 ≤ s.a i} ∩
        ({s | 0 ≤ s.y i} ∩ {s | 0 ≤ s.z i}))) := by
      ext s
      simp [admissible]
    rw [this]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (State.continuous_x i)).inter
      ((isClosed_le continuous_const (State.continuous_a i)).inter
        ((isClosed_le continuous_const (State.continuous_y i)).inter
          (isClosed_le continuous_const (State.continuous_z i))))
  · refine ⟨⟨fun i => (hs i).2.1, fun i => (hs i).2.2.1, fun i => (hs i).2.2.2⟩, fun i => ?_,
      fun i => ?_, fun i => ?_⟩
    · change s.a i ≤ 1
      linarith [s.sum_eq_one i, (hs i).1, (hs i).2.2.1, (hs i).2.2.2]
    · change s.y i ≤ 1
      linarith [s.sum_eq_one i, (hs i).1, (hs i).2.1, (hs i).2.2.2]
    · change s.z i ≤ 1
      linarith [s.sum_eq_one i, (hs i).1, (hs i).2.1, (hs i).2.2.1]

/-- The fractions `x i`, `a i`, `y i`, `z i` of a state. -/
def fractions (ι : Type*) [Fintype ι] : Fractions (State ι) (ι × Fin 4) where
  q k s := ![s.x k.1, s.a k.1, s.y k.1, s.z k.1] k.2
  dq k s := ![-(s.a k.1 + s.y k.1 + s.z k.1), s.a k.1, s.y k.1, s.z k.1] k.2
  hasDeriv := by
    rintro ⟨i, l⟩ u u' S t h
    fin_cases l
    · exact State.hasDerivWithinAt_x h i
    · exact State.hasDerivWithinAt_a h i
    · exact State.hasDerivWithinAt_y h i
    · exact State.hasDerivWithinAt_z h i
  smooth := by
    rintro ⟨i, l⟩
    fin_cases l
    · change ContDiff ℝ 1 fun s : State ι => 1 - s.1 i - s.2.1 i - s.2.2 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.1 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.2.1 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.2.2 i
      fun_prop
  continuous_dq := by
    rintro ⟨i, l⟩
    fin_cases l
    · exact (((State.continuous_a i).add (State.continuous_y i)).add (State.continuous_z i)).neg
    · exact State.continuous_a i
    · exact State.continuous_y i
    · exact State.continuous_z i
  inj s s' h := Prod.ext (funext fun i => h (i, 1))
    (Prod.ext (funext fun i => h (i, 2)) (funext fun i => h (i, 3)))
  compact := by
    convert isCompact_admissible (ι := ι) using 1
    ext s
    simp [admissible, Prod.forall, Fin.forall_fin_succ]
  le_one s h := by
    have h' : ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.a i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i := fun i =>
      ⟨h (i, 0), h (i, 1), h (i, 2), h (i, 3)⟩
    rintro ⟨i, l⟩
    obtain ⟨h0, h1, h2, h3⟩ := h' i
    have h4 := s.sum_eq_one i
    fin_cases l
    · change s.x i ≤ 1
      linarith
    · change s.a i ≤ 1
      linarith
    · change s.y i ≤ 1
      linarith
    · change s.z i ≤ 1
      linarith

theorem adm_eq : (fractions ι).adm = admissible ι := by
  ext s
  simp [Fractions.adm, admissible, fractions, Prod.forall, Fin.forall_fin_succ]

theorem mem_inner {s : State ι} : s ∈ (fractions ι).inner ↔
    ∀ i, 0 < s.x i ∧ 0 < s.a i ∧ 0 < s.y i ∧ 0 < s.z i := by
  simp [Fractions.inner, fractions, Prod.forall, Fin.forall_fin_succ]

variable {P : Params ι} {u : ℝ → State ι}

theorem Params.contDiff_field (P : Params ι) : ContDiff ℝ 1 P.field := by
  unfold field da dy dz State.x State.a State.y State.z
  fun_prop

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution (hP : P.Valid) {s : State ι} (hs : s ∈ admissible ι) :
    ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ admissible ι) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t := by
  rw [← adm_eq] at hs ⊢
  obtain ⟨u, hu0, hu, hadm⟩ := (fractions ι).exists_solution (F := P.field)
    (G := fun p => (fun i => p (i, 0) * ∑ j, P.W i j * p (j, 2) - (P.α i + P.μ i) * p (i, 1),
      fun i => P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2),
      fun i => P.γ i * p (i, 2) - (P.δ i + P.μ i) * p (i, 3)))
    (by fun_prop) (fun s => rfl) (fun p hp k hk => by
      obtain ⟨i, l⟩ := k
      have hf : 0 ≤ ∑ j, P.W i j * p (j, 2) := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hP.W_nonneg i j) (hp _)
      fin_cases l
      · replace hk : p (i, 0) = 0 := hk
        change 0 ≤ -(p (i, 0) * ∑ j, P.W i j * p (j, 2) - (P.α i + P.μ i) * p (i, 1)
          + (P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2))
          + (P.γ i * p (i, 2) - (P.δ i + P.μ i) * p (i, 3)))
        have h1 := mul_nonneg (hP.μ_nonneg i) (hp (i, 1))
        have h2 := mul_nonneg (hP.μ_nonneg i) (hp (i, 2))
        have h3 := mul_nonneg (hP.δμ_pos i).le (hp (i, 3))
        rw [hk]
        linarith
      · replace hk : p (i, 1) = 0 := hk
        change 0 ≤ p (i, 0) * ∑ j, P.W i j * p (j, 2) - (P.α i + P.μ i) * p (i, 1)
        have h1 := mul_nonneg (hp (i, 0)) hf
        rw [hk]
        linarith
      · replace hk : p (i, 2) = 0 := hk
        change 0 ≤ P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2)
        have h1 := mul_nonneg (hP.α_pos i).le (hp (i, 1))
        rw [hk]
        linarith
      · replace hk : p (i, 3) = 0 := hk
        change 0 ≤ P.γ i * p (i, 2) - (P.δ i + P.μ i) * p (i, 3)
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

/-- **The infection reaches every city at once.** If one city has latent or infectious people at
time `0`, then at every time `t > 0` all fractions of all cities are positive. -/
theorem inner_of_infected (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∈ infected ι) {t : ℝ} (ht : 0 < t) : u t ∈ (fractions ι).inner := by
  have hadm' : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => stays_admissible hP hu h0 ht
  have hadm : ∀ t, 0 ≤ t → u t ∈ (fractions ι).adm := fun t ht => by
    rw [adm_eq]; exact hadm' t ht
  have hs := hadm' t ht.le
  -- what the vanishing of a fraction at time `t` implies
  have hz : ∀ i, (u t).z i = 0 → (u t).y i = 0 := fun i hi => by
    have h1 : P.dz (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 3)) hu hadm ht hi
    simp only [Params.dz, hi, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hP.γ_pos i).ne'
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
  have ha : ∀ i j, 0 < P.W i j → (u t).a i = 0 → (u t).a j = 0 := fun i j hW hi => by
    have h1 : P.da (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 1)) hu hadm ht hi
    simp only [Params.da, hi, mul_zero, sub_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hP.W_nonneg i k) (hs k).2.2.1).1
      ((mul_eq_zero.1 h1).resolve_left (hx i)) j (Finset.mem_univ j)
    exact hy j ((mul_eq_zero.1 h2).resolve_left hW.ne')
  -- in the city infected at time `0` somebody is still infected
  obtain ⟨j₀, hj₀⟩ := hI
  have hj₁ : (u t).a j₀ ≠ 0 ∨ (u t).y j₀ ≠ 0 := by
    refine hj₀.imp (fun h => ?_) fun h => ?_
    · refine (Fractions.pos_of_pos (C := fractions ι) (k := (j₀, 1)) (c := P.α j₀ + P.μ j₀) hu hadm
        (fun s hs => ?_) ((h0 j₀).2.1.lt_of_ne' h) ht.le).ne'
      rw [adm_eq] at hs
      change -((P.α j₀ + P.μ j₀) * s.a j₀) ≤ P.da s j₀
      have := mul_nonneg (hs j₀).1 (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        mul_nonneg (hP.W_nonneg j₀ j) (hs j).2.2.1)
      simp only [Params.da]
      linarith
    · refine (Fractions.pos_of_pos (C := fractions ι) (k := (j₀, 2)) (c := P.γ j₀ + P.μ j₀) hu hadm
        (fun s hs => ?_) ((h0 j₀).2.2.1.lt_of_ne' h) ht.le).ne'
      rw [adm_eq] at hs
      change -((P.γ j₀ + P.μ j₀) * s.y j₀) ≤ P.dy s j₀
      have := mul_nonneg (hP.α_pos j₀).le (hs j₀).2.1
      simp only [Params.dy]
      linarith
  have ha' : ∀ i, (u t).a i ≠ 0 := fun i hi => by
    let _ := Matrix.toQuiver P.W
    have hall : ∀ {b : ι} (_ : Quiver.Path i b), (u t).a b = 0 := by
      intro b p
      induction p with
      | nil => exact hi
      | cons _ a ih => exact ha _ _ a.down ih
    have hzero : ∀ j, (u t).a j = 0 := fun j =>
      hall (hP.irreducible.connected i j).choose
    refine hj₁.elim (fun h => h (hzero j₀)) fun h => h ?_
    -- some city `k` is infected by `j₀`
    obtain ⟨p, hp⟩ := hP.irreducible.connected i j₀
    cases p with
    | nil => exact absurd hp (by simp)
    | @cons k _ _ e =>
      have h1 : P.da (u t) k = 0 :=
        Fractions.dq_eq_zero (C := fractions ι) (k := (k, 1)) hu hadm ht (hzero k)
      simp only [Params.da, hzero k, mul_zero, sub_zero] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hP.W_nonneg k j) (hs j).2.2.1).1
        ((mul_eq_zero.1 h1).resolve_left (hx k)) j₀ (Finset.mem_univ j₀)
      exact (mul_eq_zero.1 h2).resolve_left e.down.ne'
  have hy' : ∀ i, (u t).y i ≠ 0 := fun i h => ha' i (hy i h)
  exact mem_inner.2 fun i => ⟨(hs i).1.lt_of_ne' (hx i), (hs i).2.1.lt_of_ne' (ha' i),
    (hs i).2.2.1.lt_of_ne' (hy' i), (hs i).2.2.2.lt_of_ne' fun h => hy' i (hz i h)⟩

/-- **Without infection at time `0` there is none later.** -/
theorem no_infection (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∉ infected ι) {t : ℝ} (ht : 0 ≤ t) (i : ι) : (u t).a i = 0 ∧ (u t).y i = 0 := by
  have hadm : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => stays_admissible hP hu h0 ht
  have hIa : ∀ i, (u 0).a i = 0 := fun i => by_contra fun h => hI ⟨i, Or.inl h⟩
  have hIy : ∀ i, (u 0).y i = 0 := fun i => by_contra fun h => hI ⟨i, Or.inr h⟩
  have hW := hP.W_nonneg
  have hC1 : 0 ≤ ∑ i, ∑ j, P.W i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  have hC2 : 0 ≤ ∑ i, P.α i := Finset.sum_nonneg fun i _ => (hP.α_pos i).le
  let f : ι ⊕ ι → ℝ → ℝ := Sum.elim (fun i t => -(u t).a i) fun i t => -(u t).y i
  have key : ∀ k t, 0 ≤ t → 0 ≤ f k t := by
    refine fun k t ht => nonneg_of_quasipositive (f := f)
      (f' := Sum.elim (fun i t => -P.da (u t) i) fun i t => -P.dy (u t) i)
      (C := ∑ i, ∑ j, P.W i j + ∑ i, P.α i) (add_nonneg hC1 hC2) ?_ ?_ ?_ k ht
    · rintro (i | i) t ht
      · exact (State.hasDerivWithinAt_a (hu t ht) i).neg
      · exact (State.hasDerivWithinAt_y (hu t ht) i).neg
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
      have hy : ∀ j, (u t).y j ≤ S := fun j => (neg_neg ((u t).y j)).ge.trans (hle (Sum.inr j))
      rcases k with i | i
      · change _ ≤ -P.da (u t) i
        have h1 : ∑ j, P.W i j * (u t).y j ≤ (∑ i, ∑ j, P.W i j) * S := by
          calc ∑ j, P.W i j * (u t).y j ≤ ∑ j, P.W i j * S :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (hW i j)
            _ = (∑ j, P.W i j) * S := (Finset.sum_mul _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, P.W i j)
                (fun i _ => Finset.sum_nonneg fun j _ => hW i j) (Finset.mem_univ i)) hS0
        have h2 : (u t).x i ≤ 1 := by
          linarith [(u t).sum_eq_one i, (hs i).2.1, (hs i).2.2.1, (hs i).2.2.2]
        have h3 := mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
          mul_nonneg (hW i j) (hs j).2.2.1)
        have h4 := mul_nonneg (hP.αμ_pos i).le (hs i).2.1
        have h5 := mul_nonneg hC2 hS0
        simp only [Params.da]
        linarith
      · change _ ≤ -P.dy (u t) i
        have h1 := mul_le_mul_of_nonneg_left (ha i) (hP.α_pos i).le
        have h2 := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := P.α)
          (fun i _ => (hP.α_pos i).le) (Finset.mem_univ i)) hS0
        have h3 := mul_nonneg (hP.γμ_pos i).le (hs i).2.2.1
        have h4 := mul_nonneg hC1 hS0
        simp only [Params.dy]
        linarith
  exact ⟨le_antisymm (neg_nonneg.1 (key (Sum.inl i) t ht)) (hadm t ht i).2.1,
    le_antisymm (neg_nonneg.1 (key (Sum.inr i) t ht)) (hadm t ht i).2.2.1⟩

end SIRS.Latency
