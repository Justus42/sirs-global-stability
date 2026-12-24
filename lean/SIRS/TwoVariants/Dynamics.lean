module

public import SIRS.TwoVariants.Statement
public import SIRS.Demography.Fractions

@[expose] public section

/-!
# Two variants: solutions, and exchanging the variants

* `exists_unique_solution`: every admissible start has exactly one solution, and it stays
  admissible;
* `Params.swap`, `State.swap`: the model with the variants exchanged.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

variable {ι : Type*}

/-- Nonnegative infection rates, positive recovery rates and rates of losing immunity. -/
structure Params.Nonneg (P : Params ι) : Prop where
  W_nonneg : ∀ i j, 0 ≤ P.W i j
  M_nonneg : ∀ i j, 0 ≤ P.M i j
  γ₁_pos : ∀ i, 0 < P.γ₁ i
  γ₂_pos : ∀ i, 0 < P.γ₂ i
  δ₁_pos : ∀ i, 0 < P.δ₁ i
  δ₂_pos : ∀ i, 0 < P.δ₂ i

namespace State

theorem sum_eq_one (s : State ι) (i : ι) : s.x i + s.u i + s.v i + s.p i + s.q i = 1 := by
  simp only [x]; ring

theorem continuous_u (i : ι) : Continuous fun s : State ι => s.u i :=
  (continuous_apply i).comp continuous_fst

theorem continuous_v (i : ι) : Continuous fun s : State ι => s.v i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

theorem continuous_p (i : ι) : Continuous fun s : State ι => s.p i :=
  (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

theorem continuous_q (i : ι) : Continuous fun s : State ι => s.q i :=
  (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

theorem continuous_x (i : ι) : Continuous fun s : State ι => s.x i :=
  (((continuous_const.sub (continuous_u i)).sub (continuous_v i)).sub (continuous_p i)).sub
    (continuous_q i)

/-- Exchange of the variants. -/
def swap (s : State ι) : State ι := (s.v, s.u, s.q, s.p)

theorem swap_swap (s : State ι) : s.swap.swap = s := rfl

theorem swap_x (s : State ι) : s.swap.x = s.x := by
  funext i
  simp only [x, swap, u, v, p, q]
  ring

theorem continuous_swap : Continuous (swap : State ι → State ι) := by
  unfold swap u v p q
  fun_prop

theorem swap_mem_admissible {s : State ι} (hs : s ∈ admissible ι) : s.swap ∈ admissible ι :=
  fun i => ⟨by rw [swap_x]; exact (hs i).1, (hs i).2.2.1, (hs i).2.1, (hs i).2.2.2.2,
    (hs i).2.2.2.1⟩

end State

/-- The model with the variants exchanged. -/
def Params.swap (P : Params ι) : Params ι := ⟨P.M, P.W, P.γ₂, P.γ₁, P.δ₂, P.δ₁⟩

theorem Params.Nonneg.swap {P : Params ι} (hP : P.Nonneg) : P.swap.Nonneg :=
  ⟨hP.M_nonneg, hP.W_nonneg, hP.γ₂_pos, hP.γ₁_pos, hP.δ₂_pos, hP.δ₁_pos⟩

variable [Fintype ι]

theorem State.dist_swap (s s' : State ι) : dist s.swap s'.swap = dist s s' := by
  simp only [State.swap, State.u, State.v, State.p, State.q, Prod.dist_eq]
  rw [max_comm (dist s.2.2.2 _), ← max_assoc, max_comm (dist s.2.1 _), max_assoc]

section Derivatives

variable {z : ℝ → State ι} {z' : State ι} {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt z z' S t)

include h

theorem State.hasDerivWithinAt_u (i : ι) : HasDerivWithinAt (fun τ => (z τ).u i) (z'.u i) S t :=
  hasDerivWithinAt_pi.1 h.fst i

theorem State.hasDerivWithinAt_v (i : ι) : HasDerivWithinAt (fun τ => (z τ).v i) (z'.v i) S t :=
  hasDerivWithinAt_pi.1 h.snd.fst i

theorem State.hasDerivWithinAt_p (i : ι) : HasDerivWithinAt (fun τ => (z τ).p i) (z'.p i) S t :=
  hasDerivWithinAt_pi.1 h.snd.snd.fst i

theorem State.hasDerivWithinAt_q (i : ι) : HasDerivWithinAt (fun τ => (z τ).q i) (z'.q i) S t :=
  hasDerivWithinAt_pi.1 h.snd.snd.snd i

theorem State.hasDerivWithinAt_swap :
    HasDerivWithinAt (fun τ => (z τ).swap) z'.swap S t :=
  h.snd.fst.prodMk (h.fst.prodMk (h.snd.snd.snd.prodMk h.snd.snd.fst))

end Derivatives

variable {P : Params ι}

theorem Params.swap_field (P : Params ι) (s : State ι) :
    P.swap.field s.swap = (P.field s).swap := by
  have hx := s.swap_x
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext rfl rfl))
  · change s.swap.x i * _ - _ = s.x i * _ - _
    rw [hx]; rfl
  · change s.swap.x i * _ - _ = s.x i * _ - _
    rw [hx]; rfl

theorem solves_swap {z : ℝ → State ι} (hz : Solves P.field z) :
    Solves P.swap.field fun t => (z t).swap := fun t ht => by
  rw [P.swap_field]
  exact State.hasDerivWithinAt_swap (hz t ht)

theorem Params.contDiff_field (P : Params ι) : ContDiff ℝ 1 P.field := by
  unfold field du dv dp dq State.x State.u State.v State.p State.q
  fun_prop

/-! ### Existence and uniqueness -/

/-- The five fractions of every city, numbered `(i, 0)` to `(i, 4)`. -/
def fractions (ι : Type*) [Fintype ι] : Fractions (State ι) (ι × Fin 5) where
  q k s := ![s.x k.1, s.u k.1, s.v k.1, s.p k.1, s.q k.1] k.2
  dq k s := ![-(s.u k.1 + s.v k.1 + s.p k.1 + s.q k.1), s.u k.1, s.v k.1, s.p k.1, s.q k.1] k.2
  hasDeriv := by
    rintro ⟨i, l⟩ z z' S t h
    have h1 := State.hasDerivWithinAt_u h i
    have h2 := State.hasDerivWithinAt_v h i
    have h3 := State.hasDerivWithinAt_p h i
    have h4 := State.hasDerivWithinAt_q h i
    fin_cases l
    · exact ((((h1.const_sub 1).sub h2).sub h3).sub h4).congr_deriv (by
        change -z'.u i - z'.v i - z'.p i - z'.q i = -(z'.u i + z'.v i + z'.p i + z'.q i)
        ring)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  smooth := by
    rintro ⟨i, l⟩
    fin_cases l
    · change ContDiff ℝ 1 fun s : State ι => 1 - s.1 i - s.2.1 i - s.2.2.1 i - s.2.2.2 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.1 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.2.1 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.2.2.1 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State ι => s.2.2.2 i
      fun_prop
  continuous_dq := by
    rintro ⟨i, l⟩
    fin_cases l
    · exact (((State.continuous_u i).add (State.continuous_v i)).add (State.continuous_p i)).add
        (State.continuous_q i) |>.neg
    · exact State.continuous_u i
    · exact State.continuous_v i
    · exact State.continuous_p i
    · exact State.continuous_q i
  inj s s' h := Prod.ext (funext fun i => h (i, 1)) (Prod.ext (funext fun i => h (i, 2))
    (Prod.ext (funext fun i => h (i, 3)) (funext fun i => h (i, 4))))
  compact := by
    refine (isCompact_Icc (a := (0 : State ι)) (b := 1)).of_isClosed_subset ?_ fun s hs => ?_
    · simp only [ofPred_forall]
      refine isClosed_iInter fun ⟨i, l⟩ => isClosed_le continuous_const ?_
      fin_cases l
      · exact State.continuous_x i
      · exact State.continuous_u i
      · exact State.continuous_v i
      · exact State.continuous_p i
      · exact State.continuous_q i
    · have h (i : ι) : 0 ≤ s.x i ∧ 0 ≤ s.u i ∧ 0 ≤ s.v i ∧ 0 ≤ s.p i ∧ 0 ≤ s.q i :=
        ⟨hs (i, 0), hs (i, 1), hs (i, 2), hs (i, 3), hs (i, 4)⟩
      refine ⟨⟨fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2.1,
        fun i => (h i).2.2.2.2⟩, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · change s.u i ≤ 1
        linarith [s.sum_eq_one i, h i]
      · change s.v i ≤ 1
        linarith [s.sum_eq_one i, h i]
      · change s.p i ≤ 1
        linarith [s.sum_eq_one i, h i]
      · change s.q i ≤ 1
        linarith [s.sum_eq_one i, h i]
  le_one s hs := by
    rintro ⟨i, l⟩
    have h : 0 ≤ s.x i ∧ 0 ≤ s.u i ∧ 0 ≤ s.v i ∧ 0 ≤ s.p i ∧ 0 ≤ s.q i :=
      ⟨hs (i, 0), hs (i, 1), hs (i, 2), hs (i, 3), hs (i, 4)⟩
    have h1 := s.sum_eq_one i
    fin_cases l
    · change s.x i ≤ 1
      linarith
    · change s.u i ≤ 1
      linarith
    · change s.v i ≤ 1
      linarith
    · change s.p i ≤ 1
      linarith
    · change s.q i ≤ 1
      linarith

theorem adm_eq : (fractions ι).adm = admissible ι := by
  ext s
  exact ⟨fun h i => ⟨h (i, 0), h (i, 1), h (i, 2), h (i, 3), h (i, 4)⟩, fun h ⟨i, l⟩ => by
    fin_cases l
    · exact (h i).1
    · exact (h i).2.1
    · exact (h i).2.2.1
    · exact (h i).2.2.2.1
    · exact (h i).2.2.2.2⟩

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution (hP : P.Nonneg) {s : State ι} (hs : s ∈ admissible ι) :
    ∃ z : ℝ → State ι, z 0 = s ∧ Solves P.field z ∧ (∀ t, 0 ≤ t → z t ∈ admissible ι) ∧
      ∀ z' : ℝ → State ι, z' 0 = s → Solves P.field z' → ∀ t, 0 ≤ t → z' t = z t := by
  rw [← adm_eq] at hs ⊢
  obtain ⟨z, hz0, hz, hadm⟩ := (fractions ι).exists_solution (F := P.field)
    (G := fun f => (fun i => f (i, 0) * ∑ j, P.W i j * f (j, 1) - P.γ₁ i * f (i, 1),
      fun i => f (i, 0) * ∑ j, P.M i j * f (j, 2) - P.γ₂ i * f (i, 2),
      fun i => P.γ₁ i * f (i, 1) - P.δ₁ i * f (i, 3),
      fun i => P.γ₂ i * f (i, 2) - P.δ₂ i * f (i, 4)))
    (by fun_prop) (fun s => rfl) (fun f hf k hk => by
      obtain ⟨i, l⟩ := k
      have hu : 0 ≤ ∑ j, P.W i j * f (j, 1) := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hP.W_nonneg i j) (hf _)
      have hv : 0 ≤ ∑ j, P.M i j * f (j, 2) := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hP.M_nonneg i j) (hf _)
      fin_cases l
      · replace hk : f (i, 0) = 0 := hk
        change 0 ≤ -(f (i, 0) * ∑ j, P.W i j * f (j, 1) - P.γ₁ i * f (i, 1)
          + (f (i, 0) * ∑ j, P.M i j * f (j, 2) - P.γ₂ i * f (i, 2))
          + (P.γ₁ i * f (i, 1) - P.δ₁ i * f (i, 3)) + (P.γ₂ i * f (i, 2) - P.δ₂ i * f (i, 4)))
        have h3 := mul_nonneg (hP.δ₁_pos i).le (hf (i, 3))
        have h4 := mul_nonneg (hP.δ₂_pos i).le (hf (i, 4))
        rw [hk]
        linarith
      · replace hk : f (i, 1) = 0 := hk
        change 0 ≤ f (i, 0) * ∑ j, P.W i j * f (j, 1) - P.γ₁ i * f (i, 1)
        have h1 := mul_nonneg (hf (i, 0)) hu
        rw [hk]
        linarith
      · replace hk : f (i, 2) = 0 := hk
        change 0 ≤ f (i, 0) * ∑ j, P.M i j * f (j, 2) - P.γ₂ i * f (i, 2)
        have h1 := mul_nonneg (hf (i, 0)) hv
        rw [hk]
        linarith
      · replace hk : f (i, 3) = 0 := hk
        change 0 ≤ P.γ₁ i * f (i, 1) - P.δ₁ i * f (i, 3)
        have h1 := mul_nonneg (hP.γ₁_pos i).le (hf (i, 1))
        rw [hk]
        linarith
      · replace hk : f (i, 4) = 0 := hk
        change 0 ≤ P.γ₂ i * f (i, 2) - P.δ₂ i * f (i, 4)
        have h1 := mul_nonneg (hP.γ₂_pos i).le (hf (i, 2))
        rw [hk]
        linarith) hs
  exact ⟨z, hz0, hz, hadm, fun z' h0 hz' t ht =>
    hz'.eq_of_eq P.contDiff_field.locallyLipschitz hz (h0.trans hz0.symm) ht⟩

/-- Solutions stay admissible. -/
theorem stays_admissible (hP : P.Nonneg) {z : ℝ → State ι} (hz : Solves P.field z)
    (h0 : z 0 ∈ admissible ι) {t : ℝ} (ht : 0 ≤ t) : z t ∈ admissible ι := by
  obtain ⟨z', -, -, hadm, huniq⟩ := exists_unique_solution hP h0
  exact huniq z rfl hz t ht ▸ hadm t ht

end SIRS.TwoVariants
