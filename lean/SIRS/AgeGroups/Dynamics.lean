module

public import SIRS.AgeGroups.Unique
public import SIRS.Demography.Fractions

@[expose] public section

/-!
# SIR with age groups: solutions exist

Every state of `B` is the start of a solution for all times `t ≥ 0`, and it stays in `B` (Theorem 3.1 of the
paper together with the remark before it). The general tool is `Fractions.exists_solution`.
-/

open Set Filter Topology

namespace SIRS.AgeGroups

variable {n : ℕ}

/-- The immune, the susceptible and the infective fraction of each group. -/
noncomputable def fractions (n : ℕ) : Fractions (State n) (Fin n ⊕ Fin n ⊕ Fin n) where
  q k s := k.elim (fun i => 1 - s.1 i - s.2 i) (Sum.elim s.1 s.2)
  dq k s := k.elim (fun i => -(s.1 i + s.2 i)) (Sum.elim s.1 s.2)
  hasDeriv := by
    intro k u u' S t h
    have h1 : ∀ i, HasDerivWithinAt (fun τ => (u τ).1 i) (u'.1 i) S t := fun i =>
      (hasDerivWithinAt_pi.1 (hasFDerivAt_fst.comp_hasDerivWithinAt t h)) i
    have h2 : ∀ i, HasDerivWithinAt (fun τ => (u τ).2 i) (u'.2 i) S t := fun i =>
      (hasDerivWithinAt_pi.1 (hasFDerivAt_snd.comp_hasDerivWithinAt t h)) i
    rcases k with i | i | i
    · exact (((h1 i).const_sub 1).sub (h2 i)).congr_deriv (by simp only [Sum.elim_inl]; ring)
    · exact h1 i
    · exact h2 i
  smooth := by
    rintro (i | i | i)
    · change ContDiff ℝ 1 fun s : State n => 1 - s.1 i - s.2 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State n => s.1 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State n => s.2 i
      fun_prop
  continuous_dq := by
    rintro (i | i | i)
    · change Continuous fun s : State n => -(s.1 i + s.2 i)
      fun_prop
    · change Continuous fun s : State n => s.1 i
      fun_prop
    · change Continuous fun s : State n => s.2 i
      fun_prop
  inj s s' h := Prod.ext (funext fun i => h (.inr (.inl i))) (funext fun i => h (.inr (.inr i)))
  compact := by
    refine (isCompact_Icc (a := (0 : State n)) (b := 1)).of_isClosed_subset ?_ fun s hs => ?_
    · rw [ofPred_forall]
      refine isClosed_iInter ?_
      rintro (i | i | i)
      · exact isClosed_le continuous_const (by change Continuous fun s : State n => 1 - s.1 i - s.2 i; fun_prop)
      · exact isClosed_le continuous_const (by change Continuous fun s : State n => s.1 i; fun_prop)
      · exact isClosed_le continuous_const (by change Continuous fun s : State n => s.2 i; fun_prop)
    · have h0 : ∀ i, 0 ≤ 1 - s.1 i - s.2 i := fun i => hs (.inl i)
      have h1 : ∀ i, 0 ≤ s.1 i := fun i => hs (.inr (.inl i))
      have h2 : ∀ i, 0 ≤ s.2 i := fun i => hs (.inr (.inr i))
      exact ⟨⟨h1, h2⟩, fun i => show s.1 i ≤ 1 by linarith [h0 i, h2 i],
        fun i => show s.2 i ≤ 1 by linarith [h0 i, h1 i]⟩
  le_one s hs := by
    have h0 : ∀ i, 0 ≤ 1 - s.1 i - s.2 i := fun i => hs (.inl i)
    have h1 : ∀ i, 0 ≤ s.1 i := fun i => hs (.inr (.inl i))
    have h2 : ∀ i, 0 ≤ s.2 i := fun i => hs (.inr (.inr i))
    rintro (i | i | i)
    · change 1 - s.1 i - s.2 i ≤ 1
      linarith [h1 i, h2 i]
    · change s.1 i ≤ 1
      linarith [h0 i, h2 i]
    · change s.2 i ≤ 1
      linarith [h0 i, h1 i]

theorem adm_eq : (fractions n).adm = box n := by
  ext s
  constructor
  · intro h i
    have h0 : 0 ≤ 1 - s.1 i - s.2 i := h (.inl i)
    exact ⟨h (.inr (.inl i)), h (.inr (.inr i)), by linarith⟩
  · intro h
    rintro (i | i | i)
    · change 0 ≤ 1 - s.1 i - s.2 i
      linarith [(h i).2.2]
    · exact (h i).1
    · exact (h i).2.1

namespace Params

variable {P : Params n}

theorem contDiff_before {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ℝ} {x : E → Fin n → ℝ}
    (ha : ContDiff ℝ 1 a) (hx : ∀ j, ContDiff ℝ 1 fun s => x s j) (i : Fin n) :
    ContDiff ℝ 1 fun s => before (a s) (x s) i := by
  by_cases hi : i.val = 0
  · simpa only [before_zero _ _ hi] using ha
  · simpa only [before_pos _ _ hi] using hx _

theorem contDiff_field (P : Params n) : ContDiff ℝ 1 P.field := by
  have hf : ∀ i, ContDiff ℝ 1 fun s : State n => P.force s.2 i := fun i => by
    unfold force
    fun_prop
  have h1 : ∀ i, ContDiff ℝ 1 fun s : State n =>
      before ((1 - P.φ) * P.births) (fun j => P.ρ j * P.N j * s.1 j) i := fun i =>
    contDiff_before contDiff_const (fun j => by fun_prop) i
  have h2 : ∀ i, ContDiff ℝ 1 fun s : State n => before 0 (fun j => P.ρ j * P.N j * s.2 j) i := fun i =>
    contDiff_before contDiff_const (fun j => by fun_prop) i
  unfold field
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_pi.2 fun i => ?_)
  · have := hf i
    have := h1 i
    simp only [div_eq_mul_inv]
    fun_prop
  · have := hf i
    have := h2 i
    simp only [div_eq_mul_inv]
    fun_prop

theorem before_nonneg {a : ℝ} {x : Fin n → ℝ} (ha : 0 ≤ a) (hx : ∀ j, 0 ≤ x j) (i : Fin n) : 0 ≤ before a x i := by
  by_cases hi : i.val = 0
  · rwa [before_zero _ _ hi]
  · rw [before_pos _ _ hi]
    exact hx _

/-- A weight that is `1` for `T = 1` and satisfies `T * share T ≤ 1`. -/
noncomputable def share (T : ℝ) : ℝ := 2 / (1 + T ^ 2)

theorem share_nonneg (T : ℝ) : 0 ≤ share T := by
  unfold share
  positivity

theorem mul_share_le (T : ℝ) : T * share T ≤ 1 := by
  rw [share, mul_div_assoc', div_le_one (by positivity)]
  linarith [sq_nonneg (T - 1)]

theorem share_one : share 1 = 1 := by norm_num [share]

/-- The model, written with the fractions `R`, `S`, `I` of immune, susceptible and infective people such that
no fraction can become negative, even if they do not add up to `1`. -/
noncomputable def openField (P : Params n) (R S I : Fin n → ℝ) : State n :=
  (fun i => -P.force I i * S i
      + before ((1 - P.φ) * P.births) (fun j => P.ρ j * P.N j * (S j * share (S j + I j + R j))) i / P.N i
        * (S i + I i + R i) - (P.ρ i + P.μ i + P.θ i) * S i + P.ε i * R i,
    fun i => P.force I i * S i
      + before 0 (fun j => P.ρ j * P.N j * (I j * share (S j + I j + R j))) i / P.N i * (S i + I i + R i)
      - (P.ρ i + P.μ i + P.γ i) * I i)

theorem field_eq_openField (P : Params n) (s : State n) :
    P.field s = P.openField (fun i => 1 - s.1 i - s.2 i) s.1 s.2 := by
  have h : ∀ i, s.1 i + s.2 i + (1 - s.1 i - s.2 i) = 1 := fun i => by ring
  simp only [field, openField, h, share_one, mul_one]
  refine Prod.ext (funext fun i => ?_) rfl
  simp only
  ring

theorem contDiff_openField (P : Params n) :
    ContDiff ℝ 1 fun p : Fin n ⊕ Fin n ⊕ Fin n → ℝ =>
      P.openField (fun i => p (.inl i)) (fun i => p (.inr (.inl i))) fun i => p (.inr (.inr i)) := by
  have hf : ∀ i, ContDiff ℝ 1 fun p : Fin n ⊕ Fin n ⊕ Fin n → ℝ => P.force (fun i => p (.inr (.inr i))) i :=
    fun i => by
      unfold force
      fun_prop
  have hw : ∀ j, ContDiff ℝ 1 fun p : Fin n ⊕ Fin n ⊕ Fin n → ℝ =>
      share (p (.inr (.inl j)) + p (.inr (.inr j)) + p (.inl j)) := fun j => by
    unfold share
    exact ContDiff.div (by fun_prop) (by fun_prop) fun p => by positivity
  have h1 := fun i => contDiff_before (E := Fin n ⊕ Fin n ⊕ Fin n → ℝ) (a := fun _ => (1 - P.φ) * P.births)
    (x := fun p j => P.ρ j * P.N j * (p (.inr (.inl j)) *
      share (p (.inr (.inl j)) + p (.inr (.inr j)) + p (.inl j)))) contDiff_const
    (fun j => by have := hw j; fun_prop) i
  have h2 := fun i => contDiff_before (E := Fin n ⊕ Fin n ⊕ Fin n → ℝ) (a := fun _ => 0)
    (x := fun p j => P.ρ j * P.N j * (p (.inr (.inr j)) *
      share (p (.inr (.inl j)) + p (.inr (.inr j)) + p (.inl j)))) contDiff_const
    (fun j => by have := hw j; fun_prop) i
  unfold openField
  simp only [div_eq_mul_inv]
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_pi.2 fun i => ?_)
  · have := hf i
    have := h1 i
    fun_prop
  · have := hf i
    have := h2 i
    fun_prop

/-- **Existence.** -/
theorem Valid.exists_solution (hP : P.Valid) {s : State n} (hs : s ∈ box n) :
    ∃ u : ℝ → State n, u 0 = s ∧ Solves P.field u ∧ ∀ t, 0 ≤ t → u t ∈ box n := by
  rw [← adm_eq] at hs ⊢
  refine (fractions n).exists_solution (F := P.field)
    (G := fun p => P.openField (fun i => p (.inl i)) (fun i => p (.inr (.inl i))) fun i => p (.inr (.inr i)))
    (contDiff_openField P) (fun s => field_eq_openField P s) (fun p hp k hk => ?_) hs
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℝ, R = fun i => p (.inl i) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin n → ℝ, S = fun i => p (.inr (.inl i)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Fin n → ℝ, I = fun i => p (.inr (.inr i)) := ⟨_, rfl⟩
  have hR0 : ∀ i, 0 ≤ R i := fun i => by rw [hR]; exact hp _
  have hS0 : ∀ i, 0 ≤ S i := fun i => by rw [hS]; exact hp _
  have hI0 : ∀ i, 0 ≤ I i := fun i => by rw [hI]; exact hp _
  have hT0 : ∀ i, 0 ≤ S i + I i + R i := fun i => add_nonneg (add_nonneg (hS0 i) (hI0 i)) (hR0 i)
  have hρ : ∀ i, 0 ≤ P.ρ i * P.N i := fun i => by
    refine mul_nonneg ?_ (hP.N_pos i).le
    rcases (by omega : i.val + 1 < n ∨ i.val + 1 = n) with h | h
    · exact (hP.ρ_pos i h).le
    · exact (hP.ρ_last i h).ge
  have hb : 0 ≤ (1 - P.φ) * P.births := mul_nonneg (sub_nonneg.2 hP.φ_mem.2) hP.births_pos.le
  have hA := fun i => div_nonneg (before_nonneg hb (fun j => mul_nonneg (hρ j)
    (mul_nonneg (hS0 j) (share_nonneg (S j + I j + R j)))) i) (hP.N_pos i).le
  have hB := fun i => div_nonneg (before_nonneg le_rfl (fun j => mul_nonneg (hρ j)
    (mul_nonneg (hI0 j) (share_nonneg (S j + I j + R j)))) i) (hP.N_pos i).le
  rcases k with i | i | i
  · replace hk : R i = 0 := by rw [hR]; exact hk
    change 0 ≤ -((P.openField _ _ _).1 i + (P.openField _ _ _).2 i)
    rw [← hR, ← hS, ← hI]
    -- at most as many people enter as leave
    have h1 : before ((1 - P.φ) * P.births) (fun j => P.ρ j * P.N j * (S j * share (S j + I j + R j))) i / P.N i
        + before 0 (fun j => P.ρ j * P.N j * (I j * share (S j + I j + R j))) i / P.N i
        ≤ P.ρ i + P.μ i := by
      rw [← hP.balance i, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (hP.N_pos i).le
      by_cases hi : i.val = 0
      · simp only [before_zero _ _ hi]
        linarith [mul_nonneg hP.φ_mem.1 hP.births_pos.le]
      · simp only [before_pos _ _ hi]
        generalize (⟨i.val - 1, by omega⟩ : Fin n) = j
        have h2 : S j * share (S j + I j + R j) + I j * share (S j + I j + R j) ≤ 1 := by
          linarith [mul_share_le (S j + I j + R j), mul_nonneg (hR0 j) (share_nonneg (S j + I j + R j))]
        linarith [mul_le_mul_of_nonneg_left h2 (hρ j)]
    have h3 := mul_le_mul_of_nonneg_right h1 (add_nonneg (hS0 i) (hI0 i))
    have h4 := mul_nonneg (hP.θ_nonneg i) (hS0 i)
    have h5 := mul_nonneg (hP.γ_nonneg i) (hI0 i)
    simp only [openField, hk, add_zero, mul_zero] at h3 ⊢
    linarith
  · replace hk : S i = 0 := by rw [hS]; exact hk
    suffices h : 0 ≤ (P.openField R S I).1 i by
      rw [hR, hS, hI] at h
      exact h
    have h1 := mul_nonneg (hA i) (hT0 i)
    have h2 := mul_nonneg (hP.ε_nonneg i) (hR0 i)
    simp only [openField]
    rw [hk] at h1 ⊢
    linarith
  · replace hk : I i = 0 := by rw [hI]; exact hk
    suffices h : 0 ≤ (P.openField R S I).2 i by
      rw [hR, hS, hI] at h
      exact h
    have h1 := mul_nonneg (hB i) (hT0 i)
    have h2 := mul_nonneg (hP.force_nonneg hI0 i) (hS0 i)
    simp only [openField]
    rw [hk] at h1 ⊢
    linarith

end Params

end SIRS.AgeGroups
