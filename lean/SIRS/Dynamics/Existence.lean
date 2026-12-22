module

public import SIRS.Model

@[expose] public section

/-!
# Solutions exist for all times, are unique and stay admissible

For any number of cities, `0 ≤ W i j`, `0 ≤ γ i`, `0 ≤ δ i`:

* `Params.globalExistence`: every admissible start has a solution for all `t ≥ 0`, and it stays
  admissible;
* `Params.IsSolution.eq_of_eq`: two solutions with the same start agree for all `t ≥ 0`;
* `Params.IsSolution.admissible`: *every* solution with an admissible start stays admissible.

Idea: replace `y i`, `z i` on the right-hand side by their values cut off to `[0, 1]`. The new
right-hand side is bounded, so Picard-Lindelöf gives solutions on `[0, T]` for every `T`. They stay
admissible, and there the cut-off changes nothing.
-/

open Set Filter Topology

namespace SIRS

/-! ### Two general lemmas -/

/-- The square of the negative part is differentiable. -/
theorem hasDerivAt_negPart_sq (a : ℝ) :
    HasDerivAt (fun r : ℝ => max (-r) 0 ^ 2) (-2 * max (-a) 0) a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (-2 * max (-a) 0) a := by
      rw [max_eq_left (by linarith)]
      simpa using hasDerivAt_pow 2 a
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with r hr
    rw [max_eq_left (by linarith [mem_Iio.1 hr])]
    ring
  · rw [hasDerivAt_iff_isLittleO]
    have h2 : (fun r : ℝ => r ^ 2) =o[𝓝 0] fun r : ℝ => r := by
      simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) one_lt_two
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun r => ?_)).trans_isLittleO
      (h2.congr_right fun r => (sub_zero r).symm)
    have h3 : max (-r) 0 ≤ |r| := max_le (neg_le_abs r) (abs_nonneg r)
    have h4 : max (-r) 0 ^ 2 ≤ |r| ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h3 2
    simpa [abs_of_nonneg (sq_nonneg (max (-r) 0))] using h4
  · have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-2 * max (-a) 0) a := by
      rw [max_eq_right (by linarith), mul_zero]
      exact hasDerivAt_const a 0
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with r hr
    rw [max_eq_right (by linarith [mem_Ioi.1 hr])]
    ring

/-- Finitely many functions stay nonnegative if, whenever one of them is negative, its derivative
is bounded below by `-C` times the sum of all negative parts. -/
theorem nonneg_of_quasipositive {κ : Type*} [Fintype κ] {f f' : κ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k t, 0 ≤ t → HasDerivWithinAt (f k) (f' k t) (Ici 0) t) (h0 : ∀ k, 0 ≤ f k 0)
    (hq : ∀ k t, 0 ≤ t → f k t < 0 → -(C * ∑ l, max (-f l t) 0) ≤ f' k t) (k : κ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ f k t := by
  set N : κ → ℝ → ℝ := fun l τ => max (-f l τ) 0 with hN
  have hN0 : ∀ l τ, 0 ≤ N l τ := fun l τ => le_max_right _ _
  set D : ℝ := 2 * C * Fintype.card κ with hD
  -- `φ = ∑ N²` satisfies `φ' ≤ D φ`, so `φ exp (-D t)` does not increase
  set φ : ℝ → ℝ := fun τ => ∑ l, N l τ ^ 2 with hφ
  have hφd : ∀ τ, 0 ≤ τ →
      HasDerivWithinAt φ (∑ l, -2 * N l τ * f' l τ) (Ici 0) τ := fun τ hτ =>
    HasDerivWithinAt.fun_sum fun l _ =>
      (hasDerivAt_negPart_sq (f l τ)).comp_hasDerivWithinAt τ (hf l τ hτ)
  have hle : ∀ τ, 0 ≤ τ → ∑ l, -2 * N l τ * f' l τ ≤ D * φ τ := by
    intro τ hτ
    have h1 : ∀ l, -2 * N l τ * f' l τ ≤ 2 * C * (N l τ * ∑ m, N m τ) := by
      intro l
      rcases lt_or_ge (f l τ) 0 with h | h
      · have := mul_le_mul_of_nonneg_left (hq l τ hτ h) (hN0 l τ)
        change N l τ * -(C * ∑ m, N m τ) ≤ _ at this
        linarith
      · have : N l τ = 0 := max_eq_right (by linarith)
        simp [this]
    have h2 : (∑ l, N l τ) ^ 2 ≤ Fintype.card κ * ∑ l, N l τ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    calc ∑ l, -2 * N l τ * f' l τ ≤ ∑ l, 2 * C * (N l τ * ∑ m, N m τ) :=
          Finset.sum_le_sum fun l _ => h1 l
      _ = 2 * C * (∑ l, N l τ) ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ 2 * C * (Fintype.card κ * ∑ l, N l τ ^ 2) := by gcongr
      _ = D * φ τ := by rw [hD, hφ]; ring
  have hψ : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => φ τ * Real.exp (-D * τ))
      ((∑ l, -2 * N l τ * f' l τ) * Real.exp (-D * τ) + φ τ * (Real.exp (-D * τ) * -D))
      (Ici 0) τ := fun τ hτ => by
    have he : HasDerivAt (fun τ => Real.exp (-D * τ)) (Real.exp (-D * τ) * -D) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-D)).exp
    exact (hφd τ hτ).mul he.hasDerivWithinAt
  have hanti : AntitoneOn (fun τ => φ τ * Real.exp (-D * τ)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun τ hτ => (hψ τ hτ).continuousWithinAt)
      (fun τ hτ => (hψ τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
    have h1 := hle τ (interior_subset hτ)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-D * τ)).le
    linarith
  have hφ0 : φ 0 = 0 := Finset.sum_eq_zero fun l _ => by
    have : N l 0 = 0 := max_eq_right (by linarith [h0 l])
    simp [this]
  have h1 := hanti self_mem_Ici ht ht
  simp only [hφ0, zero_mul] at h1
  have h2 : φ t ≤ 0 := nonpos_of_mul_nonpos_left h1 (Real.exp_pos _)
  have h3 : N k t ^ 2 ≤ φ t :=
    Finset.single_le_sum (f := fun l => N l t ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ k)
  have h4 : N k t = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h3.trans h2) (sq_nonneg _))
  have h5 : -f k t ≤ N k t := le_max_left _ _
  linarith

/-- Uniqueness on `[0, T]` for a locally Lipschitz right-hand side. -/
theorem eqOn_of_solutions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E}
    (hv : LocallyLipschitz v) {T : ℝ} {f g : ℝ → E}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (v (f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (v (g t)) (Icc 0 T) t) (h0 : f 0 = g 0) :
    EqOn f g (Icc 0 T) := by
  have hfc : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht).continuousWithinAt
  obtain ⟨K, hK⟩ := (hv.locallyLipschitzOn (s := f '' Icc 0 T ∪ g '' Icc 0 T))
    |>.exists_lipschitzOnWith_of_compact
      ((isCompact_Icc.image_of_continuousOn hfc).union (isCompact_Icc.image_of_continuousOn hgc))
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => v)
    (s := fun _ => f '' Icc 0 T ∪ g '' Icc 0 T) (fun _ _ => hK) hfc
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl (mem_image_of_mem f (Ico_subset_Icc_self ht))) hgc
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr (mem_image_of_mem g (Ico_subset_Icc_self ht))) h0

/-- A bounded, locally Lipschitz right-hand side has a solution for all `t ≥ 0`. -/
theorem exists_solution_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → E} (hv : LocallyLipschitz v) {L : NNReal}
    (hL : ∀ s, ‖v s‖ ≤ L) (s : E) :
    ∃ u : ℝ → E, u 0 = s ∧ ∀ t, 0 ≤ t → HasDerivWithinAt u (v (u t)) (Ici 0) t := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.proper ℝ E
  -- a solution on `[0, n]` for every `n`
  have hloc : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = s ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt α (v (α t)) (Icc 0 (n : ℝ)) t := by
    intro n
    obtain ⟨K, hK⟩ := (hv.locallyLipschitzOn (s := Metric.closedBall s (L * n : NNReal)))
      |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    have hP : IsPicardLindelof (fun _ => v) (⟨0, left_mem_Icc.2 n.cast_nonneg⟩ : Icc (0 : ℝ) n)
        s (L * n) 0 L K :=
      { lipschitzOnWith := fun _ _ => hK
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hL x
        mul_max_le := by simp }
    exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using hloc
  -- they agree where they are both defined
  have hagree : ∀ m n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ m → t ≤ n → α m t = α n t := by
    intro m n t h0 hm hn
    have hsub : ∀ k : ℕ, t ≤ k → ∀ τ ∈ Icc 0 t,
        HasDerivWithinAt (α k) (v (α k τ)) (Icc 0 t) τ := fun k hk τ hτ =>
      (hα k τ ⟨hτ.1, hτ.2.trans hk⟩).mono (Icc_subset_Icc_right hk)
    exact eqOn_of_solutions hv (hsub m hm) (hsub n hn) ((hα0 m).trans (hα0 n).symm)
      (right_mem_Icc.2 h0)
  refine ⟨fun t => α (⌈t⌉₊ + 1) t, by simpa using hα0 _, fun t ht => ?_⟩
  have hlt : t < (⌈t⌉₊ + 1 : ℕ) := by
    have := Nat.le_ceil t
    push_cast
    linarith
  have h1 : HasDerivWithinAt (α (⌈t⌉₊ + 1)) (v (α (⌈t⌉₊ + 1) t)) (Ici 0) t :=
    (hα (⌈t⌉₊ + 1) t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin (by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt)))
  refine h1.congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with r hr hr'
  refine hagree _ _ r hr ?_ (le_of_lt hr')
  have := Nat.le_ceil r
  push_cast
  linarith

/-! ### The model with cut-off right-hand side -/

/-- Cut-off to `[0, 1]`. -/
def cut (r : ℝ) : ℝ := max 0 (min r 1)

theorem cut_nonneg (r : ℝ) : 0 ≤ cut r := le_max_left _ _

theorem cut_le_one (r : ℝ) : cut r ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem cut_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : cut r = r := by
  rw [cut, min_eq_left h1, max_eq_right h0]

theorem cut_of_neg {r : ℝ} (h : r < 0) : cut r = 0 :=
  max_eq_left ((min_le_left _ _).trans h.le)

/-- The cut-off is at most the positive part. -/
theorem cut_le (r : ℝ) : cut r ≤ r + max (-r) 0 := by
  have h1 := le_max_left (-r) 0
  have h2 := le_max_right (-r) 0
  exact max_le (by linarith) ((min_le_left r 1).trans (by linarith))

theorem lipschitzWith_cut : LipschitzWith 1 cut :=
  (LipschitzWith.id.min_const 1).const_max 0

variable {ι : Type*}

/-- Cut-off of all `y i` and `z i`. -/
def State.cut (s : State ι) : State ι := (fun i => SIRS.cut (s.y i), fun i => SIRS.cut (s.z i))

theorem State.Admissible.y_le_one {s : State ι} (h : s.Admissible) (i : ι) : s.y i ≤ 1 := by
  linarith [s.x_add_y_add_z i, h.x_nonneg i, h.z_nonneg i]

theorem State.Admissible.z_le_one {s : State ι} (h : s.Admissible) (i : ι) : s.z i ≤ 1 := by
  linarith [s.x_add_y_add_z i, h.x_nonneg i, h.y_nonneg i]

theorem State.Admissible.x_le_one {s : State ι} (h : s.Admissible) (i : ι) : s.x i ≤ 1 := by
  linarith [s.x_add_y_add_z i, h.z_nonneg i, h.y_nonneg i]

theorem State.Admissible.cut_eq {s : State ι} (h : s.Admissible) : s.cut = s :=
  Prod.ext (funext fun i => cut_of_mem (h.y_nonneg i) (h.y_le_one i))
    (funext fun i => cut_of_mem (h.z_nonneg i) (h.z_le_one i))

variable [Fintype ι]

theorem State.lipschitzWith_cut : LipschitzWith 1 (State.cut (ι := ι)) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
    ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
  · refine (SIRS.lipschitzWith_cut.dist_le_mul (s.y i) (t.y i)).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact (dist_le_pi_dist s.1 t.1 i).trans (le_max_left _ _)
  · refine (SIRS.lipschitzWith_cut.dist_le_mul (s.z i) (t.z i)).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact (dist_le_pi_dist s.2 t.2 i).trans (le_max_right _ _)

namespace Params

variable {P : Params ι}

theorem contDiff_field (P : Params ι) : ContDiff ℝ 1 P.field := by
  unfold field dy dz State.x State.y State.z
  fun_prop

theorem locallyLipschitz_field (P : Params ι) : LocallyLipschitz P.field :=
  P.contDiff_field.locallyLipschitz

/-- Derivative of a single `y i` along a curve. -/
theorem _root_.SIRS.State.hasDerivWithinAt_y {u : ℝ → State ι} {u' : State ι} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u u' S t) (i : ι) : HasDerivWithinAt (fun τ => (u τ).y i) (u'.y i) S t :=
  hasDerivWithinAt_pi.1 h.fst i

/-- Derivative of a single `z i` along a curve. -/
theorem _root_.SIRS.State.hasDerivWithinAt_z {u : ℝ → State ι} {u' : State ι} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u u' S t) (i : ι) : HasDerivWithinAt (fun τ => (u τ).z i) (u'.z i) S t :=
  hasDerivWithinAt_pi.1 h.snd i

/-- Derivative of a single `x i` along a curve. -/
theorem _root_.SIRS.State.hasDerivWithinAt_x {u : ℝ → State ι} {u' : State ι} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).x i) (-(u'.y i + u'.z i)) S t :=
  (((State.hasDerivWithinAt_y h i).const_sub 1).sub (State.hasDerivWithinAt_z h i)).congr_deriv
    (by ring)

/-- The nonnegativity of the rates; weaker than `Valid`. -/
structure Nonneg (P : Params ι) : Prop where
  W_nonneg : ∀ i j, 0 ≤ P.W i j
  γ_nonneg : ∀ i, 0 ≤ P.γ i
  δ_nonneg : ∀ i, 0 ≤ P.δ i

omit [Fintype ι] in
theorem Valid.nonneg (hP : P.Valid) : P.Nonneg where
  W_nonneg := hP.irreducible.nonneg
  γ_nonneg i := (hP.γ_pos i).le
  δ_nonneg i := (hP.δ_pos i).le

/-- Solutions of the cut-off model stay admissible. -/
theorem admissible_of_cut_solution (hP : P.Nonneg) {u : ℝ → State ι}
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (P.field (u t).cut) (Ici 0) t)
    (h0 : (u 0).Admissible) {t : ℝ} (ht : 0 ≤ t) : (u t).Admissible := by
  set C : ℝ := ∑ i, ∑ j, P.W i j with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hP.W_nonneg i j
  -- bounds for the force of infection
  have hF : ∀ (s : State ι) i, 0 ≤ ∑ j, P.W i j * s.cut.y j ∧ ∑ j, P.W i j * s.cut.y j ≤ C := by
    refine fun s i => ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hP.W_nonneg i j) (cut_nonneg _), ?_⟩
    calc ∑ j, P.W i j * s.cut.y j ≤ ∑ j, P.W i j := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hP.W_nonneg i j) (cut_le_one _)
      _ ≤ C := Finset.single_le_sum (f := fun i => ∑ j, P.W i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hP.W_nonneg i j) (Finset.mem_univ i)
  -- the three groups of functions `x`, `y`, `z`
  let f : ι ⊕ ι ⊕ ι → ℝ → ℝ := Sum.elim (fun i τ => (u τ).x i)
    (Sum.elim (fun i τ => (u τ).y i) (fun i τ => (u τ).z i))
  let f' : ι ⊕ ι ⊕ ι → ℝ → ℝ := Sum.elim
    (fun i τ => -(P.dy (u τ).cut i + P.dz (u τ).cut i))
    (Sum.elim (fun i τ => P.dy (u τ).cut i) (fun i τ => P.dz (u τ).cut i))
  have hN : ∀ (τ : ℝ) (S : Finset (ι ⊕ ι ⊕ ι)), ∑ k ∈ S, max (-f k τ) 0 ≤ ∑ k, max (-f k τ) 0 :=
    fun τ S => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ => le_max_right _ _
  have key : ∀ k τ, 0 ≤ τ → 0 ≤ f k τ := by
    refine fun k τ hτ => nonneg_of_quasipositive (f' := f') hC0 ?_ ?_ ?_ k hτ
    · rintro (i | i | i) τ hτ
      · exact State.hasDerivWithinAt_x (hu τ hτ) i
      · exact State.hasDerivWithinAt_y (hu τ hτ) i
      · exact State.hasDerivWithinAt_z (hu τ hτ) i
    · rintro (i | i | i)
      · exact h0.x_nonneg i
      · exact h0.y_nonneg i
      · exact h0.z_nonneg i
    · classical
      rintro (i | i | i) τ hτ hneg
      · -- `x i < 0`: the cut-off `x i` is at most zero
        change (u τ).x i < 0 at hneg
        change _ ≤ -(P.dy (u τ).cut i + P.dz (u τ).cut i)
        have h1 : (u τ).cut.x i ≤ 0 := by
          have e1 : (u τ).x i = 1 - (u τ).y i - (u τ).z i := rfl
          have e2 : (u τ).cut.x i = 1 - cut ((u τ).y i) - cut ((u τ).z i) := rfl
          have c1 := cut_nonneg ((u τ).y i)
          have c2 := cut_nonneg ((u τ).z i)
          rw [e2]
          rcases le_or_gt 1 ((u τ).y i) with h | h
          · have : cut ((u τ).y i) = 1 := by simp [cut, min_eq_right h]
            linarith
          rcases le_or_gt 1 ((u τ).z i) with h' | h'
          · have : cut ((u τ).z i) = 1 := by simp [cut, min_eq_right h']
            linarith
          rw [cut_of_mem (by linarith) h.le, cut_of_mem (by linarith) h'.le]
          linarith
        have h2 := mul_nonneg (neg_nonneg.2 h1) (hF (u τ) i).1
        have h3 := mul_nonneg (hP.δ_nonneg i) (cut_nonneg ((u τ).z i))
        have h4 : 0 ≤ C * ∑ l, max (-f l τ) 0 :=
          mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => le_max_right _ _)
        have e3 : (u τ).cut.z i = cut ((u τ).z i) := rfl
        simp only [dy, dz, e3]
        linarith
      · -- `y i < 0`
        change (u τ).y i < 0 at hneg
        change _ ≤ P.dy (u τ).cut i
        have e0 : (u τ).cut.y i = 0 := cut_of_neg hneg
        have h1 := hN τ {Sum.inl i, Sum.inr (Sum.inl i), Sum.inr (Sum.inr i)}
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
        change max (-(u τ).x i) 0 + (max (-(u τ).y i) 0 + max (-(u τ).z i) 0) ≤ _ at h1
        have h2 : -(∑ l, max (-f l τ) 0) ≤ (u τ).cut.x i := by
          have e1 : (u τ).x i = 1 - (u τ).y i - (u τ).z i := rfl
          have e2 : (u τ).cut.x i = 1 - cut ((u τ).y i) - cut ((u τ).z i) := rfl
          have c1 := cut_le ((u τ).y i)
          have c2 := cut_le ((u τ).z i)
          have c3 := le_max_left (-(u τ).x i) 0
          linarith
        have h3 : 0 ≤ ∑ l, max (-f l τ) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
        simp only [dy, e0, mul_zero, sub_zero]
        have h4 := mul_le_mul_of_nonneg_right h2 (hF (u τ) i).1
        have h5 := mul_le_mul_of_nonneg_left (hF (u τ) i).2 h3
        linarith
      · -- `z i < 0`
        change (u τ).z i < 0 at hneg
        change _ ≤ P.dz (u τ).cut i
        have e0 : (u τ).cut.z i = 0 := cut_of_neg hneg
        have h4 : 0 ≤ C * ∑ l, max (-f l τ) 0 :=
          mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => le_max_right _ _)
        have h5 : 0 ≤ P.γ i * (u τ).cut.y i := mul_nonneg (hP.γ_nonneg i) (cut_nonneg _)
        simp only [dz, e0, mul_zero, sub_zero]
        linarith
  exact ⟨fun i => key (Sum.inl i) t ht, fun i => key (Sum.inr (Sum.inl i)) t ht,
    fun i => key (Sum.inr (Sum.inr i)) t ht⟩

/-- **Existence for all times.** Every admissible start has a solution for all `t ≥ 0`, and this
solution stays admissible. -/
theorem globalExistence (hP : P.Nonneg) : GlobalExistence P := by
  intro s hs
  have hlip : LocallyLipschitz fun s : State ι => P.field s.cut :=
    P.locallyLipschitz_field.comp State.lipschitzWith_cut.locallyLipschitz
  -- the cut-off right-hand side is bounded
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ s : State ι, ‖P.field s.cut‖ ≤ L := by
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : State ι)) (b := 1)).exists_bound_of_continuousOn
      P.locallyLipschitz_field.continuous.continuousOn
    exact ⟨L, fun s => hL _ ⟨⟨fun i => cut_nonneg _, fun i => cut_nonneg _⟩,
      ⟨fun i => cut_le_one _, fun i => cut_le_one _⟩⟩⟩
  obtain ⟨u, hu0, hu⟩ := exists_solution_of_bounded hlip (L := L.toNNReal)
    (fun s => (hL s).trans (Real.le_coe_toNNReal L)) s
  have hadm : ∀ t, 0 ≤ t → (u t).Admissible := fun t ht =>
    admissible_of_cut_solution hP hu (hu0 ▸ hs) ht
  exact ⟨u, hu0, fun t ht => by simpa only [(hadm t ht).cut_eq] using hu t ht, hadm⟩

/-- **Uniqueness.** Two solutions with the same start agree for all `t ≥ 0`. -/
theorem IsSolution.eq_of_eq {u v : ℝ → State ι} (hu : P.IsSolution u) (hv : P.IsSolution v)
    (h0 : u 0 = v 0) {t : ℝ} (ht : 0 ≤ t) : u t = v t :=
  eqOn_of_solutions P.locallyLipschitz_field
    (fun τ hτ => (hu τ hτ.1).mono Icc_subset_Ici_self)
    (fun τ hτ => (hv τ hτ.1).mono Icc_subset_Ici_self) h0 (right_mem_Icc.2 ht)

/-- **Solutions stay admissible.** -/
theorem IsSolution.admissible (hP : P.Nonneg) {u : ℝ → State ι} (hu : P.IsSolution u)
    (h0 : (u 0).Admissible) {t : ℝ} (ht : 0 ≤ t) : (u t).Admissible := by
  obtain ⟨v, hv0, hv, hadm⟩ := globalExistence hP (u 0) h0
  exact hu.eq_of_eq hv hv0.symm ht ▸ hadm t ht

theorem IsSolution.continuousOn {u : ℝ → State ι} (hu : P.IsSolution u) :
    ContinuousOn u (Ici 0) := fun t ht => (hu t ht).continuousWithinAt

end Params

end SIRS
