module

public import SIRS.Demography.Fractions
public import SIRS.Unified.Statement

@[expose] public section

/-!
# Solutions: existence, uniqueness, positivity

* `exists_solution_le`: every admissible start has a solution for all `t ≥ 0`; it stays admissible,
  and no city gets larger than `M` if none is at time `0` and `1 ≤ M`.
* `exists_unique_solution`: the same with uniqueness among all solutions.
* `inner_of_infected`: if one city is infected at time `0`, then at every time `t > 0` all numbers
  `x i`, `y i`, `z i` are positive.
* `no_infection`: without infection at time `0` there is none later.
-/

open Set Filter Topology

namespace SIRS.Unified

/-! ### Saturation -/

namespace IsSaturating

variable {g : ℝ → ℝ}

theorem nonneg (hg : IsSaturating g) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ g y := by
  have := hg.increasing self_mem_Ici hy hy
  rwa [hg.zero] at this

theorem le_self (hg : IsSaturating g) {y : ℝ} (hy : 0 ≤ y) : g y ≤ y := by
  rcases hy.eq_or_lt with rfl | hy
  · exact hg.zero.le
  have h1 : g y / y ≤ 1 := by
    refine ge_of_tendsto hg.slope ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with a ha
    exact hg.ratio_decreasing ha.1 hy ha.2.le
  rwa [div_le_one hy] at h1

theorem pos (hg : IsSaturating g) {y : ℝ} (hy : 0 < y) : 0 < g y := by
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < g a / a := hg.slope.eventually_const_lt one_pos
  obtain ⟨a, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT hy)).exists
  have h4 : 0 < g a := (div_pos_iff_of_pos_right h3.1).1 h2
  exact h4.trans_le (hg.increasing h3.1.le hy.le h3.2.le)

end IsSaturating

/-! ### Coordinates of a state -/

namespace State

variable {ι : Type*}

theorem continuous_x (i : ι) : Continuous fun s : State ι => s.x i :=
  (continuous_apply i).comp continuous_fst

theorem continuous_y (i : ι) : Continuous fun s : State ι => s.y i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

theorem continuous_z (i : ι) : Continuous fun s : State ι => s.z i :=
  (continuous_apply i).comp (continuous_snd.comp continuous_snd)

theorem ext {s s' : State ι} (h : ∀ i, s.x i = s'.x i ∧ s.y i = s'.y i ∧ s.z i = s'.z i) :
    s = s' :=
  Prod.ext (funext fun i => (h i).1) (Prod.ext (funext fun i => (h i).2.1)
    (funext fun i => (h i).2.2))

variable [Fintype ι] {u : ℝ → State ι} {u' : State ι} {S : Set ℝ} {t : ℝ}

theorem hasDerivWithinAt_x (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).x i) (u'.x i) S t := hasDerivWithinAt_pi.1 h.fst i

theorem hasDerivWithinAt_y (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).y i) (u'.y i) S t := hasDerivWithinAt_pi.1 h.snd.fst i

theorem hasDerivWithinAt_z (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).z i) (u'.z i) S t := hasDerivWithinAt_pi.1 h.snd.snd i

end State

/-! ### The vector field is locally Lipschitz -/

theorem locallyLipschitz_pi {X κ : Type*} [PseudoEMetricSpace X] [Fintype κ] {f : X → κ → ℝ}
    (h : ∀ k, LocallyLipschitz fun a => f a k) : LocallyLipschitz f := by
  intro a
  choose K S hS hK using fun k => h k a
  refine ⟨Finset.univ.sup K, ⋂ k, S k, iInter_mem.2 hS, fun b hb c hc => ?_⟩
  refine edist_pi_le_iff.2 fun k => (hK k (mem_iInter.1 hb k) (mem_iInter.1 hc k)).trans ?_
  gcongr
  exact Finset.le_sup (Finset.mem_univ k)

variable {ι : Type*} [Fintype ι] {P : Params ι} {u : ℝ → State ι}

/-- The field as a polynomial in the coordinates `p.1` and the numbers `p.2 (i, j) = g i j (y j)`. -/
def Params.polyField (P : Params ι) (p : State ι × (ι × ι → ℝ)) : State ι :=
  (fun i => P.μS i * (1 - p.1.1 i) - P.ν i * p.1.1 i + P.δ i * p.1.2.2 i
      - p.1.1 i * ∑ j, P.W i j * p.2 (i, j),
    fun i => p.1.1 i * ∑ j, P.W i j * p.2 (i, j) - (P.γ i + P.μI i) * p.1.2.1 i,
    fun i => P.γ i * p.1.2.1 i + P.ν i * p.1.1 i - (P.δ i + P.μR i) * p.1.2.2 i)

theorem Params.contDiff_polyField (P : Params ι) : ContDiff ℝ 1 P.polyField := by
  unfold Params.polyField
  fun_prop

theorem Params.Valid.locallyLipschitz_field (hP : P.Valid) : LocallyLipschitz P.field := by
  have hq : LocallyLipschitz fun s : State ι => fun k : ι × ι => P.g k.1 k.2 (s.y k.2) := by
    refine locallyLipschitz_pi fun k => ?_
    have h1 : LipschitzWith 1 fun s : State ι => s.y k.2 :=
      LipschitzWith.of_dist_le_mul fun s s' => by
        rw [NNReal.coe_one, one_mul]
        exact (dist_le_pi_dist s.y s'.y k.2).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (hP.saturating k.1 k.2).lipschitz.comp h1.locallyLipschitz
  have h2 : P.field = P.polyField ∘ fun s => (s, fun k : ι × ι => P.g k.1 k.2 (s.y k.2)) := rfl
  rw [h2]
  exact P.contDiff_polyField.locallyLipschitz.comp (LocallyLipschitz.id.prodMk hq)

theorem Params.Valid.continuous_field (hP : P.Valid) : Continuous P.field :=
  hP.locallyLipschitz_field.continuous

/-! ### Basic facts -/

theorem force_nonneg (hP : P.Valid) {y : ι → ℝ} (hy : ∀ j, 0 ≤ y j) (i : ι) :
    0 ≤ ∑ j, P.W i j * P.g i j (y j) :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (hP.irreducible.nonneg i j) ((hP.saturating i j).nonneg (hy j))

theorem force_le (hP : P.Valid) {y : ι → ℝ} (hy : ∀ j, 0 ≤ y j) (i : ι) :
    ∑ j, P.W i j * P.g i j (y j) ≤ ∑ j, P.W i j * y j :=
  Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ((hP.saturating i j).le_self (hy j)) (hP.irreducible.nonneg i j)

/-- The states in which no city is larger than `M`. -/
def Bounded (ι : Type*) (M : ℝ) : Set (State ι) := {s | ∀ i, s.x i + s.y i + s.z i ≤ M}

omit [Fintype ι] in
theorem isClosed_admissible (P : Params ι) : IsClosed P.admissible := by
  have : P.admissible = ⋂ i, ({s | 0 ≤ s.x i} ∩ ({s | 0 ≤ s.y i} ∩ ({s | 0 ≤ s.z i} ∩
      ⋂ _ : P.μS i = 0, {s | s.x i + s.y i + s.z i = 1}))) := by
    ext s; simp [Params.admissible]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (State.continuous_x i)).inter
    ((isClosed_le continuous_const (State.continuous_y i)).inter
      ((isClosed_le continuous_const (State.continuous_z i)).inter (isClosed_iInter fun _ =>
        isClosed_eq (((State.continuous_x i).add (State.continuous_y i)).add
          (State.continuous_z i)) continuous_const)))

omit [Fintype ι] in
theorem isCompact_bounded (P : Params ι) (M : ℝ) : IsCompact (P.admissible ∩ Bounded ι M) := by
  have h1 : IsClosed (Bounded ι M) := by
    have : Bounded ι M = ⋂ i, {s : State ι | s.x i + s.y i + s.z i ≤ M} := by
      ext s; simp [Bounded]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (((State.continuous_x i).add
      (State.continuous_y i)).add (State.continuous_z i)) continuous_const
  refine (isCompact_Icc (a := (0 : State ι)) (b := (fun _ => M, fun _ => M, fun _ => M)))
    |>.of_isClosed_subset ((isClosed_admissible P).inter h1) fun s hs => ?_
  have h2 := fun i => hs.1 i
  have h3 := fun i => hs.2 i
  refine ⟨⟨fun i => (h2 i).1, fun i => (h2 i).2.1, fun i => (h2 i).2.2.1⟩,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · change s.x i ≤ M; linarith [h3 i, (h2 i).2.1, (h2 i).2.2.1]
  · change s.y i ≤ M; linarith [h3 i, (h2 i).1, (h2 i).2.2.1]
  · change s.z i ≤ M; linarith [h3 i, (h2 i).2.1, (h2 i).1]

/-! ### Existence -/

/-- Cut-off to `[0, B]`. -/
def cutTo (B r : ℝ) : ℝ := max 0 (min r B)

theorem cutTo_nonneg (B r : ℝ) : 0 ≤ cutTo B r := le_max_left _ _

theorem cutTo_le {B : ℝ} (hB : 0 ≤ B) (r : ℝ) : cutTo B r ≤ B := max_le hB (min_le_right _ _)

theorem cutTo_of_mem {B r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ B) : cutTo B r = r := by
  rw [cutTo, min_eq_left h1, max_eq_right h0]

theorem cutTo_of_nonpos {B r : ℝ} (h : r ≤ 0) : cutTo B r = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

theorem min_le_cutTo (B r : ℝ) : min r B ≤ cutTo B r := le_max_right _ _

/-- Cut-off of all coordinates. -/
def State.cutTo {ι : Type*} (B : ℝ) (s : State ι) : State ι :=
  (fun i => Unified.cutTo B (s.x i), fun i => Unified.cutTo B (s.y i),
    fun i => Unified.cutTo B (s.z i))

theorem State.lipschitzWith_cutTo (B : ℝ) : LipschitzWith 1 (State.cutTo (ι := ι) B) := by
  have h1 : LipschitzWith 1 (Unified.cutTo B) := (LipschitzWith.id.min_const B).const_max 0
  have h2 : LipschitzWith 1 fun (f : ι → ℝ) i => Unified.cutTo B (f i) := by
    refine LipschitzWith.of_dist_le_mul fun f f' => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => (h1.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist f f' i
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h3 := fun f f' => (h2.dist_le_mul f f').trans_eq (by rw [NNReal.coe_one, one_mul])
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
  refine max_le ((h3 _ _).trans (le_max_left _ _)) ((max_le ((h3 _ _).trans (le_max_left _ _))
    ((h3 _ _).trans (le_max_right _ _))).trans (le_max_right _ _))

/-- A function that does not decrease while it is negative stays nonnegative. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h0 : 0 ≤ f 0)
    (hq : ∀ t, 0 ≤ t → f t < 0 → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  nonneg_of_quasipositive (κ := Unit) (f := fun _ => f) (f' := fun _ => f') (C := 0) le_rfl
    (fun _ => hf) (fun _ => h0) (fun _ t ht h => by simpa using hq t ht h) () ht

/-- **Existence for all times**, with a bound for the size of the cities. -/
theorem exists_solution_le (hP : P.Valid) {M : ℝ} (hM : 1 ≤ M) {s : State ι} (hs : s ∈ P.admissible)
    (hsM : s ∈ Bounded ι M) : ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧
      ∀ t, 0 ≤ t → u t ∈ P.admissible ∩ Bounded ι M := by
  have hB : (0 : ℝ) ≤ M + 1 := by linarith
  -- the right-hand side with coordinates cut off to `[0, M + 1]`
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : State ι))
    (b := (fun _ => M + 1, fun _ => M + 1, fun _ => M + 1))).exists_bound_of_continuousOn
    hP.continuous_field.continuousOn
  obtain ⟨u, hu0, hu⟩ := exists_solution_of_bounded
    (hP.locallyLipschitz_field.comp (State.lipschitzWith_cutTo (M + 1)).locallyLipschitz)
    (L := L.toNNReal) (fun s => (hL _ ⟨⟨fun i => cutTo_nonneg _ _, fun i => cutTo_nonneg _ _,
      fun i => cutTo_nonneg _ _⟩, fun i => cutTo_le hB _, fun i => cutTo_le hB _,
      fun i => cutTo_le hB _⟩).trans (Real.le_coe_toNNReal L)) s
  simp only [Function.comp_apply] at hu
  obtain ⟨c, hc⟩ : ∃ c : ℝ → State ι, c = fun t => (u t).cutTo (M + 1) := ⟨_, rfl⟩
  have hcu : ∀ t, (u t).cutTo (M + 1) = c t := fun t => by rw [hc]
  simp only [hcu] at hu
  have cx : ∀ t i, (c t).x i = cutTo (M + 1) ((u t).x i) := fun t i => by rw [hc]; rfl
  have cy : ∀ t i, (c t).y i = cutTo (M + 1) ((u t).y i) := fun t i => by rw [hc]; rfl
  have cz : ∀ t i, (c t).z i = cutTo (M + 1) ((u t).z i) := fun t i => by rw [hc]; rfl
  have c0 : ∀ t i, 0 ≤ (c t).x i ∧ 0 ≤ (c t).y i ∧ 0 ≤ (c t).z i := fun t i => by
    rw [cx, cy, cz]; exact ⟨cutTo_nonneg _ _, cutTo_nonneg _ _, cutTo_nonneg _ _⟩
  have hF : ∀ t i, 0 ≤ ∑ j, P.W i j * P.g i j ((c t).y j) := fun t i =>
    force_nonneg hP (fun j => (c0 t j).2.1) i
  have hγ := hP.γ_pos
  have hδ := hP.δ_pos
  have hν := hP.ν_nonneg
  have hS := hP.μS_nonneg
  have dx : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).x i)
      (P.μS i * (1 - (c t).x i) - P.ν i * (c t).x i + P.δ i * (c t).z i
        - (c t).x i * ∑ j, P.W i j * P.g i j ((c t).y j)) (Ici 0) t := fun i t ht =>
    State.hasDerivWithinAt_x (hu t ht) i
  have dy : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).y i)
      ((c t).x i * ∑ j, P.W i j * P.g i j ((c t).y j) - (P.γ i + P.μI i) * (c t).y i)
      (Ici 0) t := fun i t ht => State.hasDerivWithinAt_y (hu t ht) i
  have dz : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).z i)
      (P.γ i * (c t).y i + P.ν i * (c t).x i - (P.δ i + P.μR i) * (c t).z i)
      (Ici 0) t := fun i t ht => State.hasDerivWithinAt_z (hu t ht) i
  -- no number gets negative
  have hx : ∀ i t, 0 ≤ t → 0 ≤ (u t).x i := fun i t ht => by
    refine nonneg_of_deriv (dx i) (by rw [hu0]; exact (hs i).1) (fun t _ h => ?_) ht
    rw [cx, cutTo_of_nonpos h.le]
    have := mul_nonneg (hδ i).le (c0 t i).2.2
    linarith [hS i]
  have hy : ∀ i t, 0 ≤ t → 0 ≤ (u t).y i := fun i t ht => by
    refine nonneg_of_deriv (dy i) (by rw [hu0]; exact (hs i).2.1) (fun t _ h => ?_) ht
    have h1 := mul_nonneg (c0 t i).1 (hF t i)
    rw [cy t i, cutTo_of_nonpos h.le]
    linarith
  have hz : ∀ i t, 0 ≤ t → 0 ≤ (u t).z i := fun i t ht => by
    refine nonneg_of_deriv (dz i) (by rw [hu0]; exact (hs i).2.2.1) (fun t _ h => ?_) ht
    rw [cz t i, cutTo_of_nonpos h.le]
    have := mul_nonneg (hγ i).le (c0 t i).2.1
    have := mul_nonneg (hν i) (c0 t i).1
    linarith
  -- the size of a city
  have dN : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).x i + (u τ).y i + (u τ).z i)
      (P.μS i * (1 - (c t).x i) - P.μI i * (c t).y i - P.μR i * (c t).z i) (Ici 0) t :=
    fun i t ht => (((dx i t ht).add (dy i t ht)).add (dz i t ht)).congr_deriv (by ring)
  have hN : ∀ i t, 0 ≤ t → (u t).x i + (u t).y i + (u t).z i ≤ M := fun i t ht => by
    have h1 := nonneg_of_deriv (f := fun t => M - ((u t).x i + (u t).y i + (u t).z i))
      (fun t ht => (dN i t ht).const_sub M) (by simp only [hu0]; linarith [hsM i])
      (fun t ht h => ?_) ht
    · linarith
    -- the cut-off numbers still add up to at least `1`
    have h2 : 1 ≤ (c t).x i + (c t).y i + (c t).z i := by
      have hx' := hx i t ht
      have hy' := hy i t ht
      have hz' := hz i t ht
      have c0' := c0 t i
      by_cases h3 : (u t).x i ≤ M + 1
      · by_cases h4 : (u t).y i ≤ M + 1
        · by_cases h5 : (u t).z i ≤ M + 1
          · rw [cx, cy, cz, cutTo_of_mem hx' h3, cutTo_of_mem hy' h4, cutTo_of_mem hz' h5]
            linarith
          · have := min_le_cutTo (M + 1) ((u t).z i)
            rw [min_eq_right (by linarith), ← cz] at this
            linarith
        · have := min_le_cutTo (M + 1) ((u t).y i)
          rw [min_eq_right (by linarith), ← cy] at this
          linarith
      · have := min_le_cutTo (M + 1) ((u t).x i)
        rw [min_eq_right (by linarith), ← cx] at this
        linarith
    have h3 := mul_le_mul_of_nonneg_right (hP.μS_le_μI i) (c0 t i).2.1
    have h4 := mul_le_mul_of_nonneg_right (hP.μS_le_μR i) (c0 t i).2.2
    have h5 := mul_le_mul_of_nonneg_left h2 (hS i)
    linarith
  -- so the cut-off changes nothing
  have hcut : ∀ t, 0 ≤ t → c t = u t := fun t ht => State.ext fun i => by
    have := hx i t ht
    have := hy i t ht
    have := hz i t ht
    have := hN i t ht
    rw [cx, cy, cz]
    exact ⟨cutTo_of_mem (by assumption) (by linarith), cutTo_of_mem (by assumption) (by linarith),
      cutTo_of_mem (by assumption) (by linarith)⟩
  refine ⟨u, hu0, fun t ht => by have := hu t ht; rwa [hcut t ht] at this,
    fun t ht => ⟨fun i => ⟨hx i t ht, hy i t ht, hz i t ht, fun h0 => ?_⟩, fun i => hN i t ht⟩⟩
  -- the size of a closed city is constant
  obtain ⟨hI, hR⟩ := hP.closed i h0
  have dN' : ∀ t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).x i + (u τ).y i + (u τ).z i) 0 (Ici 0) t :=
    fun t ht => (dN i t ht).congr_deriv (by rw [h0, hI, hR]; ring)
  have hs1 := (hs i).2.2.2 h0
  have h1 := nonneg_of_deriv (fun t ht => (dN' t ht).const_sub 1)
    (by simp only [hu0]; linarith) (fun t _ _ => by simp) ht
  have h2 := nonneg_of_deriv (fun t ht => (dN' t ht).sub_const 1)
    (by simp only [hu0]; linarith) (fun t _ _ => by simp) ht
  linarith

/-- Every state is bounded by some `M ≥ 1`. -/
theorem exists_bound (s : State ι) : ∃ M, 1 ≤ M ∧ s ∈ Bounded ι M := by
  refine ⟨1 + ∑ i, |s.x i + s.y i + s.z i|, by
    linarith [Finset.sum_nonneg fun (i : ι) (_ : i ∈ Finset.univ) =>
      abs_nonneg (s.x i + s.y i + s.z i)], fun i => ?_⟩
  have := Finset.single_le_sum (f := fun i => |s.x i + s.y i + s.z i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [le_abs_self (s.x i + s.y i + s.z i)]

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution (hP : P.Valid) {s : State ι} (hs : s ∈ P.admissible) :
    ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ P.admissible) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t := by
  obtain ⟨M, hM, hsM⟩ := exists_bound s
  obtain ⟨u, hu0, hu, hadm⟩ := exists_solution_le hP hM hs hsM
  exact ⟨u, hu0, hu, fun t ht => (hadm t ht).1, fun v hv0 hv t ht =>
    hv.eq_of_eq hP.locallyLipschitz_field hu (hv0.trans hu0.symm) ht⟩

/-- Solutions stay admissible, and bounded by `M`. -/
theorem stays_bounded (hP : P.Valid) (hu : Solves P.field u) {M : ℝ} (hM : 1 ≤ M)
    (h0 : u 0 ∈ P.admissible ∩ Bounded ι M) {t : ℝ} (ht : 0 ≤ t) :
    u t ∈ P.admissible ∩ Bounded ι M := by
  obtain ⟨v, hv0, hv, hadm⟩ := exists_solution_le hP hM h0.1 h0.2
  rw [hu.eq_of_eq hP.locallyLipschitz_field hv hv0.symm ht]
  exact hadm t ht

/-- Solutions stay admissible. -/
theorem stays_admissible (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible) {t : ℝ}
    (ht : 0 ≤ t) : u t ∈ P.admissible := by
  obtain ⟨M, hM, hsM⟩ := exists_bound (u 0)
  exact (stays_bounded hP hu hM ⟨h0, hsM⟩ ht).1

/-! ### Positivity -/

/-- The states with positive `x i`, `y i`, `z i` in every city. -/
def Inner (ι : Type*) : Set (State ι) := {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i}

theorem isOpen_inner : IsOpen (Inner ι) := by
  have : Inner ι = ⋂ i, ({s | 0 < s.x i} ∩ ({s | 0 < s.y i} ∩ {s | 0 < s.z i})) := by
    ext s; simp [Inner]
  rw [this]
  exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (State.continuous_x i)).inter
    ((isOpen_lt continuous_const (State.continuous_y i)).inter
      (isOpen_lt continuous_const (State.continuous_z i)))

/-- A nonnegative function has derivative zero where it vanishes. -/
theorem deriv_eq_zero_of_zero {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h0 : ∀ t, 0 ≤ t → 0 ≤ f t) {t : ℝ}
    (ht : 0 < t) (h : f t = 0) : f' t = 0 := by
  have h2 : IsLocalMin f t := by
    filter_upwards [Ici_mem_nhds ht] with τ hτ
    rw [h]
    exact h0 τ hτ
  exact h2.hasDerivAt_eq_zero ((hf t ht.le).hasDerivAt (Ici_mem_nhds ht))

/-- A function that decreases at most at the rate `c` stays positive. -/
theorem pos_of_deriv {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (hc : ∀ t, 0 ≤ t → -(c * f t) ≤ f' t)
    (h0 : 0 < f 0) {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  have hd : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => f τ * Real.exp (c * τ))
      (f' τ * Real.exp (c * τ) + f τ * (Real.exp (c * τ) * c)) (Ici 0) τ := fun τ hτ => by
    have he : HasDerivAt (fun τ => Real.exp (c * τ)) (Real.exp (c * τ) * c) τ := by
      simpa using ((hasDerivAt_id τ).const_mul c).exp
    exact (hf τ hτ).mul he.hasDerivWithinAt
  have hmono : MonotoneOn (fun τ => f τ * Real.exp (c * τ)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun τ hτ => (hd τ hτ).continuousWithinAt)
      (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
    have h1 := mul_le_mul_of_nonneg_right (hc _ (interior_subset hτ)) (Real.exp_pos (c * τ)).le
    linarith
  have h1 := hmono self_mem_Ici ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  exact pos_of_mul_pos_left (h0.trans_le h1) (Real.exp_pos _).le

/-- **The infection reaches every city at once.** -/
theorem inner_of_infected (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (hI : u 0 ∈ infected ι) {t : ℝ} (ht : 0 < t) : u t ∈ Inner ι := by
  have hadm : ∀ t, 0 ≤ t → u t ∈ P.admissible := fun t ht => stays_admissible hP hu h0 ht
  have hf : ∀ t, 0 ≤ t → ∀ i, 0 ≤ ∑ j, P.W i j * P.g i j ((u t).y j) := fun t ht =>
    force_nonneg hP fun j => (hadm t ht j).2.1
  -- what the vanishing of a number at time `t` implies
  have hz : ∀ i, (u t).z i = 0 → (u t).y i = 0 ∧ P.ν i * (u t).x i = 0 := fun i hi => by
    have h1 : P.γ i * (u t).y i + P.ν i * (u t).x i - (P.δ i + P.μR i) * (u t).z i = 0 :=
      deriv_eq_zero_of_zero (fun t ht => State.hasDerivWithinAt_z (hu t ht) i)
        (fun t ht => (hadm t ht i).2.2.1) ht hi
    have h2 := mul_nonneg (hP.γ_pos i).le (hadm t ht.le i).2.1
    have h3 := mul_nonneg (hP.ν_nonneg i) (hadm t ht.le i).1
    rw [hi, mul_zero, sub_zero] at h1
    exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left (hP.γ_pos i).ne', by linarith⟩
  have hx : ∀ i, (u t).x i ≠ 0 := fun i hi => by
    have h1 : P.μS i * (1 - (u t).x i) - P.ν i * (u t).x i + P.δ i * (u t).z i
        - (u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j) = 0 :=
      deriv_eq_zero_of_zero (fun t ht => State.hasDerivWithinAt_x (hu t ht) i)
        (fun t ht => (hadm t ht i).1) ht hi
    rw [hi, zero_mul, mul_zero, sub_zero, sub_zero, sub_zero, mul_one] at h1
    have h2 := mul_nonneg (hP.δ_pos i).le (hadm t ht.le i).2.2.1
    have h3 := hP.μS_nonneg i
    have h4 : (u t).z i = 0 :=
      (mul_eq_zero.1 (by linarith : P.δ i * (u t).z i = 0)).resolve_left (hP.δ_pos i).ne'
    have h5 := (hadm t ht.le i).2.2.2 (by linarith)
    rw [hi, h4, (hz i h4).1] at h5
    norm_num at h5
  have hy : ∀ i j, 0 < P.W i j → (u t).y i = 0 → (u t).y j = 0 := fun i j hW hi => by
    have h1 : (u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j) - (P.γ i + P.μI i) * (u t).y i = 0 :=
      deriv_eq_zero_of_zero (fun t ht => State.hasDerivWithinAt_y (hu t ht) i)
        (fun t ht => (hadm t ht i).2.1) ht hi
    rw [hi, mul_zero, sub_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hP.irreducible.nonneg i k) ((hP.saturating i k).nonneg (hadm t ht.le k).2.1)).1
      ((mul_eq_zero.1 h1).resolve_left (hx i)) j (Finset.mem_univ j)
    by_contra h3
    exact ((hP.saturating i j).pos ((hadm t ht.le j).2.1.lt_of_ne' h3)).ne'
      ((mul_eq_zero.1 h2).resolve_left hW.ne')
  -- the city infected at time `0` is still infected
  obtain ⟨j₀, hj₀⟩ := hI
  have hj₁ : 0 < (u t).y j₀ := pos_of_deriv (c := P.γ j₀ + P.μI j₀)
    (fun t ht => State.hasDerivWithinAt_y (hu t ht) j₀) (fun t ht => by
      change _ ≤ (u t).x j₀ * ∑ j, P.W j₀ j * P.g j₀ j ((u t).y j) - (P.γ j₀ + P.μI j₀) * (u t).y j₀
      have := mul_nonneg (hadm t ht j₀).1 (hf t ht j₀)
      linarith) ((h0 j₀).2.1.lt_of_ne' hj₀) ht.le
  have hy' : ∀ i, (u t).y i ≠ 0 := fun i hi => by
    let _ := Matrix.toQuiver P.W
    obtain ⟨p, -⟩ := hP.irreducible.connected i j₀
    have hall : ∀ {b : ι} (_ : Quiver.Path i b), (u t).y b = 0 := by
      intro b p
      induction p with
      | nil => exact hi
      | cons _ a ih => exact hy _ _ a.down ih
    exact hj₁.ne' (hall p)
  exact fun i => ⟨(hadm t ht.le i).1.lt_of_ne' (hx i), (hadm t ht.le i).2.1.lt_of_ne' (hy' i),
    (hadm t ht.le i).2.2.1.lt_of_ne' fun h => hy' i (hz i h).1⟩

/-- **Without infection at time `0` there is none later.** -/
theorem no_infection (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (hI : ∀ i, (u 0).y i = 0) {t : ℝ} (ht : 0 ≤ t) (i : ι) : (u t).y i = 0 := by
  obtain ⟨M, hM, hsM⟩ := exists_bound (u 0)
  have hadm := fun t (ht : 0 ≤ t) => stays_bounded hP hu hM ⟨h0, hsM⟩ ht
  have hW := hP.irreducible.nonneg
  have hC : 0 ≤ ∑ i, ∑ j, P.W i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  refine le_antisymm (neg_nonneg.1 ?_) ((hadm t ht).1 i).2.1
  refine nonneg_of_quasipositive (f := fun i t => -(u t).y i) (f' := fun i t => -(P.field (u t)).y i)
    (C := M * ∑ i, ∑ j, P.W i j) (mul_nonneg (by linarith) hC)
    (fun i t ht => (State.hasDerivWithinAt_y (hu t ht) i).neg) (fun i => by simp [hI i])
    (fun i t ht _ => ?_) i ht
  have hs := (hadm t ht).1
  have hsM := (hadm t ht).2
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
  have h2 : (u t).x i ≤ M := by linarith [hsM i, (hs i).2.1, (hs i).2.2.1]
  have h3 := force_nonneg hP (fun j => (hs j).2.1) i
  have h4 := force_le hP (fun j => (hs j).2.1) i
  have h5 := mul_le_mul_of_nonneg_right h2 h3
  have h6 := mul_le_mul_of_nonneg_left (h4.trans h1) (by linarith : 0 ≤ M)
  have h7 := mul_nonneg (add_nonneg (hP.γ_pos i).le ((hP.μS_nonneg i).trans (hP.μS_le_μI i)))
    (hs i).2.1
  change _ ≤ -((u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j) - (P.γ i + P.μI i) * (u t).y i)
  linarith

end SIRS.Unified
