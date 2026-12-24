module

public import SIRS.FatalNetwork.Statement
public import SIRS.Unified.Dynamics

@[expose] public section

/-!
# The model without vaccination of the newborn

`Net` is the model of `SIRS/FatalNetwork/Statement.lean` with `p i = 0`, but the numbers `z i` may start slightly below
zero: `-ζ i ≤ z i`. The model with vaccinated newborns can be transformed into it (`SIRS/FatalNetwork/Newborn.lean`).

This file: definitions, and existence, uniqueness and bounds of solutions.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

open Unified (cutTo cutTo_nonneg cutTo_le cutTo_of_mem cutTo_of_nonpos nonneg_of_deriv)

/-- The rates, and the lower bounds `-ζ i` for `z i`. -/
structure Net (ι : Type*) where
  (WA WI : Matrix ι ι ℝ)
  (α κ γ δ ν μ dA dY dZ ζ : ι → ℝ)

variable {ι : Type*}

namespace Net

variable (N : Net ι)

/-- The rate of leaving the first stage. -/
def r (i : ι) : ℝ := N.α i + N.κ i + N.μ i + N.dA i

/-- The rate of leaving the second stage. -/
def g (i : ι) : ℝ := N.γ i + N.μ i + N.dY i

/-- The rate of leaving the immune. -/
def e (i : ι) : ℝ := N.δ i + N.μ i + N.dZ i

structure Valid : Prop where
  WA_nonneg : ∀ i j, 0 ≤ N.WA i j
  WI_nonneg : ∀ i j, 0 ≤ N.WI i j
  irreducible : (N.WA + N.WI).IsIrreducible
  α_pos : ∀ i, 0 < N.α i
  κ_nonneg : ∀ i, 0 ≤ N.κ i
  γ_nonneg : ∀ i, 0 ≤ N.γ i
  δ_nonneg : ∀ i, 0 ≤ N.δ i
  ν_nonneg : ∀ i, 0 ≤ N.ν i
  μ_nonneg : ∀ i, 0 ≤ N.μ i
  dA_nonneg : ∀ i, 0 ≤ N.dA i
  dY_nonneg : ∀ i, 0 ≤ N.dY i
  dZ_nonneg : ∀ i, 0 ≤ N.dZ i
  ζ_nonneg : ∀ i, 0 ≤ N.ζ i
  ζ_le : ∀ i, N.δ i * N.ζ i ≤ N.μ i
  γμ_pos : ∀ i, 0 < N.γ i + N.μ i
  δμ_pos : ∀ i, 0 < N.δ i + N.μ i
  closed : ∀ i, N.μ i = 0 → N.dA i = 0 ∧ N.dY i = 0 ∧ N.dZ i = 0

/-- The number of people in city `i`. -/
def size (s : State ι) (i : ι) : ℝ := s.x i + s.a i + s.y i + s.z i

/-- Admissible states. -/
def adm : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.a i ∧ 0 ≤ s.y i ∧ -N.ζ i ≤ s.z i ∧ (N.μ i = 0 → size s i = 1)}

/-- Admissible states in which no city is larger than `M`. -/
def box (M : ℝ) : Set (State ι) := {s | s ∈ N.adm ∧ ∀ i, size s i ≤ M}

/-- States with somebody who can infect others. -/
def infected : Set (State ι) := {s | ∃ i, s.a i ≠ 0 ∨ (s.y i ≠ 0 ∧ ∃ k, 0 < N.WI k i)}

/-- The susceptible without infection. -/
noncomputable def x₀ (i : ι) : ℝ :=
  if N.μ i = 0 then N.δ i / (N.δ i + N.ν i)
  else N.μ i * N.e i / (N.μ i * N.e i + N.ν i * (N.μ i + N.dZ i))

/-- The state without infection. -/
noncomputable def free : State ι := (N.x₀, 0, 0, fun i => N.ν i * N.x₀ i / N.e i)

variable [Fintype ι]

/-- The infection rate per susceptible person. -/
def force (s : State ι) (i : ι) : ℝ := ∑ j, (N.WA i j * s.a j + N.WI i j * s.y j)

/-- The vector field. -/
def field (s : State ι) : State ι :=
  (fun i => N.μ i * (1 - s.x i) + N.δ i * s.z i - N.ν i * s.x i - s.x i * N.force s i,
    fun i => s.x i * N.force s i - N.r i * s.a i,
    fun i => N.α i * s.a i - N.g i * s.y i,
    fun i => N.κ i * s.a i + N.γ i * s.y i + N.ν i * s.x i - N.e i * s.z i)

end Net

/-! ### Coordinates of a state -/

namespace State

@[fun_prop]
theorem continuous_x (i : ι) : Continuous fun s : State ι => s.x i := (continuous_apply i).comp continuous_fst

@[fun_prop]
theorem continuous_a (i : ι) : Continuous fun s : State ι => s.a i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

@[fun_prop]
theorem continuous_y (i : ι) : Continuous fun s : State ι => s.y i :=
  (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

@[fun_prop]
theorem continuous_z (i : ι) : Continuous fun s : State ι => s.z i :=
  (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

theorem ext' {s s' : State ι} (h : ∀ i, s.x i = s'.x i ∧ s.a i = s'.a i ∧ s.y i = s'.y i ∧ s.z i = s'.z i) :
    s = s' :=
  Prod.ext (funext fun i => (h i).1) (Prod.ext (funext fun i => (h i).2.1) (Prod.ext
    (funext fun i => (h i).2.2.1) (funext fun i => (h i).2.2.2)))

variable [Fintype ι]

/-- The distance of two states, coordinate by coordinate. -/
theorem dist_lt_iff {s s' : State ι} {ε : ℝ} (hε : 0 < ε) : dist s s' < ε ↔ ∀ i, |s.x i - s'.x i| < ε ∧
    |s.a i - s'.a i| < ε ∧ |s.y i - s'.y i| < ε ∧ |s.z i - s'.z i| < ε := by
  simp only [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, Real.dist_eq, forall_and]
  rfl

omit [Fintype ι] in
theorem tendsto_iff {β : Type*} {l : Filter β} {u : β → State ι} {s : State ι} : Tendsto u l (𝓝 s) ↔
    ∀ i, Tendsto (fun t => (u t).x i) l (𝓝 (s.x i)) ∧ Tendsto (fun t => (u t).a i) l (𝓝 (s.a i)) ∧
      Tendsto (fun t => (u t).y i) l (𝓝 (s.y i)) ∧ Tendsto (fun t => (u t).z i) l (𝓝 (s.z i)) := by
  refine ⟨fun h i => ⟨((continuous_x i).tendsto s).comp h, ((continuous_a i).tendsto s).comp h,
    ((continuous_y i).tendsto s).comp h, ((continuous_z i).tendsto s).comp h⟩, fun h => ?_⟩
  exact (tendsto_pi_nhds.2 fun i => (h i).1).prodMk_nhds ((tendsto_pi_nhds.2 fun i => (h i).2.1).prodMk_nhds
    ((tendsto_pi_nhds.2 fun i => (h i).2.2.1).prodMk_nhds (tendsto_pi_nhds.2 fun i => (h i).2.2.2)))

variable {u : ℝ → State ι} {u' : State ι} {S : Set ℝ} {t : ℝ}

theorem deriv_x (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).x i) (u'.x i) S t := hasDerivWithinAt_pi.1 h.fst i

theorem deriv_a (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).a i) (u'.a i) S t := hasDerivWithinAt_pi.1 h.snd.fst i

theorem deriv_y (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).y i) (u'.y i) S t := hasDerivWithinAt_pi.1 h.snd.snd.fst i

theorem deriv_z (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).z i) (u'.z i) S t := hasDerivWithinAt_pi.1 h.snd.snd.snd i

end State

namespace Net

variable {N : Net ι}

namespace Valid

variable (hN : N.Valid)

include hN

theorem r_pos (i : ι) : 0 < N.r i := by
  have := hN.α_pos i; have := hN.κ_nonneg i; have := hN.μ_nonneg i; have := hN.dA_nonneg i
  unfold r; linarith

theorem g_pos (i : ι) : 0 < N.g i := by
  have := hN.γμ_pos i; have := hN.dY_nonneg i
  unfold g; linarith

theorem e_pos (i : ι) : 0 < N.e i := by
  have := hN.δμ_pos i; have := hN.dZ_nonneg i
  unfold e; linarith

theorem ζ_eq {i : ι} (h : N.μ i = 0) : N.ζ i = 0 := by
  have h1 := hN.ζ_le i
  have h2 := hN.δμ_pos i
  rw [h, add_zero] at h2
  rw [h] at h1
  exact le_antisymm (nonpos_of_mul_nonpos_right h1 h2) (hN.ζ_nonneg i)

/-- A bound that solutions respect. -/
theorem exists_bound [Finite ι] (s : State ι) : ∃ M, 1 ≤ M ∧ (∀ i, size s i ≤ M) ∧
    ∀ i, N.μ i + N.dZ i * N.ζ i ≤ N.μ i * M := by
  have := Fintype.ofFinite ι
  have h1 : ∀ i, 0 ≤ |size s i| + N.dZ i * N.ζ i / N.μ i := fun i =>
    add_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg (hN.dZ_nonneg i) (hN.ζ_nonneg i)) (hN.μ_nonneg i))
  have h2 : ∀ i, |size s i| + N.dZ i * N.ζ i / N.μ i ≤ ∑ i, (|size s i| + N.dZ i * N.ζ i / N.μ i) := fun i =>
    Finset.single_le_sum (f := fun i => |size s i| + N.dZ i * N.ζ i / N.μ i) (fun i _ => h1 i) (Finset.mem_univ i)
  refine ⟨1 + ∑ i, (|size s i| + N.dZ i * N.ζ i / N.μ i), by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => h1 i], fun i => ?_, fun i => ?_⟩
  · have := div_nonneg (mul_nonneg (hN.dZ_nonneg i) (hN.ζ_nonneg i)) (hN.μ_nonneg i)
    linarith [h2 i, le_abs_self (size s i)]
  · rcases (hN.μ_nonneg i).eq_or_lt with h | h
    · rw [← h, (hN.closed i h.symm).2.2]; simp
    · have h3 : N.dZ i * N.ζ i / N.μ i ≤ ∑ i, (|size s i| + N.dZ i * N.ζ i / N.μ i) := by
        linarith [h2 i, abs_nonneg (size s i)]
      rw [div_le_iff₀ h] at h3
      linarith

end Valid

theorem isClosed_adm (N : Net ι) : IsClosed N.adm := by
  have : N.adm = ⋂ i, ({s | 0 ≤ s.x i} ∩ ({s | 0 ≤ s.a i} ∩ ({s | 0 ≤ s.y i} ∩ ({s | -N.ζ i ≤ s.z i} ∩
      ⋂ _ : N.μ i = 0, {s | size s i = 1})))) := by
    ext s; simp [adm]
  rw [this]
  unfold size
  exact isClosed_iInter fun i => (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)))))

variable [Fintype ι]

omit [Fintype ι] in
theorem isCompact_box (N : Net ι) (M : ℝ) : IsCompact (N.box M) := by
  have h1 : IsClosed (N.box M) := by
    have : N.box M = N.adm ∩ ⋂ i, {s | size s i ≤ M} := by ext s; simp [box]
    rw [this]
    unfold size
    exact N.isClosed_adm.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop))
  refine (isCompact_Icc (a := ((0, 0, 0, fun i => -N.ζ i) : State ι))
    (b := (fun i => M + N.ζ i, fun i => M + N.ζ i, fun i => M + N.ζ i, fun _ => M))).of_isClosed_subset h1
    fun s hs => ?_
  have h2 := fun i => hs.2 i
  have h3 := fun i => hs.1 i
  unfold size at h2
  exact ⟨⟨fun i => (h3 i).1, fun i => (h3 i).2.1, fun i => (h3 i).2.2.1, fun i => (h3 i).2.2.2.1⟩,
    fun i => by change State.x s i ≤ _; linarith [h2 i, h3 i], fun i => by change State.a s i ≤ _; linarith [h2 i, h3 i],
    fun i => by change State.y s i ≤ _; linarith [h2 i, h3 i], fun i => by change State.z s i ≤ _; linarith [h2 i, h3 i]⟩

theorem contDiff_field (N : Net ι) : ContDiff ℝ 1 N.field := by
  unfold field force State.x State.a State.y State.z
  fun_prop

theorem field_x (s : State ι) (i : ι) : (N.field s).x i
    = N.μ i * (1 - s.x i) + N.δ i * s.z i - N.ν i * s.x i - s.x i * N.force s i := rfl

theorem field_a (s : State ι) (i : ι) : (N.field s).a i = s.x i * N.force s i - N.r i * s.a i := rfl

theorem field_y (s : State ι) (i : ι) : (N.field s).y i = N.α i * s.a i - N.g i * s.y i := rfl

theorem field_z (s : State ι) (i : ι) :
    (N.field s).z i = N.κ i * s.a i + N.γ i * s.y i + N.ν i * s.x i - N.e i * s.z i := rfl

/-- Cut-off of all coordinates to `[0, B]`, and of `z` to `[-ζ, B]`. -/
def clip (N : Net ι) (B : ℝ) (s : State ι) : State ι :=
  (fun i => cutTo B (s.x i), fun i => cutTo B (s.a i), fun i => cutTo B (s.y i),
    fun i => max (-N.ζ i) (min (s.z i) B))

theorem lipschitz_clip (N : Net ι) (B : ℝ) : LipschitzWith 1 (N.clip B) := by
  have h1 : LipschitzWith 1 (cutTo B) := (LipschitzWith.id.min_const B).const_max 0
  have h2 : ∀ {h : ι → ℝ → ℝ}, (∀ i, LipschitzWith 1 (h i)) → LipschitzWith 1 fun (f : ι → ℝ) i => h i (f i) := by
    refine fun {h} hh => LipschitzWith.of_dist_le_mul fun f f' => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ((hh i).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist f f' i
  have h3 : ∀ i, LipschitzWith 1 fun q : ℝ => max (-N.ζ i) (min q B) := fun i =>
    (LipschitzWith.id.min_const B).const_max _
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul]
  have k1 := (h2 fun _ => h1).dist_le_mul s.1 t.1
  have k2 := (h2 fun _ => h1).dist_le_mul s.2.1 t.2.1
  have k3 := (h2 fun _ => h1).dist_le_mul s.2.2.1 t.2.2.1
  have k4 := (h2 h3).dist_le_mul s.2.2.2 t.2.2.2
  rw [NNReal.coe_one, one_mul] at k1 k2 k3 k4
  simp only [Prod.dist_eq]
  exact max_le_max k1 (max_le_max k2 (max_le_max k3 k4))

namespace Valid

variable (hN : N.Valid)

include hN

theorem force_nonneg {s : State ι} (ha : ∀ j, 0 ≤ s.a j) (hy : ∀ j, 0 ≤ s.y j) (i : ι) : 0 ≤ N.force s i :=
  Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (hN.WA_nonneg i j) (ha j))
    (mul_nonneg (hN.WI_nonneg i j) (hy j))

/-- **Existence for all times**, with a bound for the size of the cities. -/
theorem exists_solution_le {M : ℝ} (hM : 1 ≤ M) (hM' : ∀ i, N.μ i + N.dZ i * N.ζ i ≤ N.μ i * M) {s : State ι}
    (hs : s ∈ N.box M) : ∃ u : ℝ → State ι, u 0 = s ∧ Solves N.field u ∧ ∀ t, 0 ≤ t → u t ∈ N.box M := by
  obtain ⟨Z, hZ0, hZ⟩ : ∃ Z, 0 ≤ Z ∧ ∀ i, N.ζ i ≤ Z := ⟨∑ i, N.ζ i, Finset.sum_nonneg fun i _ => hN.ζ_nonneg i,
    fun i => Finset.single_le_sum (fun i _ => hN.ζ_nonneg i) (Finset.mem_univ i)⟩
  obtain ⟨B, hB⟩ : ∃ B, B = M + Z := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by linarith
  -- the right-hand side with coordinates cut off
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := ((0, 0, 0, fun i => -N.ζ i) : State ι))
    (b := (fun _ => B, fun _ => B, fun _ => B, fun _ => B))).exists_bound_of_continuousOn
    N.contDiff_field.continuous.continuousOn
  have hzB : ∀ i, -N.ζ i ≤ B := fun i => by linarith [hN.ζ_nonneg i]
  obtain ⟨u, hu0, hu⟩ := exists_solution_of_bounded
    (N.contDiff_field.locallyLipschitz.comp (N.lipschitz_clip B).locallyLipschitz)
    (L := L.toNNReal) (fun s => (hL _ ⟨⟨fun i => cutTo_nonneg _ _, fun i => cutTo_nonneg _ _,
      fun i => cutTo_nonneg _ _, fun i => le_max_left _ _⟩, fun i => cutTo_le hB0 _, fun i => cutTo_le hB0 _,
      fun i => cutTo_le hB0 _, fun i => max_le (hzB i) (min_le_right _ _)⟩).trans (Real.le_coe_toNNReal L)) s
  simp only [Function.comp_apply] at hu
  obtain ⟨c, hc⟩ : ∃ c : ℝ → State ι, c = fun t => N.clip B (u t) := ⟨_, rfl⟩
  have hcu : ∀ t, N.clip B (u t) = c t := fun t => by rw [hc]
  simp only [hcu] at hu
  have cx : ∀ t i, (c t).x i = cutTo B ((u t).x i) := fun t i => by rw [hc]; rfl
  have ca : ∀ t i, (c t).a i = cutTo B ((u t).a i) := fun t i => by rw [hc]; rfl
  have cy : ∀ t i, (c t).y i = cutTo B ((u t).y i) := fun t i => by rw [hc]; rfl
  have cz : ∀ t i, (c t).z i = max (-N.ζ i) (min ((u t).z i) B) := fun t i => by rw [hc]; rfl
  have c0 : ∀ t i, 0 ≤ (c t).x i ∧ 0 ≤ (c t).a i ∧ 0 ≤ (c t).y i ∧ -N.ζ i ≤ (c t).z i := fun t i => by
    rw [cx, ca, cy, cz]; exact ⟨cutTo_nonneg _ _, cutTo_nonneg _ _, cutTo_nonneg _ _, le_max_left _ _⟩
  have hF : ∀ t i, 0 ≤ N.force (c t) i := fun t i =>
    hN.force_nonneg (fun j => (c0 t j).2.1) (fun j => (c0 t j).2.2.1) i
  have dx := fun i t (ht : 0 ≤ t) => State.deriv_x (hu t ht) i
  have da := fun i t (ht : 0 ≤ t) => State.deriv_a (hu t ht) i
  have dy := fun i t (ht : 0 ≤ t) => State.deriv_y (hu t ht) i
  have dz := fun i t (ht : 0 ≤ t) => State.deriv_z (hu t ht) i
  simp only [field_x, field_a, field_y, field_z] at dx da dy dz
  -- the lower bounds
  have hx : ∀ i t, 0 ≤ t → 0 ≤ (u t).x i := fun i t ht => by
    refine nonneg_of_deriv (dx i) (by rw [hu0]; exact (hs.1 i).1) (fun t _ h => ?_) ht
    rw [cx, cutTo_of_nonpos h.le]
    have := mul_le_mul_of_nonneg_left (c0 t i).2.2.2 (hN.δ_nonneg i)
    linarith [hN.ζ_le i]
  have ha : ∀ i t, 0 ≤ t → 0 ≤ (u t).a i := fun i t ht => by
    refine nonneg_of_deriv (da i) (by rw [hu0]; exact (hs.1 i).2.1) (fun t _ h => ?_) ht
    have h1 := mul_nonneg (c0 t i).1 (hF t i)
    rw [ca t i, cutTo_of_nonpos h.le]
    linarith
  have hy : ∀ i t, 0 ≤ t → 0 ≤ (u t).y i := fun i t ht => by
    refine nonneg_of_deriv (dy i) (by rw [hu0]; exact (hs.1 i).2.2.1) (fun t _ h => ?_) ht
    have h1 := mul_nonneg (hN.α_pos i).le (c0 t i).2.1
    rw [cy t i, cutTo_of_nonpos h.le]
    linarith
  have hz : ∀ i t, 0 ≤ t → -N.ζ i ≤ (u t).z i := fun i t ht => by
    refine neg_le_iff_add_nonneg.2 (nonneg_of_deriv (fun t ht => (dz i t ht).add_const (N.ζ i))
      (by simp only [hu0]; linarith [(hs.1 i).2.2.2.1]) (fun t _ h => ?_) ht)
    have h0 : (c t).z i = -N.ζ i := by
      rw [cz]; exact max_eq_left ((min_le_left _ _).trans (by linarith))
    rw [h0]
    have := mul_nonneg (hN.κ_nonneg i) (c0 t i).2.1
    have := mul_nonneg (hN.γ_nonneg i) (c0 t i).2.2.1
    have := mul_nonneg (hN.ν_nonneg i) (c0 t i).1
    have := mul_nonneg (hN.e_pos i).le (hN.ζ_nonneg i)
    linarith
  -- the size of a city
  have dN : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => size (u τ) i)
      (N.μ i * (1 - size (c t) i) - N.dA i * (c t).a i - N.dY i * (c t).y i - N.dZ i * (c t).z i) (Ici 0) t :=
    fun i t ht => ((((dx i t ht).add (da i t ht)).add (dy i t ht)).add (dz i t ht)).congr_deriv (by
      simp only [size, r, g, e]; ring)
  have hsize : ∀ i t, 0 ≤ t → size (u t) i ≤ M := fun i t ht => by
    have h1 := nonneg_of_deriv (f := fun t => M - size (u t) i)
      (fun t ht => (dN i t ht).const_sub M) (by simp only [hu0]; linarith [hs.2 i]) (fun t ht h => ?_) ht
    · linarith
    -- the cut-off numbers still add up to at least `M`
    have h2 : M ≤ size (c t) i := by
      have c0' := c0 t i
      have hz' := hZ i
      have big : ∀ {q : ℝ}, B < q → cutTo B q = B := fun {q} hq => by
        rw [cutTo, min_eq_right hq.le, max_eq_right hB0]
      unfold size at h ⊢
      by_cases h3 : (u t).x i ≤ B
      · by_cases h4 : (u t).a i ≤ B
        · by_cases h5 : (u t).y i ≤ B
          · by_cases h6 : (u t).z i ≤ B
            · rw [cx, ca, cy, cz, cutTo_of_mem (hx i t ht) h3, cutTo_of_mem (ha i t ht) h4,
                cutTo_of_mem (hy i t ht) h5, min_eq_left h6, max_eq_right (hz i t ht)]
              linarith
            · have h7 : (c t).z i = B := by rw [cz, min_eq_right (not_le.1 h6).le, max_eq_right (hzB i)]
              linarith
          · have h7 : (c t).y i = B := by rw [cy, big (not_le.1 h5)]
            linarith
        · have h7 : (c t).a i = B := by rw [ca, big (not_le.1 h4)]
          linarith
      · have h7 : (c t).x i = B := by rw [cx, big (not_le.1 h3)]
        linarith
    have h3 := mul_nonneg (hN.dA_nonneg i) (c0 t i).2.1
    have h4 := mul_nonneg (hN.dY_nonneg i) (c0 t i).2.2.1
    have h5 := mul_le_mul_of_nonneg_left (c0 t i).2.2.2 (hN.dZ_nonneg i)
    have h6 := mul_le_mul_of_nonneg_left h2 (hN.μ_nonneg i)
    linarith [hM' i]
  -- so the cut-off changes nothing
  have hcut : ∀ t, 0 ≤ t → c t = u t := fun t ht => State.ext' fun i => by
    have := hx i t ht
    have := ha i t ht
    have := hy i t ht
    have := hz i t ht
    have h5 := hsize i t ht
    have := hZ i
    unfold size at h5
    rw [cx, ca, cy, cz, min_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨cutTo_of_mem (by assumption) (by linarith), cutTo_of_mem (by assumption) (by linarith),
      cutTo_of_mem (by assumption) (by linarith), rfl⟩
  refine ⟨u, hu0, fun t ht => by have := hu t ht; rwa [hcut t ht] at this,
    fun t ht => ⟨fun i => ⟨hx i t ht, ha i t ht, hy i t ht, hz i t ht, fun h0 => ?_⟩, fun i => hsize i t ht⟩⟩
  -- the size of a closed city is constant
  obtain ⟨h1, h2, h3⟩ := hN.closed i h0
  have dN' : ∀ t, 0 ≤ t → HasDerivWithinAt (fun τ => size (u τ) i) 0 (Ici 0) t :=
    fun t ht => (dN i t ht).congr_deriv (by rw [h0, h1, h2, h3]; ring)
  have hs1 := (hs.1 i).2.2.2.2 h0
  have h4 := nonneg_of_deriv (fun t ht => (dN' t ht).const_sub 1)
    (by simp only [hu0]; linarith) (fun t _ _ => by simp) ht
  have h5 := nonneg_of_deriv (fun t ht => (dN' t ht).sub_const 1)
    (by simp only [hu0]; linarith) (fun t _ _ => by simp) ht
  linarith

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution {s : State ι} (hs : s ∈ N.adm) :
    ∃ u : ℝ → State ι, u 0 = s ∧ Solves N.field u ∧ (∀ t, 0 ≤ t → u t ∈ N.adm) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves N.field v → ∀ t, 0 ≤ t → v t = u t := by
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound s
  obtain ⟨u, hu0, hu, hadm⟩ := hN.exists_solution_le hM hM' ⟨hs, hsM⟩
  exact ⟨u, hu0, hu, fun t ht => (hadm t ht).1, fun v hv0 hv t ht =>
    hv.eq_of_eq N.contDiff_field.locallyLipschitz hu (hv0.trans hu0.symm) ht⟩

variable {u : ℝ → State ι}

/-- Solutions stay admissible, and bounded by `M`. -/
theorem stays_box (hu : Solves N.field u) {M : ℝ} (hM : 1 ≤ M)
    (hM' : ∀ i, N.μ i + N.dZ i * N.ζ i ≤ N.μ i * M) (h0 : u 0 ∈ N.box M) {t : ℝ} (ht : 0 ≤ t) :
    u t ∈ N.box M := by
  obtain ⟨v, hv0, hv, hadm⟩ := hN.exists_solution_le hM hM' h0
  rw [hu.eq_of_eq N.contDiff_field.locallyLipschitz hv hv0.symm ht]
  exact hadm t ht

/-- Solutions stay admissible. -/
theorem stays (hu : Solves N.field u) (h0 : u 0 ∈ N.adm) {t : ℝ} (ht : 0 ≤ t) : u t ∈ N.adm := by
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound (u 0)
  exact (hN.stays_box hu hM hM' ⟨h0, hsM⟩ ht).1

end Valid

end Net

end SIRS.FatalNetwork
