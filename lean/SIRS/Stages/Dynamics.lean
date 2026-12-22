module

public import SIRS.Demography.Fractions
public import SIRS.Stages.Duration

@[expose] public section

/-!
# Any number of stages: solutions, positivity

For all valid rates and any number of cities and stages:

* `Stages.exists_unique_solution`: every admissible start has exactly one solution, and it stays
  admissible;
* `Stages.force_pos`: if somebody who can still infect is there at time `0`, then at every time
  `t > 0` people get infected in every city;
* `Stages.pos_of_infected`: then `x i`, `z i` and all stages that a newly infected person can reach
  are positive.

Stages that a newly infected person cannot reach may be empty or not; nothing is assumed about them.
-/

open Set Filter Topology

namespace SIRS.Stages

variable {ι : Type*} {κ : ι → Type*}

namespace State

theorem hasDerivWithinAt_z [Fintype ι] [∀ i, Fintype (κ i)] {u : ℝ → State κ} {u' : State κ}
    {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).z i) (u'.z i) S t :=
  hasDerivWithinAt_pi.1 h.snd i

variable [∀ i, Fintype (κ i)]

theorem hasDerivWithinAt_I [Fintype ι] {u : ℝ → State κ} {u' : State κ} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u u' S t) (i : ι) (q : κ i) :
    HasDerivWithinAt (fun τ => (u τ).I i q) (u'.I i q) S t :=
  hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 h.fst i) q

theorem hasDerivWithinAt_N [Fintype ι] {u : ℝ → State κ} {u' : State κ} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).N i) (∑ q, u'.I i q) S t :=
  HasDerivWithinAt.fun_sum fun q _ => hasDerivWithinAt_I h i q

theorem hasDerivWithinAt_x [Fintype ι] {u : ℝ → State κ} {u' : State κ} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u u' S t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).x i) (-(∑ q, u'.I i q + u'.z i)) S t :=
  (((hasDerivWithinAt_N h i).const_sub 1).sub (hasDerivWithinAt_z h i)).congr_deriv (by ring)

omit [∀ i, Fintype (κ i)] in
theorem continuous_I (i : ι) (q : κ i) : Continuous fun s : State κ => s.I i q :=
  (continuous_apply q).comp ((continuous_apply i).comp continuous_fst)

omit [∀ i, Fintype (κ i)] in
theorem continuous_z (i : ι) : Continuous fun s : State κ => s.z i :=
  (continuous_apply i).comp continuous_snd

theorem continuous_N (i : ι) : Continuous fun s : State κ => s.N i :=
  continuous_finsetSum _ fun q _ => continuous_I i q

theorem continuous_x (i : ι) : Continuous fun s : State κ => s.x i :=
  (continuous_const.sub (continuous_N i)).sub (continuous_z i)

theorem x_add_N_add_z (s : State κ) (i : ι) : s.x i + s.N i + s.z i = 1 := by
  simp only [x]; ring

end State

variable [∀ i, Fintype (κ i)]

theorem N_nonneg {s : State κ} (hs : s ∈ admissible κ) (i : ι) : 0 ≤ s.N i :=
  Finset.sum_nonneg fun q _ => (hs i).2.1 q

theorem I_le_N {s : State κ} (hs : s ∈ admissible κ) (i : ι) (q : κ i) : s.I i q ≤ s.N i :=
  Finset.single_le_sum (f := fun q => s.I i q) (fun q _ => (hs i).2.1 q) (Finset.mem_univ q)

theorem N_le_one {s : State κ} (hs : s ∈ admissible κ) (i : ι) : s.N i ≤ 1 := by
  linarith [s.x_add_N_add_z i, (hs i).1, (hs i).2.2]

theorem x_le_one {s : State κ} (hs : s ∈ admissible κ) (i : ι) : s.x i ≤ 1 := by
  linarith [s.x_add_N_add_z i, N_nonneg hs i, (hs i).2.2]

theorem z_le_one {s : State κ} (hs : s ∈ admissible κ) (i : ι) : s.z i ≤ 1 := by
  linarith [s.x_add_N_add_z i, N_nonneg hs i, (hs i).1]

theorem isCompact_admissible : IsCompact (admissible κ) := by
  refine (isCompact_Icc (a := (0 : State κ)) (b := 1)).of_isClosed_subset ?_ fun s hs =>
    ⟨⟨fun i q => (hs i).2.1 q, fun i => (hs i).2.2⟩,
      ⟨fun i q => (I_le_N hs i q).trans (N_le_one hs i), fun i => z_le_one hs i⟩⟩
  have : admissible κ = ⋂ i, ({s | 0 ≤ s.x i} ∩ ((⋂ q, {s | 0 ≤ s.I i q}) ∩ {s | 0 ≤ s.z i})) := by
    ext s
    simp only [admissible, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (State.continuous_x i)).inter
    ((isClosed_iInter fun q => isClosed_le continuous_const (State.continuous_I i q)).inter
      (isClosed_le continuous_const (State.continuous_z i)))

/-- The fractions `I i q`, `x i`, `z i` of a state. -/
def fractions (κ : ι → Type*) [∀ i, Fintype (κ i)] [Fintype ι] :
    Fractions (State κ) ((Σ i, κ i) ⊕ ι ⊕ ι) where
  q k s := Sum.elim (fun p : Σ i, κ i => s.I p.1 p.2) (Sum.elim s.x s.z) k
  dq k s := Sum.elim (fun p : Σ i, κ i => s.I p.1 p.2)
    (Sum.elim (fun i => -(∑ q, s.I i q + s.z i)) s.z) k
  hasDeriv := by
    rintro (⟨i, q⟩ | i | i) u u' S t h
    · exact State.hasDerivWithinAt_I h i q
    · exact State.hasDerivWithinAt_x h i
    · exact State.hasDerivWithinAt_z h i
  smooth := by
    rintro (⟨i, q⟩ | i | i)
    · change ContDiff ℝ 1 fun s : State κ => s.1 i q
      fun_prop
    · change ContDiff ℝ 1 fun s : State κ => 1 - ∑ q, s.1 i q - s.2 i
      fun_prop
    · change ContDiff ℝ 1 fun s : State κ => s.2 i
      fun_prop
  continuous_dq := by
    rintro (⟨i, q⟩ | i | i)
    · exact State.continuous_I i q
    · exact ((State.continuous_N i).add (State.continuous_z i)).neg
    · exact State.continuous_z i
  inj s s' h := Prod.ext (funext fun i => funext fun q => h (Sum.inl ⟨i, q⟩))
    (funext fun i => h (Sum.inr (Sum.inr i)))
  compact := by
    convert isCompact_admissible (κ := κ) using 1
    ext s
    simp only [admissible, mem_ofPred_eq, Sum.forall, Sigma.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h i => ⟨h.2.1 i, h.1 i, h.2.2 i⟩,
      fun h => ⟨fun i => (h i).2.1, fun i => (h i).1, fun i => (h i).2.2⟩⟩
  le_one s h := by
    have h' : s ∈ admissible κ := fun i =>
      ⟨h (Sum.inr (Sum.inl i)), fun q => h (Sum.inl ⟨i, q⟩), h (Sum.inr (Sum.inr i))⟩
    rintro (⟨i, q⟩ | i | i)
    · exact (I_le_N h' i q).trans (N_le_one h' i)
    · exact x_le_one h' i
    · exact z_le_one h' i

variable [Fintype ι]

theorem adm_eq : (fractions κ).adm = admissible κ := by
  ext s
  simp only [Fractions.adm, fractions, admissible, mem_ofPred_eq, Sum.forall, Sigma.forall,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h i => ⟨h.2.1 i, h.1 i, h.2.2 i⟩,
    fun h => ⟨fun i => (h i).2.1, fun i => (h i).1, fun i => (h i).2.2⟩⟩

/-- The infection pressure on city `i`, so that `J i = x i * force i`. -/
def Params.force (P : Params κ) (s : State κ) (i : ι) : ℝ := ∑ j, ∑ q, P.W i j q * s.I j q

variable {P : Params κ} {u : ℝ → State κ}

theorem Params.contDiff_field (P : Params κ) : ContDiff ℝ 1 P.field := by
  unfold field dI dz newInf State.x State.N State.I State.z
  fun_prop

theorem Params.continuous_newInf (P : Params κ) (i : ι) : Continuous fun s => P.newInf s i := by
  unfold newInf State.x State.N State.I State.z
  fun_prop

theorem Params.continuous_force (P : Params κ) (i : ι) : Continuous fun s => P.force s i := by
  unfold force State.I
  fun_prop

variable [∀ i, DecidableEq (κ i)]

theorem Params.Valid.force_nonneg (hP : P.Valid) {s : State κ} (hs : s ∈ admissible κ) (i : ι) :
    0 ≤ P.force s i :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (hP.W_nonneg i j q) ((hs j).2.1 q)

theorem Params.Valid.newInf_nonneg (hP : P.Valid) {s : State κ} (hs : s ∈ admissible κ) (i : ι) :
    0 ≤ P.newInf s i :=
  mul_nonneg (hs i).1 (hP.force_nonneg hs i)

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution (hP : P.Valid) {s : State κ} (hs : s ∈ admissible κ) :
    ∃ u : ℝ → State κ, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ admissible κ) ∧
      ∀ v : ℝ → State κ, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t := by
  rw [← adm_eq] at hs ⊢
  obtain ⟨u, hu0, hu, hadm⟩ := (fractions κ).exists_solution (F := P.field)
    (G := fun p => (fun i q => P.b i q * (p (Sum.inr (Sum.inl i))
          * ∑ j, ∑ q, P.W i j q * p (Sum.inl ⟨j, q⟩))
        + ∑ k, P.T i k q * p (Sum.inl ⟨i, k⟩) - P.outRate i q * p (Sum.inl ⟨i, q⟩),
      fun i => P.r i * ∑ q, p (Sum.inl ⟨i, q⟩) - (P.δ i + P.μ i) * p (Sum.inr (Sum.inr i))))
    (by fun_prop) (fun s => rfl) (fun p hp k hk => by
      rcases k with (⟨i, q⟩ | i | i)
      · change 0 ≤ P.b i q * (p (Sum.inr (Sum.inl i)) * ∑ j, ∑ q, P.W i j q * p (Sum.inl ⟨j, q⟩))
          + ∑ k, P.T i k q * p (Sum.inl ⟨i, k⟩) - P.outRate i q * p (Sum.inl ⟨i, q⟩)
        rw [hk, mul_zero, sub_zero]
        exact add_nonneg (mul_nonneg (hP.b_nonneg i q) (mul_nonneg (hp _)
          (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun q _ =>
            mul_nonneg (hP.W_nonneg i j q) (hp _))))
          (Finset.sum_nonneg fun k _ => mul_nonneg (hP.T_nonneg i k q) (hp _))
      · -- nobody is susceptible: only births and loss of immunity change `x i`
        let s : State κ := (fun i q => p (Sum.inl ⟨i, q⟩), fun i => p (Sum.inr (Sum.inr i)))
        have h1 := P.sum_dI s (hP.b_sum i)
        simp only [Params.dI, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          hP.b_sum i, one_mul] at h1
        change P.newInf s i + ∑ q, ∑ k, P.T i k q * p (Sum.inl ⟨i, k⟩)
          - ∑ q, P.outRate i q * p (Sum.inl ⟨i, q⟩) = P.newInf s i - (P.r i + P.μ i) * s.N i at h1
        change 0 ≤ -(∑ q, (P.b i q * (p (Sum.inr (Sum.inl i))
            * ∑ j, ∑ q, P.W i j q * p (Sum.inl ⟨j, q⟩))
          + ∑ k, P.T i k q * p (Sum.inl ⟨i, k⟩) - P.outRate i q * p (Sum.inl ⟨i, q⟩))
          + (P.r i * s.N i - (P.δ i + P.μ i) * p (Sum.inr (Sum.inr i))))
        rw [hk]
        simp only [zero_mul, mul_zero, zero_add, Finset.sum_sub_distrib]
        have h2 : ∑ q, ∑ k, P.T i k q * p (Sum.inl ⟨i, k⟩) - ∑ q, P.outRate i q * p (Sum.inl ⟨i, q⟩)
            = -((P.r i + P.μ i) * s.N i) := by linarith
        rw [h2]
        have h3 : 0 ≤ s.N i := Finset.sum_nonneg fun q _ => hp _
        have h4 := mul_nonneg (hP.μ_nonneg i) h3
        have h5 := mul_nonneg (hP.δμ_pos i).le (hp (Sum.inr (Sum.inr i)))
        linarith
      · change 0 ≤ P.r i * ∑ q, p (Sum.inl ⟨i, q⟩) - (P.δ i + P.μ i) * p (Sum.inr (Sum.inr i))
        rw [hk, mul_zero, sub_zero]
        exact mul_nonneg (hP.r_pos i).le (Finset.sum_nonneg fun q _ => hp _)) hs
  exact ⟨u, hu0, hu, hadm, fun v hv0 hv t ht =>
    hv.eq_of_eq P.contDiff_field.locallyLipschitz hu (hv0.trans hu0.symm) ht⟩

/-- Solutions stay admissible. -/
theorem stays_admissible (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible κ) {t : ℝ}
    (ht : 0 ≤ t) : u t ∈ admissible κ := by
  obtain ⟨v, -, -, hv, huniq⟩ := exists_unique_solution hP h0
  exact huniq u rfl hu t ht ▸ hv t ht

/-! ### What the vanishing of a fraction at a time `t > 0` implies -/

section Zeros

variable (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible κ) {t : ℝ} (ht : 0 < t)

include hP hu h0

theorem adm_all : ∀ t, 0 ≤ t → u t ∈ (fractions κ).adm := fun t ht => by
  rw [adm_eq]; exact stays_admissible hP hu h0 ht

include ht

theorem of_I_eq_zero {i : ι} {q : κ i} (h : (u t).I i q = 0) :
    P.b i q * P.newInf (u t) i = 0 ∧ ∀ p, P.T i p q * (u t).I i p = 0 := by
  have hs := stays_admissible hP hu h0 ht.le
  have h1 : P.dI (u t) i q = 0 :=
    Fractions.dq_eq_zero (C := fractions κ) (k := Sum.inl ⟨i, q⟩) hu (adm_all hP hu h0) ht h
  rw [Params.dI, h, mul_zero, sub_zero] at h1
  have h2 := mul_nonneg (hP.b_nonneg i q) (hP.newInf_nonneg hs i)
  have h3 : ∀ p ∈ Finset.univ, 0 ≤ P.T i p q * (u t).I i p := fun p _ =>
    mul_nonneg (hP.T_nonneg i p q) ((hs i).2.1 p)
  have h4 := Finset.sum_nonneg h3
  exact ⟨by linarith, fun p => (Finset.sum_eq_zero_iff_of_nonneg h3).1 (by linarith) p
    (Finset.mem_univ p)⟩

/-- Whoever may move into an empty stage is not there either. -/
theorem I_eq_zero_of_time {i : ι} {p q : κ i} (h : (u t).I i q = 0) (hpq : 0 < P.time i p q) :
    (u t).I i p = 0 :=
  hP.mem_of_time_pos (Z := {q | (u t).I i q = 0}) (fun p _ hq hT =>
    (mul_eq_zero.1 ((of_I_eq_zero hP hu h0 ht hq).2 p)).resolve_left hT.ne') h hpq

/-- If a stage is empty that a newly infected person can reach, then nobody gets infected. -/
theorem newInf_eq_zero {i : ι} {q : κ i} (h : (u t).I i q = 0) (hq : 0 < P.stay i q) :
    P.newInf (u t) i = 0 := by
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq.ne'
  have h1 : 0 < P.time i p q := (hP.time_nonneg i p q).lt_of_ne' (right_ne_zero_of_mul hp)
  exact (mul_eq_zero.1 (of_I_eq_zero hP hu h0 ht (I_eq_zero_of_time hP hu h0 ht h h1)).1).resolve_left
    (left_ne_zero_of_mul hp)

/-- If nobody is infected in a city, then nobody gets infected. -/
theorem newInf_eq_zero_of_N {i : ι} (h : (u t).N i = 0) : P.newInf (u t) i = 0 := by
  have hs := stays_admissible hP hu h0 ht.le
  have h1 : ∀ q, (u t).I i q = 0 := fun q =>
    le_antisymm (h ▸ I_le_N hs i q) ((hs i).2.1 q)
  have h2 : ∑ q, P.b i q * P.newInf (u t) i = 0 :=
    Finset.sum_eq_zero fun q _ => (of_I_eq_zero hP hu h0 ht (h1 q)).1
  rwa [← Finset.sum_mul, hP.b_sum, one_mul] at h2

theorem N_eq_zero_of_z {i : ι} (h : (u t).z i = 0) : (u t).N i = 0 := by
  have h1 : P.dz (u t) i = 0 :=
    Fractions.dq_eq_zero (C := fractions κ) (k := Sum.inr (Sum.inr i)) hu (adm_all hP hu h0) ht h
  rw [Params.dz, h, mul_zero, sub_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (hP.r_pos i).ne'

/-- For `t > 0` some people are susceptible. -/
theorem x_pos (i : ι) : 0 < (u t).x i := by
  have hs := stays_admissible hP hu h0 ht.le
  refine (hs i).1.lt_of_ne' fun h => ?_
  have h1 : -(∑ q, P.dI (u t) i q + P.dz (u t) i) = 0 :=
    Fractions.dq_eq_zero (C := fractions κ) (k := Sum.inr (Sum.inl i)) hu (adm_all hP hu h0) ht h
  rw [P.dx_eq _ (hP.b_sum i), Params.newInf, h, zero_mul, sub_zero, sub_zero, mul_one] at h1
  have h2 := mul_nonneg (hP.δ_pos i).le (hs i).2.2
  have h3 := hP.μ_nonneg i
  have h4 : (u t).z i = 0 :=
    (mul_eq_zero.1 (by linarith : P.δ i * (u t).z i = 0)).resolve_left (hP.δ_pos i).ne'
  have h5 := (u t).x_add_N_add_z i
  rw [h, h4, N_eq_zero_of_z hP hu h0 ht h4] at h5
  norm_num at h5

/-- **The infection reaches every city at once.** If somebody who can still infect is there at time
`0`, then for `t > 0` there is an infection pressure on every city. -/
theorem force_pos (hI : u 0 ∈ P.infected) (i : ι) : 0 < P.force (u t) i := by
  have hs := stays_admissible hP hu h0 ht.le
  refine (hP.force_nonneg hs i).lt_of_ne' fun hi => ?_
  have hzero : ∀ {i : ι}, P.force (u t) i = 0 → ∀ j q, 0 < P.W i j q → (u t).I j q = 0 :=
    fun {i} hi j q hW => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg (hP.W_nonneg i j q) ((hs j).2.1 q)).1 hi j (Finset.mem_univ j)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
        mul_nonneg (hP.W_nonneg i j q) ((hs j).2.1 q)).1 h1 q (Finset.mem_univ q)
      exact (mul_eq_zero.1 h2).resolve_left hW.ne'
  -- no pressure on `i` means no new infections in the cities that infect `i`
  have step : ∀ i j, 0 < P.nextGen i j → P.force (u t) i = 0 → P.force (u t) j = 0 := by
    intro i j hK hi
    rw [Params.nextGen_eq] at hK
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK.ne'
    have h1 := hzero hi j q ((hP.W_nonneg i j q).lt_of_ne' (right_ne_zero_of_mul hq))
    have h2 := newInf_eq_zero hP hu h0 ht h1
      ((hP.stay_nonneg j q).lt_of_ne' (left_ne_zero_of_mul hq))
    exact (mul_eq_zero.1 h2).resolve_left (x_pos hP hu h0 ht j).ne'
  have hall : ∀ j, P.force (u t) j = 0 := by
    intro j
    let _ := Matrix.toQuiver P.nextGen
    obtain ⟨p, -⟩ := hP.irreducible.connected i j
    induction p with
    | nil => exact hi
    | cons _ a ih => exact step _ _ a.down ih
  -- but the people of time `0` can still infect
  obtain ⟨j, q, hjq, k, hk⟩ := hI
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have h1 := I_eq_zero_of_time hP hu h0 ht
    (hzero (hall k) j p ((hP.W_nonneg k j p).lt_of_ne' (right_ne_zero_of_mul hp)))
    ((hP.time_nonneg j q p).lt_of_ne' (left_ne_zero_of_mul hp))
  have h2 : 0 < (u t).I j q := Fractions.pos_of_pos (C := fractions κ) (k := Sum.inl ⟨j, q⟩)
    (c := P.outRate j q) hu (adm_all hP hu h0) (fun s hs => by
      rw [adm_eq] at hs
      change -(P.outRate j q * s.I j q) ≤ P.dI s j q
      have h3 := mul_nonneg (hP.b_nonneg j q) (hP.newInf_nonneg hs j)
      have h4 : 0 ≤ ∑ p, P.T j p q * s.I j p := Finset.sum_nonneg fun p _ =>
        mul_nonneg (hP.T_nonneg j p q) ((hs j).2.1 p)
      simp only [Params.dI]
      linarith) (((h0 j).2.1 q).lt_of_ne' hjq) ht.le
  exact h2.ne' h1

/-- **Positivity.** Under the same condition, for `t > 0` all `x i`, `z i` and all stages that a newly
infected person can reach are positive. -/
theorem pos_of_infected (hI : u 0 ∈ P.infected) (i : ι) :
    0 < (u t).x i ∧ 0 < (u t).z i ∧ 0 < P.newInf (u t) i ∧
      ∀ q, 0 < P.stay i q → 0 < (u t).I i q := by
  have hs := stays_admissible hP hu h0 ht.le
  have hx := x_pos hP hu h0 ht i
  have hJ : 0 < P.newInf (u t) i := mul_pos hx (force_pos hP hu h0 ht hI i)
  exact ⟨hx, (hs i).2.2.lt_of_ne' fun h =>
      hJ.ne' (newInf_eq_zero_of_N hP hu h0 ht (N_eq_zero_of_z hP hu h0 ht h)), hJ,
    fun q hq => ((hs i).2.1 q).lt_of_ne' fun h => hJ.ne' (newInf_eq_zero hP hu h0 ht h hq)⟩

end Zeros

end SIRS.Stages
