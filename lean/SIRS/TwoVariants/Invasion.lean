module

public import SIRS.TwoVariants.Alone
public import SIRS.Threshold.Example

@[expose] public section

/-!
# Invasion: criteria and consequences

* `invades₂`: if `w j * γ₂ j < ∑ i, w i * (x i * M i j)` for all cities `j` with some `w i > 0`,
  where `x` are the susceptible fractions at `e`, then variant 2 can invade `e`;
* `one_lt_R0_of_left_vector`: the same condition gives `1 < invasionNumber₂`;
* `Invades₂.leaves`: if variant 2 can invade `e`, then every solution in which it is present at time
  `0` is at distance at least `ε` from `e` at arbitrarily late times;
* `Invades₂.not_stable`: then `e` is not stable.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

variable {ι : Type*} [Fintype ι]

/-- A criterion for `1 < R0` without eigenvalues. -/
theorem one_lt_R0_of_left_vector [DecidableEq ι] [Nonempty ι] {P : SIRS.Params ι} (hP : P.Valid)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (h : ∀ j, w j * P.γ j < ∑ i, w i * P.W i j) : 1 < P.R0 := by
  by_contra! hR
  obtain ⟨v, hv, hvW⟩ := (R0_le_one_iff hP).1 hR
  have h1 : ∑ j, w j * P.γ j * v j < ∑ j, (∑ i, w i * P.W i j) * v j :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
      mul_lt_mul_of_pos_right (h j) (hv j)
  have h2 : ∑ j, (∑ i, w i * P.W i j) * v j = ∑ i, w i * ∑ j, P.W i j * v j := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, w i * ∑ j, P.W i j * v j ≤ ∑ i, w i * P.γ i * v i :=
    Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (hvW i) (hw i).le
      linarith
  linarith

variable {P : Params ι} {e : State ι}

/-- **Criterion for invasion by variant 2.** -/
theorem invades₂ (hP : P.Nonneg) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ j, w j * P.γ₂ j < ∑ i, w i * (e.x i * P.M i j)) : P.Invades₂ e := by
  -- the condition still holds with a small rate `k`, and for all states close to `e`
  obtain ⟨k, hk0, hk⟩ : ∃ k > 0, ∀ j, k * w j + w j * P.γ₂ j < ∑ i, w i * (e.x i * P.M i j) := by
    have h1 : ∀ j, ∀ᶠ k in 𝓝[>] (0 : ℝ),
        k * w j + w j * P.γ₂ j < ∑ i, w i * (e.x i * P.M i j) := fun j => by
      have h2 : Continuous fun k : ℝ => k * w j + w j * P.γ₂ j := by fun_prop
      exact nhdsWithin_le_nhds ((h2.tendsto 0).eventually_lt_const (by simpa using h j))
    obtain ⟨k, h2, h3⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
    exact ⟨k, h3, h2⟩
  obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ s, dist s e < ε →
      ∀ j, k * w j + w j * P.γ₂ j < ∑ i, w i * (s.x i * P.M i j) := by
    have h1 : ∀ j, ∀ᶠ s in 𝓝 e, k * w j + w j * P.γ₂ j < ∑ i, w i * (s.x i * P.M i j) :=
      fun j => by
        have h2 : Continuous fun s : State ι => ∑ i, w i * (s.x i * P.M i j) :=
          continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((State.continuous_x i).mul continuous_const)
        exact (h2.tendsto e).eventually_const_lt (hk j)
    obtain ⟨ε, h2, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h1)
    exact ⟨ε, h2, fun s hs => h3 hs⟩
  refine ⟨w, hw, k, hk0, ε, hε0, fun z hz h0 T hT hclose => ?_⟩
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt
      (fun τ => (∑ i, w i * (z τ).v i) * Real.exp (-k * τ))
      ((∑ i, w i * P.dv (z t) i) * Real.exp (-k * t)
        + (∑ i, w i * (z t).v i) * (Real.exp (-k * t) * -k)) (Icc 0 T) t := fun t ht => by
    have he : HasDerivAt (fun τ => Real.exp (-k * τ)) (Real.exp (-k * t) * -k) t := by
      simpa using ((hasDerivAt_id t).const_mul (-k)).exp
    have h1 : HasDerivWithinAt (fun τ => ∑ i, w i * (z τ).v i) (∑ i, w i * P.dv (z t) i)
        (Icc 0 T) t := HasDerivWithinAt.fun_sum fun i _ =>
      ((State.hasDerivWithinAt_v (hz t ht) i).mono Icc_subset_Ici_self).const_mul (w i)
    exact h1.mul he.hasDerivWithinAt
  have hmono : MonotoneOn (fun τ => (∑ i, w i * (z τ).v i) * Real.exp (-k * τ)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht => (hd t ht.1).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht).1).mono interior_subset) fun t ht => ?_
    have ht' := interior_subset ht
    have hs := stays_admissible hP hz h0 ht'.1
    have h1 : ∑ i, w i * P.dv (z t) i
        = ∑ j, (∑ i, w i * ((z t).x i * P.M i j) - w j * P.γ₂ j) * (z t).v j := by
      simp only [Params.dv, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : k * ∑ i, w i * (z t).v i ≤ ∑ i, w i * P.dv (z t) i := by
      rw [h1, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h3 := mul_le_mul_of_nonneg_right (hε _ (hclose t ht') j).le (hs j).2.2.1
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-k * t)).le
    linarith
  have h1 := hmono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  calc Real.exp (k * T) * ∑ i, w i * (z 0).v i
      ≤ Real.exp (k * T) * ((∑ i, w i * (z T).v i) * Real.exp (-k * T)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (Real.exp (k * T) * Real.exp (-k * T)) * ∑ i, w i * (z T).v i := by ring
    _ = ∑ i, w i * (z T).v i := by
        rw [← Real.exp_add, show k * T + -k * T = 0 by ring, Real.exp_zero, one_mul]

theorem invades_swap (h : P.swap.Invades₂ e.swap) : P.Invades₁ e := by
  obtain ⟨w, hw, k, hk, ε, hε, h1⟩ := h
  exact ⟨w, hw, k, hk, ε, hε, fun z hz h0 T hT hclose =>
    h1 _ (solves_swap hz) (State.swap_mem_admissible h0) T hT fun t ht => by
      rw [State.dist_swap]
      exact hclose t ht⟩

/-- **Criterion for invasion by variant 1.** -/
theorem invades₁ (hP : P.Nonneg) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ j, w j * P.γ₁ j < ∑ i, w i * (e.x i * P.W i j)) : P.Invades₁ e :=
  invades_swap (invades₂ hP.swap hw fun j => by rw [State.swap_x]; exact h j)

/-- If variant 2 is present at time `0`, it is present at all later times. -/
theorem v_ne_zero (hP : P.Nonneg) {z : ℝ → State ι} (hz : Solves P.field z)
    (h0 : z 0 ∈ admissible ι) (hv : (z 0).v ≠ 0) {t : ℝ} (ht : 0 ≤ t) : (z t).v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have h1 := Fractions.pos_of_pos (C := fractions ι) (k := (i, 2)) (c := P.γ₂ i) hz
    (fun t ht => by rw [adm_eq]; exact stays_admissible hP hz h0 ht) (fun s hs => by
      rw [adm_eq] at hs
      change -(P.γ₂ i * s.v i) ≤ s.x i * ∑ j, P.M i j * s.v j - P.γ₂ i * s.v i
      have := mul_nonneg (hs i).1 (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        mul_nonneg (hP.M_nonneg i j) (hs j).2.2.1)
      linarith) ((h0 i).2.2.1.lt_of_ne' hi) ht
  exact fun h => h1.ne' (congrFun h i)

/-- **Consequence of invasion.** There is an `ε > 0` such that every admissible solution in which
variant 2 is present at time `0`, however rare, is at distance at least `ε` from `e` at arbitrarily
late times. -/
theorem Params.Invades₂.leaves (hP : P.Nonneg) (h : P.Invades₂ e) :
    ∃ ε > 0, ∀ z : ℝ → State ι, Solves P.field z → z 0 ∈ TwoVariants.admissible ι → (z 0).v ≠ 0 →
      ∀ T, 0 ≤ T → ∃ t, T ≤ t ∧ ε ≤ dist (z t) e := by
  obtain ⟨w, hw, k, hk, ε, hε, h1⟩ := h
  refine ⟨ε, hε, fun z hz h0 hv T hT => ?_⟩
  by_contra! hclose
  -- start the clock at time `T`
  have hz' : Solves P.field fun t => z (T + t) := fun t ht => by
    have h2 : HasDerivWithinAt (fun t => T + t) 1 (Ici 0) t :=
      ((hasDerivAt_id t).const_add T).hasDerivWithinAt
    have h3 := (hz (T + t) (add_nonneg hT ht)).scomp t h2 fun τ hτ =>
      mem_Ici.2 (add_nonneg hT hτ)
    rw [one_smul] at h3
    exact h3
  have hT' : z (T + 0) ∈ TwoVariants.admissible ι := by
    rw [add_zero]; exact stays_admissible hP hz h0 hT
  have hgrow : ∀ t, 0 ≤ t →
      Real.exp (k * t) * ∑ i, w i * (z T).v i ≤ ∑ i, w i * (z (T + t)).v i := fun t ht => by
    simpa only [add_zero] using h1 _ hz' hT' t ht fun τ hτ => hclose _ (by linarith [hτ.1])
  have hpos : 0 < ∑ i, w i * (z T).v i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (v_ne_zero hP hz h0 hv hT)
    have hs := stays_admissible hP hz h0 hT
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (hs j).2.2.1)
      ⟨i, Finset.mem_univ i, mul_pos (hw i) ((hs i).2.2.1.lt_of_ne' hi)⟩
  have hbound : ∀ t, 0 ≤ t → ∑ i, w i * (z (T + t)).v i ≤ ∑ i, w i := fun t ht =>
    Finset.sum_le_sum fun i _ => by
      have hs := stays_admissible hP hz h0 (add_nonneg hT ht) i
      have h2 : (z (T + t)).v i ≤ 1 := by linarith [(z (T + t)).sum_eq_one i, hs]
      exact mul_le_of_le_one_right (hw i).le h2
  have hlim : Tendsto (fun t => Real.exp (k * t) * ∑ i, w i * (z T).v i) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)).atTop_mul_const hpos
  obtain ⟨t, h2, h3⟩ := ((hlim.eventually_gt_atTop (∑ i, w i)).and (eventually_ge_atTop 0)).exists
  exact (h2.trans_le ((hgrow t h3).trans (hbound t h3))).false

/-- **The definition excludes something.** If variant 2 can invade `e`, and admissible states with
variant 2 exist arbitrarily close to `e`, then `e` is not stable. So variant 2 cannot invade a
stable state of this kind. -/
theorem Params.Invades₂.not_stable (hP : P.Nonneg) (h : P.Invades₂ e)
    (hnear : ∀ η > 0, ∃ s ∈ TwoVariants.admissible ι, dist s e < η ∧ s.v ≠ 0) :
    ¬ StableIn P.field (TwoVariants.admissible ι) e := by
  intro hstab
  obtain ⟨ε, hε, h1⟩ := h.leaves hP
  obtain ⟨η, hη, h2⟩ := hstab ε hε
  obtain ⟨s, hs, hd, hv⟩ := hnear η hη
  obtain ⟨z, hz0, hz, -⟩ := exists_unique_solution hP hs
  obtain ⟨t, ht, h3⟩ := h1 z hz (hz0 ▸ hs) (by rw [hz0]; exact hv) 0 le_rfl
  exact (h2 z hz (hz0 ▸ hs) (by rw [hz0]; exact hd) t ht).not_ge h3

/-- The same for variant 1. -/
theorem Params.Invades₁.leaves (hP : P.Nonneg) (h : P.Invades₁ e) :
    ∃ ε > 0, ∀ z : ℝ → State ι, Solves P.field z → z 0 ∈ TwoVariants.admissible ι → (z 0).u ≠ 0 →
      ∀ T, 0 ≤ T → ∃ t, T ≤ t ∧ ε ≤ dist (z t) e := by
  have h' : P.swap.Invades₂ e.swap := by
    obtain ⟨w, hw, k, hk, ε, hε, h1⟩ := h
    exact ⟨w, hw, k, hk, ε, hε, fun z hz h0 T hT hclose =>
      h1 _ (solves_swap hz) (State.swap_mem_admissible h0) T hT fun t ht => by
        rw [← State.dist_swap]
        exact hclose t ht⟩
  obtain ⟨ε, hε, h1⟩ := h'.leaves hP.swap
  refine ⟨ε, hε, fun z hz h0 hu T hT => ?_⟩
  obtain ⟨t, h2, h3⟩ := h1 _ (solves_swap hz) (State.swap_mem_admissible h0) hu T hT
  exact ⟨t, h2, by rwa [State.dist_swap] at h3⟩

end SIRS.TwoVariants
