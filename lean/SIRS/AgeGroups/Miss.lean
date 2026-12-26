module

public import SIRS.AgeGroups.Main
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

/-!
# Three age groups: many solutions miss the equilibrium

`ThreeGroupsMissTheorem` strengthens part (c): in the example `threeGroups`, close to every state of `B` there
are starts with infection whose solution does not tend to the interior equilibrium `middle`. So `B - M` is not even
a region of attraction. Where these solutions go is not stated.

Idea: otherwise all solutions from some open set tend to `middle`. By the theorem of Baire there are a time `T` and
a smaller open set from which all solutions stay close to `middle` after `T`. Solving the equations backwards from
time `T`, one finds two starts in this set whose difference at time `T` is a multiple of `direction`. As long as
both solutions are close to `middle`, the function `growing` of their difference grows exponentially
(`growing_le`). This contradicts that it is bounded.
-/

open Set Filter Topology

namespace SIRS.AgeGroups

/-- **(c), stronger version.** In the example with three groups, close to every state of `B` there are starts in
`B - M` whose solution does not tend to the interior equilibrium. So `B - M` is not even a region of attraction. -/
def ThreeGroupsMissTheorem : Prop :=
  ∀ e ∈ threeGroups.interiorEquilibria, ∀ s ∈ box 3, ∀ η > 0, ∃ u : ℝ → State 3,
    Solves threeGroups.field u ∧ u 0 ∈ box 3 \ healthy 3 ∧ dist (u 0) s < η ∧ ¬ Tendsto u atTop (𝓝 e)

variable {n : ℕ}

/-! ### The model with a cut-off, forwards and backwards -/

/-- All fractions cut off to `[-1, 2]`. -/
noncomputable def clip (s : State n) : State n :=
  (fun i => max (-1) (min (s.1 i) 2), fun i => max (-1) (min (s.2 i) 2))

theorem lipschitzWith_clip : LipschitzWith 1 (clip (n := n)) := by
  have h1 : LipschitzWith 1 fun r : ℝ => max (-1) (min r 2) := (LipschitzWith.id.min_const 2).const_max (-1)
  have h2 : LipschitzWith 1 fun x : Fin n → ℝ => fun i => max (-1) (min (x i) 2) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul]
      refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      refine (h1.dist_le_mul (x i) (y i)).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact dist_le_pi_dist x y i
  have h3 := (h2.comp LipschitzWith.prod_fst).prodMk (h2.comp LipschitzWith.prod_snd)
  rw [max_self, one_mul] at h3
  exact h3

/-- Close to `B` nothing is cut off. -/
theorem clip_eq {s b : State n} (hb : b ∈ box n) (h : dist s b ≤ 1) : clip s = s := by
  have key : ∀ x y : ℝ, 0 ≤ y → y ≤ 1 → dist x y ≤ 1 → max (-1) (min x 2) = x := fun x y h0 h1 h2 => by
    obtain ⟨h3, h4⟩ := abs_le.1 ((Real.dist_eq x y).symm.le.trans h2)
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact key _ (b.1 i) (hb i).1 (by linarith [(hb i).2.1, (hb i).2.2])
      (((dist_le_pi_dist s.1 b.1 i).trans (le_max_left _ _)).trans h)
  · exact key _ (b.2 i) (hb i).2.1 (by linarith [(hb i).1, (hb i).2.2])
      (((dist_le_pi_dist s.2 b.2 i).trans (le_max_right _ _)).trans h)

theorem clip_mem (s : State n) : clip s ∈ Metric.closedBall (0 : State n) 2 := by
  have key : ∀ x : ℝ, ‖max (-1) (min x 2)‖ ≤ 2 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left (-1) (min x 2)], max_le (by norm_num) (min_le_right _ _)⟩
  rw [mem_closedBall_zero_iff]
  exact max_le ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => key _)
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => key _)

/-- The model with the cut-off has a global Lipschitz constant. -/
theorem exists_lipschitz (P : Params n) : ∃ K, LipschitzWith K fun s => P.field (clip s) := by
  obtain ⟨K, hK⟩ := (P.contDiff_field.locallyLipschitz.locallyLipschitzOn
    (s := Metric.closedBall 0 2)).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine ⟨K, LipschitzWith.of_dist_le_mul fun s s' => ?_⟩
  refine (hK.dist_le_mul _ (clip_mem s) _ (clip_mem s')).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ K.2
  simpa using lipschitzWith_clip.dist_le_mul s s'

section Flow

variable {P : Params n} {K : NNReal}

/-- Continuous dependence on the start, for solutions in `B`. -/
theorem dist_le_of_solves (hK : LipschitzWith K fun s => P.field (clip s)) {u v : ℝ → State n}
    (hu : Solves P.field u) (hub : ∀ t, 0 ≤ t → u t ∈ box n) (hv : Solves P.field v)
    (hvb : ∀ t, 0 ≤ t → v t ∈ box n) {t : ℝ} (ht : 0 ≤ t) :
    dist (u t) (v t) ≤ dist (u 0) (v 0) * Real.exp (K * t) := by
  have key : ∀ w : ℝ → State n, Solves P.field w → (∀ t, 0 ≤ t → w t ∈ box n) →
      ∀ τ ∈ Ico 0 t, HasDerivWithinAt w (P.field (clip (w τ))) (Ici τ) τ := fun w hw hwb τ hτ => by
    rw [clip_eq (hwb τ hτ.1) (by rw [dist_self]; exact zero_le_one)]
    exact (hw τ hτ.1).mono (Ici_subset_Ici.2 hτ.1)
  have h := dist_le_of_trajectories_ODE (v := fun _ s => P.field (clip s)) (fun _ => hK)
    (hu.continuousOn.mono Icc_subset_Ici_self) (key u hu hub) (hv.continuousOn.mono Icc_subset_Ici_self)
    (key v hv hvb) le_rfl t (right_mem_Icc.2 ht)
  rwa [sub_zero] at h

/-- **Solving backwards.** Let `u` be a solution in `B`. Every state close enough to `u T` is reached at time `T`
by a curve that starts close to `u 0` and solves the model up to time `T`. -/
theorem exists_backwards (hK : LipschitzWith K fun s => P.field (clip s)) {u : ℝ → State n}
    (hu : Solves P.field u) (hub : ∀ t, 0 ≤ t → u t ∈ box n) {T : ℝ} (hT : 0 ≤ T) {p : State n}
    (hp : dist p (u T) * Real.exp (K * T) ≤ 1) :
    ∃ w : ℝ → State n, w T = p ∧ dist (w 0) (u 0) ≤ dist p (u T) * Real.exp (K * T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt w (P.field (w t)) (Icc 0 T) t := by
  have hK' : LipschitzWith K fun s => -P.field (clip s) := hK.neg
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : State n) 2).exists_bound_of_continuousOn
    P.contDiff_field.continuous.continuousOn
  obtain ⟨z, hz0, hz⟩ := exists_solution_of_bounded hK'.locallyLipschitz (L := L.toNNReal)
    (fun s => (norm_neg _).le.trans ((hL _ (clip_mem s)).trans (Real.le_coe_toNNReal L))) p
  -- the known solution, backwards
  have hrev : ∀ {f : ℝ → State n} {f' : State n} {τ : ℝ}, HasDerivWithinAt f f' (Icc 0 T) (T - τ) →
      HasDerivWithinAt (fun t => f (T - t)) (-f') (Icc 0 T) τ := fun {f f' τ} h => by
    have h1 : HasDerivWithinAt (fun t => T - t) (-1) (Icc 0 T) τ := (hasDerivWithinAt_id τ _).const_sub T
    have h2 := HasDerivWithinAt.scomp τ h h1 fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [Function.comp_def] using h2
  have hub' : ∀ t ∈ Icc 0 T, u (T - t) ∈ box n := fun t ht => hub _ (by linarith [ht.2])
  have hback : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => u (T - t)) (-P.field (clip (u (T - t)))) (Icc 0 T) t :=
    fun t ht => by
      rw [clip_eq (hub' t ht) (by rw [dist_self]; exact zero_le_one)]
      exact hrev ((hu _ (by linarith [ht.2])).mono Icc_subset_Ici_self)
  have hd := dist_le_of_trajectories_ODE (v := fun _ s => -P.field (clip s)) (fun _ => hK') (δ := dist p (u T))
    (fun t ht => (hz t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (hz t ht.1).mono (Ici_subset_Ici.2 ht.1)) (fun t ht => (hback t ht).continuousWithinAt)
    (fun t ht => (hback t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by rw [hz0, sub_zero])
  simp only [sub_zero] at hd
  have hd' : ∀ t ∈ Icc 0 T, dist (z t) (u (T - t)) ≤ dist p (u T) * Real.exp (K * T) := fun t ht =>
    (hd t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ht.2 K.2)) dist_nonneg)
  refine ⟨fun t => z (T - t), by simpa using hz0, ?_, fun t ht => ?_⟩
  · simpa using hd' T (right_mem_Icc.2 hT)
  · have ht' : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hrev ((hz _ ht'.1).mono Icc_subset_Ici_self)
    rwa [neg_neg, clip_eq (hub' _ ht') ((hd' _ ht').trans hp)] at h1

end Flow

/-! ### The theorem -/

/-- The interior of `B` is open. -/
theorem isOpen_inside : IsOpen (inside n) := by
  have h : inside n = ⋂ i, ({s | 0 < s.1 i} ∩ ({s | 0 < s.2 i} ∩ {s | s.1 i + s.2 i < 1})) := by
    ext s
    simp [inside]
  rw [h]
  exact isOpen_iInter_of_finite fun i => (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))

theorem inside_subset : inside n ⊆ box n := fun _ h i => ⟨(h i).1.le, (h i).2.1.le, (h i).2.2.le⟩

/-- Close to every state of `B` there are states in the interior of `B`. -/
theorem exists_inside {e s : State n} (he : e ∈ inside n) (hs : s ∈ box n) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ inside n, dist x s < η := by
  have hc : Tendsto (fun r : ℝ => s + r • (e - s)) (𝓝[>] 0) (𝓝 s) := by
    have : Continuous fun r : ℝ => s + r • (e - s) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨r, h1, h2⟩ := ((hc.eventually (Metric.ball_mem_nhds s hη)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨_, fun i => ?_, h1⟩
  have hr := sub_pos.2 h2.2
  have a1 := mul_nonneg hr.le (hs i).1
  have a2 := mul_nonneg hr.le (hs i).2.1
  have a3 := mul_nonneg hr.le (sub_nonneg.2 (hs i).2.2)
  have b1 := mul_pos h2.1 (he i).1
  have b2 := mul_pos h2.1 (he i).2.1
  have b3 := mul_pos h2.1 (sub_pos.2 (he i).2.2)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

open SIRS.AgeGroups.Unstable in
/-- Two solutions that are close to `middle` from time `T` on cannot differ at time `T` by a direction in which
`growing` is positive. -/
theorem growing_nonpos {u v : ℝ → State 3} (hu : Solves threeGroups.field u) (hv : Solves threeGroups.field v)
    {T : ℝ} (hT : 0 ≤ T) (hu' : ∀ t, T ≤ t → dist (u t) middle ≤ 1 / 10 ^ 15)
    (hv' : ∀ t, T ≤ t → dist (v t) middle ≤ 1 / 10 ^ 15) : growing (u T - v T) ≤ 0 := by
  by_contra! hpos
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : State 3) 1).exists_bound_of_continuousOn
    continuous_growing.continuousOn
  have hbound : ∀ t, T ≤ t → growing (u t - v t) ≤ C := fun t ht => by
    refine (le_abs_self _).trans (hC _ ?_)
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    have := dist_triangle_right (u t) (v t) middle
    have h1 := hu' t ht
    have h2 := hv' t ht
    norm_num at h1 h2
    linarith
  have hd : ∀ t ∈ Ici T, HasDerivWithinAt (fun t => growing (u t - v t) * Real.exp (-(1 / 5) * t))
      (growingDot (u t - v t) (threeGroups.field (u t) - threeGroups.field (v t)) * Real.exp (-(1 / 5) * t)
        + growing (u t - v t) * (Real.exp (-(1 / 5) * t) * -(1 / 5))) (Ici T) t := fun t ht => by
    have ht0 : 0 ≤ t := hT.trans ht
    have he : HasDerivAt (fun t => Real.exp (-(1 / 5) * t)) (Real.exp (-(1 / 5) * t) * -(1 / 5)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(1 / 5 : ℝ))).exp
    exact (hasDerivWithinAt_growing (((hu t ht0).sub (hv t ht0)).mono (Ici_subset_Ici.2 hT))).mul
      he.hasDerivWithinAt
  have hmono : MonotoneOn (fun t => growing (u t - v t) * Real.exp (-(1 / 5) * t)) (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have h1 := mul_le_mul_of_nonneg_right (growing_le (hu' t (interior_subset ht)) (hv' t (interior_subset ht)))
      (Real.exp_pos (-(1 / 5) * t)).le
    linarith
  -- the bound and the growth do not fit together for large times
  have hlim : Tendsto (fun t => C * Real.exp (-(1 / 5) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(1 / 5) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  have h2 : growing (u T - v T) * Real.exp (-(1 / 5) * T) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hmono self_mem_Ici ht ht).trans (mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_pos _).le)
  exact absurd h2 (not_le.2 (mul_pos hpos (Real.exp_pos _)))

open SIRS.AgeGroups.Unstable in
/-- **(c), stronger version.** -/
theorem threeGroups_miss : ThreeGroupsMissTheorem := by
  intro e he s hs η hη
  rw [interiorEquilibria_eq, mem_singleton_iff] at he
  subst he
  by_contra! hcon
  obtain ⟨K, hK⟩ := exists_lipschitz threeGroups
  -- one solution for every start
  have hex : ∀ x : State 3, ∃ u : ℝ → State 3, x ∈ box 3 →
      u 0 = x ∧ Solves threeGroups.field u ∧ ∀ t, 0 ≤ t → u t ∈ box 3 := fun x => by
    by_cases hx : x ∈ box 3
    · obtain ⟨u, hu⟩ := threeGroups_valid.exists_solution hx
      exact ⟨u, fun _ => hu⟩
    · exact ⟨fun _ => x, fun h => absurd h hx⟩
  choose U hU using hex
  -- an open set from which all solutions tend to `middle`
  obtain ⟨O, hO⟩ : ∃ O, O = inside 3 ∩ Metric.ball s η := ⟨_, rfl⟩
  have hOo : IsOpen O := hO ▸ isOpen_inside.inter Metric.isOpen_ball
  have hOne : O.Nonempty := by
    obtain ⟨x, h1, h2⟩ := exists_inside middle_mem.1 hs hη
    exact ⟨x, hO ▸ ⟨h1, h2⟩⟩
  have hOb : O ⊆ box 3 := fun x hx => inside_subset (hO ▸ hx).1
  have hlim : ∀ x ∈ O, Tendsto (U x) atTop (𝓝 middle) := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hU x (hOb hx)
    rw [hO] at hx
    refine hcon _ h2 ?_ (by rw [h1]; exact hx.2)
    rw [h1]
    exact ⟨inside_subset hx.1, fun h => (hx.1 0).2.1.ne' (h.2 0)⟩
  have hUc : ∀ t, 0 ≤ t → ContinuousOn (fun x => U x t) (box 3) := fun t ht => by
    refine LipschitzOnWith.continuousOn (K := (Real.exp (K * t)).toNNReal)
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    have h := dist_le_of_solves hK (hU x hx).2.1 (hU x hx).2.2 (hU y hy).2.1 (hU y hy).2.2 ht
    rw [(hU x hx).1, (hU y hy).1] at h
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    linarith
  -- the theorem of Baire in a closed ball
  obtain ⟨c, hc⟩ := hOne
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hOo.mem_nhds hc)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Set (State 3), f = fun k : ℕ => (Metric.ball c δ)ᶜ ∪
      {x ∈ Metric.closedBall c δ | ∀ t : ℝ, (k : ℝ) ≤ t → dist (U x t) middle ≤ 1 / 10 ^ 15} := ⟨_, rfl⟩
  have hfc : ∀ k, IsClosed (f k) := fun k => by
    rw [hf]
    refine Metric.isOpen_ball.isClosed_compl.union ?_
    have h1 : {x ∈ Metric.closedBall c δ | ∀ t : ℝ, (k : ℝ) ≤ t → dist (U x t) middle ≤ 1 / 10 ^ 15}
        = ⋂ t : Ici (k : ℝ), {x ∈ Metric.closedBall c δ | dist (U x t) middle ≤ 1 / 10 ^ 15} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Ici]
      exact ⟨fun h t ht => ⟨h.1, h.2 t ht⟩, fun h => ⟨(h k le_rfl).1, fun t ht => (h t ht).2⟩⟩
    rw [h1]
    refine isClosed_iInter fun t => ?_
    exact Metric.isClosed_closedBall.isClosed_le
      (continuous_dist.comp_continuousOn
      (((hUc t (k.cast_nonneg.trans t.2)).mono (hball.trans hOb)).prodMk continuousOn_const)) continuousOn_const
  have hfu : ⋃ k, f k = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ Metric.ball c δ
    · have hx' := Metric.ball_subset_closedBall hx
      obtain ⟨t₀, h1⟩ := eventually_atTop.1
        ((hlim x (hball hx')).eventually (Metric.closedBall_mem_nhds middle (by norm_num : (0 : ℝ) < 1 / 10 ^ 15)))
      obtain ⟨k, hk⟩ := exists_nat_ge t₀
      exact mem_iUnion.2 ⟨k, hf ▸ Or.inr ⟨hx', fun t ht => h1 t (hk.trans ht)⟩⟩
    · exact mem_iUnion.2 ⟨0, hf ▸ Or.inl hx⟩
  obtain ⟨x, hxb, hx⟩ := (dense_iUnion_interior_of_closed hfc hfu).inter_open_nonempty _
    (Metric.isOpen_ball (x := c) (ε := δ)) ⟨c, Metric.mem_ball_self hδ⟩
  obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
  -- all starts close to `x` are in the ball and stay close to `middle` after the time `k`
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter (Metric.isOpen_ball (x := c) (ε := δ))) x
    ⟨hxk, hxb⟩
  have hgood : ∀ y ∈ Metric.ball x ε, y ∈ box 3 ∧ ∀ t : ℝ, (k : ℝ) ≤ t → dist (U y t) middle ≤ 1 / 10 ^ 15 :=
    fun y hy => by
      obtain ⟨h1, h2⟩ := hsub hy
      have h3 := interior_subset h1
      rw [hf] at h3
      exact ⟨hOb (hball (Metric.ball_subset_closedBall h2)), (h3.resolve_left fun h => h h2).2⟩
  obtain ⟨hxB, hxT⟩ := hgood x (Metric.mem_ball_self hε)
  obtain ⟨hx0, hxs, hxin⟩ := hU x hxB
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  -- a second start that is a multiple of `direction` away at the time `k`
  obtain ⟨r, hr0, hr⟩ := exists_between
    (div_pos (lt_min hε zero_lt_one) (Real.exp_pos (K * k)))
  rw [lt_div_iff₀ (Real.exp_pos _)] at hr
  have hdist : dist (U x k + r • direction) (U x k) = r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr0.le]
  obtain ⟨w, hwT, hw0, hw⟩ := exists_backwards hK hxs hxin hk0 (p := U x k + r • direction)
    (by rw [hdist]; exact (hr.trans_le (min_le_right _ _)).le)
  rw [hdist, hx0] at hw0
  obtain ⟨hyB, hyT⟩ := hgood (w 0) (hw0.trans_lt (hr.trans_le (min_le_left _ _)))
  obtain ⟨hy0, hys, -⟩ := hU (w 0) hyB
  have hyk : U (w 0) k = U x k + r • direction := by
    rw [← hwT]
    exact eqOn_of_solutions threeGroups.contDiff_field.locallyLipschitz
      (fun t ht => (hys t ht.1).mono Icc_subset_Ici_self) hw hy0 (right_mem_Icc.2 hk0)
  have h := growing_nonpos hys hxs hk0 hyT hxT
  rw [hyk, add_sub_cancel_left, growing_direction] at h
  exact absurd h (not_le.2 (by positivity))

end SIRS.AgeGroups
