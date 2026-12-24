module

public import SIRS.TwoVariants.Presence

@[expose] public section

/-!
# One variant alone, with people still immune after the other one

`SIRS/TwoVariants/Alone.lean` assumes that both variants lose immunity at the same rate. Here the
rates may differ. Without infections by variant 2 the fractions `q` then still act on variant 1, so
the threshold theorem applies only to the states with `v = 0` and `q = 0` (`Pure`).

* `settlesAlone₁_of_valid`: nevertheless variant 1 alone settles at its equilibrium, whatever `q` is
  at the start. Stability carries over because `q` decreases. For the convergence, `u` does not vanish
  in the limit (`persists_of_boundary`), so every limit point is a state in `Pure` with variant 1.
* `tendsto_free`: without infections all solutions converge to the state without immune people.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

variable {ι : Type*}

/-- Admissible states without infections by variant 2. -/
def Without₂ (ι : Type*) : Set (State ι) := {s | s ∈ admissible ι ∧ s.v = 0}

/-- Admissible states without infections by variant 2 and without people immune after it. -/
def Pure (ι : Type*) : Set (State ι) := {s | s ∈ admissible ι ∧ s.v = 0 ∧ s.q = 0}

theorem Pure.eq_ofSingle {s : State ι} (hs : s ∈ Pure ι) : s = ofSingle (s.u, s.p) :=
  Prod.ext rfl (Prod.ext hs.2.1 (Prod.ext rfl hs.2.2))

theorem Pure.single_admissible {s : State ι} (hs : s ∈ Pure ι) :
    SIRS.State.Admissible (s.u, s.p) where
  x_nonneg i := by
    rw [← ofSingle_x, ← Pure.eq_ofSingle hs]
    exact (hs.1 i).1
  y_nonneg i := (hs.1 i).2.1
  z_nonneg i := (hs.1 i).2.2.2.1

theorem isClosed_v : IsClosed {s : State ι | s.v = 0} :=
  isClosed_eq (continuous_fst.comp continuous_snd) continuous_const

theorem isClosed_q : IsClosed {s : State ι | s.q = 0} :=
  isClosed_eq (continuous_snd.comp (continuous_snd.comp continuous_snd)) continuous_const

variable [Fintype ι] {P : Params ι}

theorem isCompact_without₂ : IsCompact (Without₂ ι) := isCompact_admissible.inter_right isClosed_v

theorem isCompact_pure : IsCompact (Pure ι) :=
  isCompact_admissible.inter_right (isClosed_v.inter isClosed_q)

theorem dist_ofSingle (a b : SIRS.State ι) : dist (ofSingle a) (ofSingle b) = dist a b := by
  simp only [ofSingle, Prod.dist_eq, dist_self]
  rw [max_eq_left (dist_nonneg : 0 ≤ dist a.z b.z), max_eq_right (dist_nonneg : 0 ≤ dist a.z b.z)]
  rfl

theorem dist_pure {s : State ι} (hs : s.v = 0) :
    dist s (ofSingle (s.u, s.p)) = dist s.q (0 : ι → ℝ) := by
  have h1 : dist s (ofSingle (s.u, s.p))
      = max (dist s.u s.u) (max (dist s.v 0) (max (dist s.p s.p) (dist s.q 0))) := rfl
  rw [h1, hs, dist_self, dist_self, dist_self, max_eq_right dist_nonneg, max_eq_right dist_nonneg,
    max_eq_right dist_nonneg]

section Solutions

variable (hP : P.Nonneg) {z : ℝ → State ι} (hz : Solves P.field z) (h0 : z 0 ∈ admissible ι)

include hP hz h0

/-- Without infections by variant 2 at the start there are none later. -/
theorem v_eq_zero (hv : (z 0).v = 0) {t : ℝ} (ht : 0 ≤ t) : (z t).v = 0 := by
  have hadm := fun t ht => stays_admissible (t := t) hP hz h0 ht
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ i, ∑ j, P.M i j := ⟨_, rfl⟩
  have h1 := le_exp_mul_of_deriv_le (f := fun t => ∑ i, (z t).v i)
    (f' := fun t => ∑ i, P.dv (z t) i) (c := C)
    (fun t ht => HasDerivWithinAt.fun_sum fun i _ => State.hasDerivWithinAt_v (hz t ht) i)
    (fun t ht => by
      have hs := hadm t ht
      rw [hC, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : ∑ j, P.M i j * (z t).v j ≤ (∑ j, P.M i j) * ∑ j, (z t).v j := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => (hs j).2.2.1) (Finset.mem_univ j)) (hP.M_nonneg i j)
      have h3 : 0 ≤ ∑ j, P.M i j * (z t).v j := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hP.M_nonneg i j) (hs j).2.2.1
      have h4 : (z t).x i ≤ 1 := by linarith [(z t).sum_eq_one i, hs i]
      have h5 := mul_le_mul_of_nonneg_right h4 h3
      have h6 := mul_nonneg (hP.γ₂_pos i).le (hs i).2.2.1
      change (z t).x i * ∑ j, P.M i j * (z t).v j - P.γ₂ i * (z t).v i ≤ _
      linarith) ht
  simp only [hv, Pi.zero_apply, Finset.sum_const_zero, mul_zero] at h1
  have h2 := fun i => (hadm t ht i).2.2.1
  exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h2 i).1
    (le_antisymm h1 (Finset.sum_nonneg fun i _ => h2 i)) i (Finset.mem_univ i)

/-- Then the fractions `q` decay exponentially. -/
theorem q_le (hv : (z 0).v = 0) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    (z t).q i ≤ Real.exp (-P.δ₂ i * t) * (z 0).q i :=
  le_exp_mul_of_deriv_le (f := fun t => (z t).q i) (f' := fun t => P.dq (z t) i)
    (fun t ht => State.hasDerivWithinAt_q (hz t ht) i) (fun t ht => by
      have h1 : (z t).v i = 0 := congrFun (v_eq_zero hP hz h0 hv ht) i
      simp only [Params.dq, h1]
      linarith) ht

theorem q_le_start (hv : (z 0).v = 0) (i : ι) {t : ℝ} (ht : 0 ≤ t) : (z t).q i ≤ (z 0).q i :=
  (q_le hP hz h0 hv i ht).trans (mul_le_of_le_one_left (h0 i).2.2.2.2 (Real.exp_le_one_iff.2 (by
    linarith [mul_nonneg (hP.δ₂_pos i).le ht])))

theorem tendsto_q (hv : (z 0).v = 0) (i : ι) : Tendsto (fun t => (z t).q i) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => -P.δ₂ i * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (hP.δ₂_pos i))
  have h2 := (Real.tendsto_exp_atBot.comp h1).mul_const ((z 0).q i)
  rw [zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (stays_admissible hP hz h0 ht i).2.2.2.2
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact q_le hP hz h0 hv i ht

/-- A solution in `Pure` is a solution of the one-variant model. -/
theorem pure_solution (hv : (z 0).v = 0) (hq : (z 0).q = 0) :
    (∀ t, 0 ≤ t → z t ∈ Pure ι) ∧ P.single₁.IsSolution fun t => ((z t).u, (z t).p) := by
  have h1 : ∀ t, 0 ≤ t → z t ∈ Pure ι := fun t ht =>
    ⟨stays_admissible hP hz h0 ht, v_eq_zero hP hz h0 hv ht, funext fun i => le_antisymm
      ((q_le_start hP hz h0 hv i ht).trans_eq (congrFun hq i))
      (stays_admissible hP hz h0 ht i).2.2.2.2⟩
  refine ⟨h1, fun t ht => (HasDerivWithinAt.prodMk
    (hasDerivWithinAt_pi.2 fun i => State.hasDerivWithinAt_u (hz t ht) i)
    (hasDerivWithinAt_pi.2 fun i => State.hasDerivWithinAt_p (hz t ht) i)).congr_deriv
      (Prod.ext (funext fun i => ?_) rfl)⟩
  change (z t).x i * ∑ j, P.W i j * (z t).u j - P.γ₁ i * (z t).u i
    = SIRS.State.x ((z t).u, (z t).p) i * ∑ j, P.W i j * (z t).u j - P.γ₁ i * (z t).u i
  rw [← ofSingle_x, ← Pure.eq_ofSingle (h1 t ht)]

end Solutions

/-- **Without infections immunity is lost** and the solution converges to the state `0`, in which
everybody is susceptible. -/
theorem tendsto_free (hP : P.Nonneg) {z : ℝ → State ι} (hz : Solves P.field z)
    (h0 : z 0 ∈ admissible ι) (hu : (z 0).u = 0) (hv : (z 0).v = 0) :
    Tendsto z atTop (𝓝 0) := by
  have h1 := solves_swap hz
  have h2 := State.swap_mem_admissible h0
  have hlim : ∀ {f : ℝ → ι → ℝ}, (∀ t, 0 ≤ t → f t = 0) → Tendsto f atTop (𝓝 0) := fun hf =>
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hf t ht).symm)
  exact (hlim fun t ht => v_eq_zero hP.swap h1 h2 hu ht).prodMk_nhds
    ((hlim fun t ht => v_eq_zero hP hz h0 hv ht).prodMk_nhds
      ((tendsto_pi_nhds.2 fun i => tendsto_q hP.swap h1 h2 hu i).prodMk_nhds
        (tendsto_pi_nhds.2 fun i => tendsto_q hP hz h0 hv i)))

/-- **Variant 1 alone settles**, for all positive rates. -/
theorem settlesAlone₁_of_valid [DecidableEq ι] (hP : P.Nonneg) (hV : P.single₁.Valid)
    (hR : 1 < P.single₁.R0) : ∃ e, P.single₁.IsEndemic e ∧ P.SettlesAlone₁ (ofSingle e) := by
  obtain ⟨-, -, e, he, huniq, hstab, hconv⟩ := (thresholdBehaviour hV).2.2 hR
  -- the solutions without infections by variant 2, as a semiflow
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_semiflow (F := P.field) P.contDiff_field.locallyLipschitz
    (isCompact_without₂ (ι := ι)) fun s hs => by
      obtain ⟨z, hz0, hz, hadm, -⟩ := exists_unique_solution hP hs.1
      exact ⟨z, hz0, hz, fun t ht => ⟨hadm t ht, v_eq_zero hP hz (hz0 ▸ hs.1) (hz0 ▸ hs.2) ht⟩⟩
  have hstart : ∀ s ∈ Without₂ ι, Φ.φ 0 s ∈ admissible ι ∧ (Φ.φ 0 s).v = 0 := fun s hs => by
    rw [Φ.zero s hs]; exact hs
  have hGK : Pure ι ⊆ Without₂ ι := fun s hs => ⟨hs.1, hs.2.1⟩
  have hpure : ∀ s ∈ Pure ι, (∀ t, 0 ≤ t → Φ.φ t s ∈ Pure ι) ∧
      P.single₁.IsSolution fun t => ((Φ.φ t s).u, (Φ.φ t s).p) := fun s hs =>
    pure_solution hP (hΦ s (hGK hs)) (hstart s (hGK hs)).1 (hstart s (hGK hs)).2
      (by rw [Φ.zero s (hGK hs)]; exact hs.2.2)
  have hdist : ∀ s ∈ Pure ι, dist s (ofSingle e) = dist ((s.u, s.p) : SIRS.State ι) e :=
    fun s hs => by
      conv_lhs => rw [Pure.eq_ofSingle hs]
      exact dist_ofSingle _ _
  -- in `Pure` the threshold theorem applies
  have hattr : ∀ s ∈ Pure ι, s.u ≠ 0 → ∀ ε > 0, ∃ T, 0 ≤ T ∧ dist (Φ.φ T s) (ofSingle e) < ε :=
    fun s hs hu ε hε => by
      have h1 := hconv _ (hpure s hs).2
        (by rw [Φ.zero s (hGK hs)]; exact Pure.single_admissible hs)
        (by rw [Φ.zero s (hGK hs)]; exact hu)
      obtain ⟨T, h2, h3⟩ := (((Metric.tendsto_nhds.1 h1) ε hε).and (eventually_ge_atTop 0)).exists
      exact ⟨T, h3, by rw [hdist _ ((hpure s hs).1 T h3)]; exact h2⟩
  have hstabG : Φ.StableOn (Pure ι) (ofSingle e) := fun ε hε => by
    obtain ⟨η, hη, h1⟩ := hstab ε hε
    refine ⟨η, hη, fun s hs hd t ht => ?_⟩
    rw [hdist _ ((hpure s hs).1 t ht)]
    refine h1 _ (hpure s hs).2 ?_ ?_ t ht
    · rw [Φ.zero s (hGK hs)]; exact Pure.single_admissible hs
    · rw [Φ.zero s (hGK hs), ← hdist s hs]; exact hd
  have hstabK : Φ.StableOn (Without₂ ι) (ofSingle e) := by
    refine Φ.stable_of_retract isCompact_pure hGK (fun s hs => (hpure s hs).1) hstabG
      (r₀ := dist (0 : ι → ℝ) e.y) (dist_pos.2 he.y_ne_zero.symm)
      (fun s hs hd => hattr s hs fun hu => ?_)
      (ρ := fun s => ofSingle (s.u, s.p)) (fun s hs => ⟨ofSingle_admissible ⟨fun i => ?_,
        fun i => (hs.1 i).2.1, fun i => (hs.1 i).2.2.2.1⟩, rfl, rfl⟩) (fun s hs => ?_)
      (fun s hs => ?_) fun s hs t ht => ?_
    · refine hd.not_ge ?_
      rw [← hu]
      exact le_max_left _ _
    · have h1 : s.v i = 0 := congrFun hs.2 i
      have h2 := s.sum_eq_one i
      change 0 ≤ 1 - s.u i - s.p i
      linarith [(hs.1 i).1, (hs.1 i).2.2.2.2]
    · rw [dist_ofSingle]
      exact max_le (le_max_left _ _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · rw [dist_pure hs.2]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [dist_pure hs.2, dist_pure (Φ.mem s hs t ht).2]
      refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist s.q 0 i)
      have h1 := ((Φ.mem s hs t ht).1 i).2.2.2.2
      have h2 := q_le_start hP (hΦ s hs) (hstart s hs).1 (hstart s hs).2 i ht
      rw [Φ.zero s hs] at h2
      rw [Pi.zero_apply, Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_of_nonneg h1,
        abs_of_nonneg (h1.trans h2)]
      exact h2
  -- variant 1 does not vanish in the limit
  obtain ⟨η, hη, hpers⟩ := persists_of_boundary hP isCompact_without₂ (fun s hs => hs.1) Φ hΦ
    fun s hs hu => ⟨0, invades₁_free hP hV hR, tendsto_free hP (hΦ s hs) (hstart s hs).1
      (by rw [Φ.zero s hs]; exact hu) (hstart s hs).2⟩
  have hconvK : ∀ s ∈ Without₂ ι, s.u ≠ 0 →
      Tendsto (fun t => Φ.φ t s) atTop (𝓝 (ofSingle e)) := fun s hs hu => by
    obtain ⟨T, hT, h1⟩ := hpers s hs hu
    obtain ⟨p, hp, ψ, hψ, hlim⟩ := isCompact_without₂.tendsto_subseq
      (x := fun n : ℕ => Φ.φ n s) fun n => Φ.mem s hs n n.cast_nonneg
    have hψt : Tendsto (fun k => (ψ k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
    have hq : p.q = 0 := funext fun i => tendsto_nhds_unique
      (((State.continuous_q i).tendsto p).comp hlim)
      ((tendsto_q hP (hΦ s hs) (hstart s hs).1 (hstart s hs).2 i).comp hψt)
    have hpu : p.u ≠ 0 := fun h => by
      have h2 : η ≤ ∑ i, p.u i := ge_of_tendsto
        (((continuous_finsetSum _ fun i _ => State.continuous_u i).tendsto p).comp hlim)
        ((hψt.eventually_ge_atTop T).mono fun k hk => h1 _ hk)
      rw [h] at h2
      simp only [Pi.zero_apply, Finset.sum_const_zero] at h2
      exact h2.not_gt hη
    refine Semiflow.tendsto_of_stable hstabK hs hp (fun ε hε => ?_)
      (hattr p ⟨hp.1, hp.2, hq⟩ hpu)
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 hlim) ε hε).exists
    exact ⟨ψ k, Nat.cast_nonneg _, hk⟩
  refine ⟨e, he, ⟨(isOnly₁_iff hP.δ₂_pos).2 ⟨e, he, rfl⟩, fun e' he' => ?_, fun ε hε => ?_,
    fun z hz h0 hu hv => ?_⟩⟩
  · obtain ⟨e₀, h1, h2⟩ := (isOnly₁_iff hP.δ₂_pos).1 he'
    rw [h2, huniq e₀ h1]
  · obtain ⟨η, hη, h1⟩ := hstabK ε hε
    refine ⟨η, hη, fun z hz h0 hd t ht => ?_⟩
    rw [hΦu z hz h0 t ht]
    exact h1 _ h0 hd t ht
  · refine (hconvK _ ⟨h0, hv⟩ hu).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hΦu z hz ⟨h0, hv⟩ t ht).symm

/-- **Variant 2 alone settles**, for all positive rates. -/
theorem settlesAlone₂_of_valid [DecidableEq ι] (hP : P.Nonneg) (hV : P.single₂.Valid)
    (hR : 1 < P.single₂.R0) :
    ∃ e, P.single₂.IsEndemic e ∧ P.SettlesAlone₂ (ofSingle e).swap := by
  obtain ⟨e, he, h⟩ := settlesAlone₁_of_valid (P := P.swap) hP.swap hV hR
  exact ⟨e, he, settlesAlone_swap h⟩

end SIRS.TwoVariants
