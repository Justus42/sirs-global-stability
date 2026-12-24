module

public import SIRS.TwoVariants.Dynamics
public import SIRS.Threshold.Main

@[expose] public section

/-!
# One variant alone, derived from the threshold theorem

If both variants lose immunity at the same rate in every city, then without infections by variant 2
the fractions `u` and `p + q` solve the SIRS model with variant 1 only (`toSingle`, `ofSingle`). So
`thresholdBehaviour` of `SIRS/Threshold/Main.lean` applies: variant 1 alone settles at its
equilibrium (`settlesAlone₁`), and likewise variant 2 (`settlesAlone₂`).
-/

open Set Filter Topology

namespace SIRS.TwoVariants

variable {ι : Type*}

/-- The state of the one-variant model: infected with variant 1, and immune for whatever reason. -/
def State.toSingle (s : State ι) : SIRS.State ι := (s.u, fun i => s.p i + s.q i)

/-- The state with variant 1 only that belongs to a state of the one-variant model. -/
def ofSingle (e : SIRS.State ι) : State ι := (e.y, 0, e.z, 0)

theorem ofSingle_x (e : SIRS.State ι) (i : ι) : (ofSingle e).x i = e.x i := by
  change 1 - e.y i - 0 - e.z i - 0 = 1 - e.y i - e.z i
  ring

theorem toSingle_x {s : State ι} (hv : s.v = 0) (i : ι) : s.toSingle.x i = s.x i := by
  have h : s.v i = 0 := congrFun hv i
  change 1 - s.u i - (s.p i + s.q i) = 1 - s.u i - s.v i - s.p i - s.q i
  rw [h]
  ring

theorem toSingle_admissible {s : State ι} (hs : s ∈ admissible ι) (hv : s.v = 0) :
    s.toSingle.Admissible where
  x_nonneg i := by rw [toSingle_x hv]; exact (hs i).1
  y_nonneg i := (hs i).2.1
  z_nonneg i := add_nonneg (hs i).2.2.2.1 (hs i).2.2.2.2

theorem ofSingle_admissible {e : SIRS.State ι} (he : e.Admissible) :
    ofSingle e ∈ admissible ι := fun i =>
  ⟨by rw [ofSingle_x]; exact he.x_nonneg i, he.y_nonneg i, le_rfl, he.z_nonneg i, le_rfl⟩

variable [Fintype ι] {P : Params ι}

/-- Without infections by variant 2 a solution is `(u, 0, r - q, q)`, where `(u, r)` solves the
one-variant model and `q` decays exponentially. -/
theorem alone_solution (hδ : P.δ₁ = P.δ₂) (hS : P.single₁.Valid) {z : ℝ → State ι}
    (hz : Solves P.field z) (h0 : z 0 ∈ admissible ι) (hv : (z 0).v = 0) :
    ∃ y : ℝ → SIRS.State ι, y 0 = (z 0).toSingle ∧ P.single₁.IsSolution y ∧
      ∀ t, 0 ≤ t → z t = ((y t).y, 0, fun i => (y t).z i - (z 0).q i * Real.exp (-P.δ₂ i * t),
        fun i => (z 0).q i * Real.exp (-P.δ₂ i * t)) := by
  obtain ⟨y, hy0, hy, -⟩ := Params.globalExistence hS.nonneg _ (toSingle_admissible h0 hv)
  refine ⟨y, hy0, hy, fun t ht => ?_⟩
  refine hz.eq_of_eq P.contDiff_field.locallyLipschitz (v := fun t => ((y t).y, 0,
    fun i => (y t).z i - (z 0).q i * Real.exp (-P.δ₂ i * t),
    fun i => (z 0).q i * Real.exp (-P.δ₂ i * t))) (fun t ht => ?_) ?_ ht
  · have hq : ∀ i, HasDerivWithinAt (fun τ => (z 0).q i * Real.exp (-P.δ₂ i * τ))
        (-P.δ₂ i * ((z 0).q i * Real.exp (-P.δ₂ i * t))) (Ici 0) t := fun i => by
      have he : HasDerivAt (fun τ => Real.exp (-P.δ₂ i * τ))
          (Real.exp (-P.δ₂ i * t) * -P.δ₂ i) t := by
        simpa using ((hasDerivAt_id t).const_mul (-P.δ₂ i)).exp
      exact ((he.const_mul ((z 0).q i)).congr_deriv (by ring)).hasDerivWithinAt
    have h1 := hy t ht
    refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
      (HasDerivWithinAt.prodMk ((hasDerivWithinAt_const t _ (0 : ι → ℝ)).congr_deriv ?_)
        (HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
          (hasDerivWithinAt_pi.2 fun i => ?_)))
    · refine (SIRS.State.hasDerivWithinAt_y h1 i).congr_deriv ?_
      change (1 - (y t).y i - (y t).z i) * ∑ j, P.W i j * (y t).y j - P.γ₁ i * (y t).y i
        = (1 - (y t).y i - 0 - ((y t).z i - (z 0).q i * Real.exp (-P.δ₂ i * t))
          - (z 0).q i * Real.exp (-P.δ₂ i * t)) * ∑ j, P.W i j * (y t).y j - P.γ₁ i * (y t).y i
      ring
    · funext i
      simp [Params.dv, State.v]
    · refine ((SIRS.State.hasDerivWithinAt_z h1 i).sub (hq i)).congr_deriv ?_
      have h2 : P.δ₁ i = P.δ₂ i := congrFun hδ i
      change P.γ₁ i * (y t).y i - P.δ₁ i * (y t).z i
          - -P.δ₂ i * ((z 0).q i * Real.exp (-P.δ₂ i * t))
        = P.γ₁ i * (y t).y i - P.δ₁ i * ((y t).z i - (z 0).q i * Real.exp (-P.δ₂ i * t))
      rw [h2]
      ring
    · refine (hq i).congr_deriv ?_
      simp only [Params.dq, State.v, State.q, Pi.zero_apply]
      ring
  · simp only [hy0]
    refine Prod.ext rfl (Prod.ext hv (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
    · change (z 0).p i = (z 0).p i + (z 0).q i - (z 0).q i * Real.exp (-P.δ₂ i * 0)
      simp
    · change (z 0).q i = (z 0).q i * Real.exp (-P.δ₂ i * 0)
      simp

/-- Equilibria with variant 1 only are the endemic equilibria of the one-variant model. -/
theorem isOnly₁_iff (hδ : ∀ i, 0 < P.δ₂ i) {s : State ι} :
    P.IsOnly₁ s ↔ ∃ e, P.single₁.IsEndemic e ∧ s = ofSingle e := by
  constructor
  · intro h
    have hq : s.q = 0 := funext fun i => by
      have h1 : P.γ₂ i * s.v i - P.δ₂ i * s.q i = 0 :=
        congrFun (congrArg (fun a : State ι => a.q) h.stationary) i
      rw [h.v_eq_zero] at h1
      simp only [Pi.zero_apply, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h1
      exact h1.resolve_left (hδ i).ne'
    have hs : s = ofSingle (s.u, s.p) := Prod.ext rfl (Prod.ext h.v_eq_zero (Prod.ext rfl hq))
    refine ⟨(s.u, s.p), ⟨⟨fun i => ?_, fun i => (h.admissible i).2.1,
      fun i => (h.admissible i).2.2.2.1⟩, h.u_ne_zero, ?_⟩, hs⟩
    · rw [← ofSingle_x, ← hs]
      exact (h.admissible i).1
    · refine Prod.ext (funext fun i => ?_)
        (congrArg (fun a : State ι => a.p) h.stationary)
      have h1 : s.x i * ∑ j, P.W i j * s.u j - P.γ₁ i * s.u i = 0 :=
        congrFun (congrArg (fun a : State ι => a.u) h.stationary) i
      rw [hs, ofSingle_x] at h1
      exact h1
  · rintro ⟨e, he, rfl⟩
    refine ⟨ofSingle_admissible he.admissible, he.y_ne_zero, rfl, ?_⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (congrArg Prod.snd he.stationary) (funext fun i => ?_)))
    · change (ofSingle e).x i * ∑ j, P.W i j * e.y j - P.γ₁ i * e.y i = 0
      rw [ofSingle_x]
      exact he.dy_eq_zero i
    · change (ofSingle e).x i * ∑ j, P.M i j * (0 : ι → ℝ) j - P.γ₂ i * (0 : ι → ℝ) i = 0
      simp
    · change P.γ₂ i * (0 : ι → ℝ) i - P.δ₂ i * (0 : ι → ℝ) i = 0
      simp

/-- **Variant 1 alone settles**, by the threshold theorem. -/
theorem settlesAlone₁ [DecidableEq ι] (hP : P.Nonneg) (hδ : P.δ₁ = P.δ₂)
    (hS : P.single₁.Valid) (hR : 1 < P.single₁.R0) :
    ∃ e, P.single₁.IsEndemic e ∧ P.SettlesAlone₁ (ofSingle e) := by
  obtain ⟨-, -, e, he, huniq, hstab, hconv⟩ := (thresholdBehaviour hS).2.2 hR
  refine ⟨e, he, ⟨(isOnly₁_iff hP.δ₂_pos).2 ⟨e, he, rfl⟩, fun e' he' => ?_, ?_, ?_⟩⟩
  · obtain ⟨e₀, h1, h2⟩ := (isOnly₁_iff hP.δ₂_pos).1 he'
    rw [h2, huniq e₀ h1]
  · intro ε hε
    obtain ⟨η, hη, h⟩ := hstab (ε / 2) (half_pos hε)
    refine ⟨min (η / 2) (ε / 2), lt_min (half_pos hη) (half_pos hε),
      fun z hz ⟨h0, hv⟩ hd t ht => ?_⟩
    obtain ⟨y, hy0, hy, hzy⟩ := alone_solution hδ hS hz h0 hv
    -- the four distances at time `0`
    have hd1 := hd.trans_le (min_le_left _ _)
    have hd2 := hd.trans_le (min_le_right _ _)
    simp only [Prod.dist_eq, max_lt_iff] at hd1 hd2
    have hu0 := (dist_pi_lt_iff (half_pos hη)).1 hd1.1
    have hp0 := (dist_pi_lt_iff (half_pos hη)).1 hd1.2.2.1
    have hq0 := (dist_pi_lt_iff (half_pos hη)).1 hd1.2.2.2
    have hq1 := (dist_pi_lt_iff (half_pos hε)).1 hd2.2.2.2
    have hstart : dist (y 0) e < η := by
      rw [hy0, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hη, dist_pi_lt_iff hη]
      refine ⟨fun i => (hu0 i).trans (half_lt_self hη), fun i => ?_⟩
      have h1 := abs_lt.1 (hp0 i)
      have h2 := abs_lt.1 (hq0 i)
      change |(z 0).p i + (z 0).q i - e.z i| < η
      change -(η / 2) < (z 0).p i - e.z i ∧ (z 0).p i - e.z i < η / 2 at h1
      change -(η / 2) < (z 0).q i - 0 ∧ (z 0).q i - 0 < η / 2 at h2
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h3 := h y hy (hy0 ▸ toSingle_admissible h0 hv) hstart t ht
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff (half_pos hε),
      dist_pi_lt_iff (half_pos hε)] at h3
    have hq : ∀ i, 0 ≤ (z 0).q i * Real.exp (-P.δ₂ i * t) ∧
        (z 0).q i * Real.exp (-P.δ₂ i * t) < ε / 2 := fun i => by
      have h4 := (h0 i).2.2.2.2
      have h5 : Real.exp (-P.δ₂ i * t) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_nonneg (hP.δ₂_pos i).le ht
        linarith)
      have h6 : (z 0).q i - 0 < ε / 2 := (abs_lt.1 (hq1 i)).2
      exact ⟨mul_nonneg h4 (Real.exp_pos _).le,
        (mul_le_of_le_one_right h4 h5).trans_lt (by linarith)⟩
    rw [hzy t ht]
    simp only [ofSingle, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε]
    refine ⟨fun i => (h3.1 i).trans (half_lt_self hε), fun i => by simpa using hε, fun i => ?_,
      fun i => ?_⟩
    · have h7 : -(ε / 2) < (y t).z i - e.z i ∧ (y t).z i - e.z i < ε / 2 := abs_lt.1 (h3.2 i)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [h7.1, h7.2, (hq i).1, (hq i).2]
    · rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (hq i).1]
      linarith [(hq i).2]
  · intro z hz h0 hu hv
    obtain ⟨y, hy0, hy, hzy⟩ := alone_solution hδ hS hz h0 hv
    have hlim := hconv y hy (hy0 ▸ toSingle_admissible h0 hv) (by rw [hy0]; exact hu)
    have hq : ∀ i, Tendsto (fun t => (z 0).q i * Real.exp (-P.δ₂ i * t)) atTop (𝓝 0) := fun i => by
      have h1 : Tendsto (fun t => -P.δ₂ i * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (hP.δ₂_pos i))
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((z 0).q i)
    have h2 := (continuous_fst.tendsto e).comp hlim
    have h3 := (continuous_snd.tendsto e).comp hlim
    refine Tendsto.congr' (f₁ := fun t => ((y t).y, (0 : ι → ℝ),
      fun i => (y t).z i - (z 0).q i * Real.exp (-P.δ₂ i * t),
      fun i => (z 0).q i * Real.exp (-P.δ₂ i * t))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hzy t ht).symm
    · refine h2.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        ((tendsto_pi_nhds.2 fun i => ?_).prodMk_nhds (tendsto_pi_nhds.2 hq)))
      have h4 := ((tendsto_pi_nhds.1 h3) i).sub (hq i)
      rw [sub_zero] at h4
      exact h4

/-! ### Variant 2: exchange the variants -/

theorem isOnly_swap {e : State ι} : P.swap.IsOnly₁ e.swap ↔ P.IsOnly₂ e := by
  have hf : P.swap.field e.swap = 0 ↔ P.field e = 0 := by
    rw [P.swap_field]
    exact ⟨fun h => congrArg State.swap h, fun h => congrArg State.swap h⟩
  exact ⟨fun h => ⟨State.swap_mem_admissible h.admissible, h.v_eq_zero, h.u_ne_zero,
      hf.1 h.stationary⟩,
    fun h => ⟨State.swap_mem_admissible h.admissible, h.v_ne_zero, h.u_eq_zero,
      hf.2 h.stationary⟩⟩

theorem settlesAlone_swap {e : State ι} (h : P.swap.SettlesAlone₁ e.swap) :
    P.SettlesAlone₂ e where
  equilibrium := isOnly_swap.1 h.equilibrium
  unique e' he' := congrArg State.swap (h.unique _ (isOnly_swap.2 he'))
  stable ε hε := by
    obtain ⟨η, hη, h1⟩ := h.stable ε hε
    refine ⟨η, hη, fun z hz ⟨h0, hu⟩ hd t ht => ?_⟩
    rw [← State.dist_swap]
    exact h1 _ (solves_swap hz) ⟨State.swap_mem_admissible h0, hu⟩
      (by rw [State.dist_swap]; exact hd) t ht
  tendsto z hz h0 hv hu :=
    (State.continuous_swap.tendsto _).comp
      (h.tendsto _ (solves_swap hz) (State.swap_mem_admissible h0) hv hu)

/-- **Variant 2 alone settles**, by the threshold theorem. -/
theorem settlesAlone₂ [DecidableEq ι] (hP : P.Nonneg) (hδ : P.δ₁ = P.δ₂)
    (hS : P.single₂.Valid) (hR : 1 < P.single₂.R0) :
    ∃ e, P.single₂.IsEndemic e ∧ P.SettlesAlone₂ (ofSingle e).swap := by
  obtain ⟨e, he, h⟩ := settlesAlone₁ (P := P.swap) hP.swap hδ.symm hS hR
  exact ⟨e, he, settlesAlone_swap h⟩

end SIRS.TwoVariants
