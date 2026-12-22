module

public import SIRS.Dynamics.Positivity

@[expose] public section

/-!
# A strictly decreasing function forces convergence

* `tendsto_of_strictLyapunov`: the abstract argument, for a curve in any topological space. No flow
  and no LaSalle principle is needed.
* `Params.tendsto_of_strictLyapunov`: the version for the model, for any number of cities. The
  function `L` only has to make sense on a set `G` of states that contains all admissible states
  with infection in every city. So `G` may be this set itself (for functions with `log (y i)` for
  every city) or all states with `y ≠ 0` (for functions that only blow up when all `y i` vanish).
-/

open Set Filter Topology

namespace SIRS

/-- Let `u` be a curve in `G` and `L` a function on `G` with derivative `D` along `u`. If

* `L` has a strict minimum at `e`,
* every set `{L ≤ c}` lies in a compact subset of `G` ("`L` gets large at the boundary of `G`"),
* `D ≤ 0`, and `D < 0` except at `e`,

then `u` converges to `e`. -/
theorem tendsto_of_strictLyapunov {X : Type*} [TopologicalSpace X] {G : Set X} {L D : X → ℝ}
    {e : X} {u : ℝ → X} {t₀ : ℝ} (hL : ContinuousOn L G) (hD : ContinuousOn D G)
    (hmin : ∀ s ∈ G, s ≠ e → L e < L s)
    (hsub : ∀ c, ∃ K ⊆ G, IsCompact K ∧ ∀ s ∈ G, L s ≤ c → s ∈ K)
    (hle : ∀ s ∈ G, D s ≤ 0) (hlt : ∀ s ∈ G, s ≠ e → D s < 0)
    (huG : ∀ t, t₀ ≤ t → u t ∈ G)
    (hu : ∀ t, t₀ ≤ t → HasDerivWithinAt (fun τ => L (u τ)) (D (u t)) (Ici t₀) t) :
    Tendsto u atTop (𝓝 e) := by
  have hanti : AntitoneOn (fun τ => L (u τ)) (Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun τ hτ => (hu τ hτ).continuousWithinAt)
      (fun τ hτ => (hu τ (interior_subset hτ)).mono interior_subset)
      fun τ hτ => hle _ (huG τ (interior_subset hτ))
  -- the curve stays in a compact set `K`
  obtain ⟨K, hKG, hK, hKL⟩ := hsub (L (u t₀))
  have huK : ∀ t, t₀ ≤ t → u t ∈ K := fun t ht =>
    hKL _ (huG t ht) (hanti self_mem_Ici ht ht)
  -- `L` comes arbitrarily close to its minimum along the curve
  have hclose : ∀ c, L e < c → ∃ t, t₀ ≤ t ∧ L (u t) < c := by
    intro c hc
    by_contra! hall
    have hK' : IsCompact (K ∩ L ⁻¹' Ici c) := by
      obtain ⟨F, hF, hFK⟩ := continuousOn_iff_isClosed.1 (hL.mono hKG) (Ici c) isClosed_Ici
      rw [inter_comm, hFK, inter_comm]
      exact hK.inter_right hF
    have hne : (K ∩ L ⁻¹' Ici c).Nonempty := ⟨u t₀, huK t₀ le_rfl, hall t₀ le_rfl⟩
    obtain ⟨m, hm, hmax⟩ := hK'.exists_isMaxOn hne (hD.mono fun s hs => hKG hs.1)
    have hme : m ≠ e := by
      rintro rfl
      exact absurd hm.2 (not_le.2 hc)
    have hη : D m < 0 := hlt m (hKG hm.1) hme
    -- so `L` would decrease at least linearly
    have hlin : AntitoneOn (fun τ => L (u τ) - D m * τ) (Ici t₀) := by
      have hd : ∀ τ, t₀ ≤ τ →
          HasDerivWithinAt (fun τ => L (u τ) - D m * τ) (D (u τ) - D m) (Ici t₀) τ :=
        fun τ hτ => ((hu τ hτ).sub ((hasDerivWithinAt_id τ (Ici t₀)).const_mul (D m))).congr_deriv
          (by rw [mul_one])
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
        (fun τ hτ => (hd τ hτ).continuousWithinAt)
        (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
      have hτ' : t₀ ≤ τ := interior_subset hτ
      exact sub_nonpos.2 (hmax ⟨huK τ hτ', hall τ hτ'⟩)
    obtain ⟨T, hT0, hT⟩ : ∃ T, t₀ ≤ T ∧ L (u t₀) - D m * t₀ + D m * T < c := by
      have h1 : Tendsto (fun T => L (u t₀) - D m * t₀ + D m * T) atTop atBot :=
        tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atTop_of_neg hη)
      exact ((eventually_ge_atTop t₀).and (h1.eventually (eventually_lt_atBot c))).exists
    have h2 := hlin self_mem_Ici hT0 hT0
    have h3 := hall T hT0
    simp only at h2
    linarith
  -- outside a neighbourhood of `e`, `L` is bounded away from its minimum
  refine tendsto_nhds.2 fun U hU heU => ?_
  rcases (K \ U).eq_empty_or_nonempty with hem | hne
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact sdiff_eq_empty.1 hem (huK t ht)
  · obtain ⟨m, hm, hmle⟩ := (hK.diff hU).exists_isMinOn hne (hL.mono fun s hs => hKG hs.1)
    have hme : m ≠ e := by
      rintro rfl
      exact hm.2 heU
    obtain ⟨T, hT0, hT⟩ := hclose _ (hmin m (hKG hm.1) hme)
    filter_upwards [eventually_ge_atTop T] with t ht
    by_contra hU'
    have h1 : L m ≤ L (u t) := hmle ⟨huK t (hT0.trans ht), hU'⟩
    have h2 : L (u t) ≤ L (u T) := hanti hT0 (hT0.trans ht) ht
    linarith

variable {ι : Type*}

theorem State.continuous_y (i : ι) : Continuous fun s : State ι => s.y i :=
  (continuous_apply i).comp continuous_fst

theorem State.continuous_z (i : ι) : Continuous fun s : State ι => s.z i :=
  (continuous_apply i).comp continuous_snd

theorem State.continuous_x (i : ι) : Continuous fun s : State ι => s.x i :=
  (continuous_const.sub (State.continuous_y i)).sub (State.continuous_z i)

/-- The admissible states form a compact set. -/
theorem isCompact_admissible : IsCompact {s : State ι | s.Admissible} := by
  refine (isCompact_Icc (a := (0 : State ι)) (b := 1)).of_isClosed_subset ?_ fun s hs =>
    ⟨⟨hs.y_nonneg, hs.z_nonneg⟩, ⟨hs.y_le_one, hs.z_le_one⟩⟩
  have : {s : State ι | s.Admissible} =
      (⋂ i, {s | 0 ≤ s.x i}) ∩ ((⋂ i, {s | 0 ≤ s.y i}) ∩ ⋂ i, {s | 0 ≤ s.z i}) := by
    ext s
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨h.x_nonneg, h.y_nonneg, h.z_nonneg⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_x i)).inter
    ((isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_y i)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_z i)))

variable [Fintype ι] {P : Params ι} {e : State ι}

/-- **From "`L` strictly decreases" to convergence**, for any number of cities. Let `G` be a set of
states that contains all admissible states with infection in every city, and let `L` be a function
on `G` with derivative `D` along solutions. If `e` is an equilibrium in `G`, `L` has a
strict minimum at `e`, every set `{L ≤ c}` lies in a compact subset of `G`, and `D < 0` on `G`
except at `e`, then every solution with an admissible start and `y ≠ 0` converges to `e`.

The start itself need not lie in `G`. -/
theorem Params.tendsto_of_strictLyapunov (hP : P.Valid) (he : P.field e = 0)
    {G : Set (State ι)} (hG : ∀ s : State ι, s.Admissible → (∀ i, 0 < s.y i) → s ∈ G) (heG : e ∈ G)
    {L D : State ι → ℝ} (hL : ContinuousOn L G) (hD : ContinuousOn D G)
    (hmin : ∀ s ∈ G, s ≠ e → L e < L s)
    (hsub : ∀ c, ∃ K ⊆ G, IsCompact K ∧ ∀ s ∈ G, L s ≤ c → s ∈ K)
    (hlt : ∀ s ∈ G, s ≠ e → D s < 0)
    (hder : ∀ v : ℝ → State ι, P.IsSolution v → ∀ t, 0 ≤ t → v t ∈ G →
      HasDerivWithinAt (fun τ => L (v τ)) (D (v t)) (Ici 0) t)
    {u : ℝ → State ι} (hu : P.IsSolution u) (h0 : (u 0).Admissible) (hy : (u 0).y ≠ 0) :
    Tendsto u atTop (𝓝 e) := by
  have hDe : D e = 0 := by
    have h1 := hder _ (P.isSolution_const he) 0 le_rfl heG
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 (hasDerivWithinAt_const _ _ _)
  have huG : ∀ t, 1 ≤ t → u t ∈ G := fun t ht =>
    have ht' : (0 : ℝ) < t := one_pos.trans_le ht
    hG _ (hu.admissible hP.nonneg h0 ht'.le) (hu.y_pos hP h0 hy ht')
  refine SIRS.tendsto_of_strictLyapunov (t₀ := 1) hL hD hmin hsub (fun s hs => ?_) hlt huG
    fun t ht => (hder u hu t (zero_le_one.trans ht) (huG t ht)).mono (Ici_subset_Ici.2 zero_le_one)
  rcases eq_or_ne s e with rfl | hne
  · exact hDe.le
  · exact (hlt s hs hne).le

end SIRS
