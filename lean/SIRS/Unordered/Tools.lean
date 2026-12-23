module

public import SIRS.Demography.Fractions

@[expose] public section

/-!
# Two arguments of Lyapunov type

* `stableIn_of_local`: stability from a function that need only be nonincreasing close to the state;
* `tendsto_of_strict`: convergence from a function that strictly decreases except at `e`. That `e` is its
  minimum is a consequence, not an assumption.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

theorem stableIn_of_local [FiniteDimensional ℝ E] {Adm U : Set E} {e : E} (hAdm : IsClosed Adm)
    (he : e ∈ Adm) (hU : U ∈ 𝓝 e) {L D : E → ℝ} (hL : ContinuousOn L (U ∩ Adm))
    (hmin : ∀ s ∈ U ∩ Adm, s ≠ e → L e < L s) (hD : ∀ s ∈ U ∩ Adm, D s ≤ 0)
    (hinv : ∀ u, Solves F u → u 0 ∈ Adm → ∀ t, 0 ≤ t → u t ∈ Adm)
    (hder : ∀ u, Solves F u → ∀ t, 0 ≤ t → u t ∈ U ∩ Adm →
      HasDerivWithinAt (fun τ => L (u τ)) (D (u t)) (Ici 0) t) : StableIn F Adm e := by
  intro ε hε
  have := FiniteDimensional.proper ℝ E
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨r, hr⟩ : ∃ r, r = min r₀ ε := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min hr₀ hε
  have hin : ∀ s, dist s e ≤ r → s ∈ U := fun s hs =>
    hball (Metric.mem_closedBall.2 (hs.trans (hr ▸ min_le_left _ _)))
  -- on the sphere of radius `r`, `L` is at least some `m > L e`
  obtain ⟨m, hm, hmle⟩ : ∃ m, L e < m ∧ ∀ s ∈ Metric.sphere e r ∩ Adm, m ≤ L s := by
    rcases (Metric.sphere e r ∩ Adm).eq_empty_or_nonempty with h | h
    · exact ⟨L e + 1, by linarith, fun s hs => by simp [h] at hs⟩
    · have hsub : Metric.sphere e r ∩ Adm ⊆ U ∩ Adm := fun s hs =>
        ⟨hin s (Metric.mem_sphere.1 hs.1).le, hs.2⟩
      obtain ⟨p, hp, hpmin⟩ := ((isCompact_sphere e r).inter_right hAdm).exists_isMinOn h
        (hL.mono hsub)
      exact ⟨L p, hmin p (hsub hp) (Metric.ne_of_mem_sphere hp.1 hr0.ne'), fun s hs => hpmin hs⟩
  have h1 : ∀ᶠ s in 𝓝[U ∩ Adm] e, L s < m :=
    (hL e ⟨mem_of_mem_nhds hU, he⟩).eventually_lt_const hm
  obtain ⟨η, hη, hηm⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨min η r, lt_min hη hr0, fun u hu h0 hd t ht => ?_⟩
  refine lt_of_lt_of_le ?_ (hr ▸ min_le_right _ _ : r ≤ ε)
  by_contra! hfar
  -- the first time on the sphere
  have hcont : ContinuousOn (fun τ => dist (u τ) e) (Icc 0 t) :=
    (continuous_id.dist continuous_const).comp_continuousOn (hu.continuousOn.mono Icc_subset_Ici_self)
  have hd' : dist (u 0) e < r := hd.trans_le (min_le_right _ _)
  obtain ⟨T, ⟨hT, hTr⟩, hTmin⟩ : ∃ T, IsLeast (Icc 0 t ∩ (fun τ => dist (u τ) e) ⁻¹' {r}) T := by
    refine IsCompact.exists_isLeast ?_ ?_
    · exact isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton) inter_subset_left
    · obtain ⟨τ, hτ, hτr⟩ := intermediate_value_Icc ht hcont ⟨hd'.le, hfar⟩
      exact ⟨τ, hτ, hτr⟩
  have hTr : dist (u T) e = r := hTr
  have hle : ∀ τ ∈ Icc 0 T, dist (u τ) e ≤ r := fun τ hτ => by
    by_contra! h
    obtain ⟨τ', hτ', hr'⟩ := intermediate_value_Icc hτ.1
      (hcont.mono (Icc_subset_Icc_right (hτ.2.trans hT.2))) ⟨hd'.le, h.le⟩
    have h2 := hTmin ⟨⟨hτ'.1, hτ'.2.trans (hτ.2.trans hT.2)⟩, hr'⟩
    have h3 : τ = τ' := le_antisymm (hτ.2.trans h2) hτ'.2
    rw [h3] at h
    exact h.ne' hr'
  have hUA : ∀ τ ∈ Icc 0 T, u τ ∈ U ∩ Adm := fun τ hτ => ⟨hin _ (hle τ hτ), hinv u hu h0 τ hτ.1⟩
  have hanti : AntitoneOn (fun τ => L (u τ)) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun τ hτ => ((hder u hu τ hτ.1 (hUA τ hτ)).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun τ hτ => (hder u hu τ (interior_subset hτ).1 (hUA τ (interior_subset hτ))).mono
        (interior_subset.trans Icc_subset_Ici_self))
      fun τ hτ => hD _ (hUA τ (interior_subset hτ))
  have h2 : L (u T) ≤ L (u 0) := hanti ⟨le_rfl, hT.1⟩ ⟨hT.1, le_rfl⟩ hT.1
  have h3 : L (u 0) < m := hηm ⟨Metric.mem_ball.2 (hd.trans_le (min_le_left _ _)),
    hUA 0 ⟨le_rfl, hT.1⟩⟩
  have h4 := hmle (u T) ⟨Metric.mem_sphere.2 hTr, (hUA T ⟨hT.1, le_rfl⟩).2⟩
  linarith

omit [NormedSpace ℝ E] in
/-- If `L` strictly decreases along solutions in `G` except at `e`, then `e` is its strict minimum. -/
theorem lt_of_strict {G : Set E} {L D : E → ℝ} {e : E} (hL : ContinuousOn L G)
    (hD : ContinuousOn D G)
    (hsub : ∀ c, ∃ K ⊆ G, IsCompact K ∧ ∀ s ∈ G, L s ≤ c → s ∈ K)
    (hlt : ∀ s ∈ G, s ≠ e → D s < 0) (hDe : D e = 0)
    (hsol : ∀ s ∈ G, ∃ u : ℝ → E, u 0 = s ∧ ∀ t, 0 ≤ t → u t ∈ G ∧
      HasDerivWithinAt (fun τ => L (u τ)) (D (u t)) (Ici 0) t) {s : E} (hs : s ∈ G) (hne : s ≠ e) :
    L e < L s := by
  have hle : ∀ s ∈ G, D s ≤ 0 := fun s hs => by
    rcases eq_or_ne s e with rfl | h
    · exact hDe.le
    · exact (hlt s hs h).le
  have hanti : ∀ u : ℝ → E, (∀ t, 0 ≤ t → u t ∈ G ∧
      HasDerivWithinAt (fun τ => L (u τ)) (D (u t)) (Ici 0) t) →
      AntitoneOn (fun τ => L (u τ)) (Ici 0) := fun u hu =>
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun τ hτ => (hu τ hτ).2.continuousWithinAt)
      (fun τ hτ => (hu τ (interior_subset hτ)).2.mono interior_subset)
      fun τ hτ => hle _ (hu τ (interior_subset hτ)).1
  -- the weak inequality
  have weak : ∀ s ∈ G, L e ≤ L s := fun s hs => by
    by_contra! h
    obtain ⟨u, hu0, hu⟩ := hsol s hs
    obtain ⟨K, hKG, hK, hKL⟩ := hsub (L s)
    have hK' : IsCompact (K ∩ L ⁻¹' Iic (L s)) := by
      obtain ⟨F, hF, hFK⟩ := continuousOn_iff_isClosed.1 (hL.mono hKG) (Iic (L s)) isClosed_Iic
      rw [inter_comm, hFK, inter_comm]
      exact hK.inter_right hF
    have huK : ∀ t, 0 ≤ t → u t ∈ K ∩ L ⁻¹' Iic (L s) := fun t ht => by
      have h1 : L (u t) ≤ L (u 0) := hanti u hu self_mem_Ici ht ht
      rw [hu0] at h1
      exact ⟨hKL _ (hu t ht).1 h1, h1⟩
    have hsubG : K ∩ L ⁻¹' Iic (L s) ⊆ G := fun x hx => hKG hx.1
    obtain ⟨m, hm, hmax⟩ := hK'.exists_isMaxOn ⟨_, huK 0 le_rfl⟩ (hD.mono hsubG)
    obtain ⟨b, hb, hmin⟩ := hK'.exists_isMinOn ⟨_, huK 0 le_rfl⟩ (hL.mono hsubG)
    have hη : D m < 0 := hlt m (hsubG hm) fun h' => by
      have h2 : L m ≤ L s := hm.2
      rw [h'] at h2
      linarith
    have hlin : AntitoneOn (fun τ => L (u τ) - D m * τ) (Ici 0) := by
      have hd : ∀ τ, 0 ≤ τ →
          HasDerivWithinAt (fun τ => L (u τ) - D m * τ) (D (u τ) - D m) (Ici 0) τ :=
        fun τ hτ => ((hu τ hτ).2.sub ((hasDerivWithinAt_id τ (Ici 0)).const_mul (D m))).congr_deriv
          (by rw [mul_one])
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun τ hτ => (hd τ hτ).continuousWithinAt)
        (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
      exact sub_nonpos.2 (hmax (huK τ (interior_subset hτ)))
    have hT : 0 ≤ (L b - L s - 1) / D m := by
      have h2 : L b ≤ L (u 0) := hmin (huK 0 le_rfl)
      rw [hu0] at h2
      exact div_nonneg_of_nonpos (by linarith) hη.le
    have h2 := hlin self_mem_Ici hT hT
    have h3 : L b ≤ L (u ((L b - L s - 1) / D m)) := hmin (huK _ hT)
    simp only [mul_zero, sub_zero, hu0, mul_div_cancel₀ _ hη.ne] at h2
    linarith
  refine (weak s hs).lt_of_ne fun h => ?_
  obtain ⟨u, hu0, hu⟩ := hsol s hs
  have hconst : ∀ t ∈ Ici (0 : ℝ), L (u t) = L e := fun t ht => by
    have h1 : L (u t) ≤ L (u 0) := hanti u hu self_mem_Ici ht ht
    rw [hu0, ← h] at h1
    exact le_antisymm h1 (weak _ (hu t ht).1)
  have h1 := (hu 0 le_rfl).2
  have h2 : HasDerivWithinAt (fun τ => L (u τ)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (L e)).congr hconst (hconst 0 self_mem_Ici)
  have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
  rw [hu0] at h3
  exact (hlt s hs hne).ne h3

omit [NormedSpace ℝ E] in
/-- **Convergence** from a function that strictly decreases except at `e`. -/
theorem tendsto_of_strict {G : Set E} {L D : E → ℝ} {e : E} (hL : ContinuousOn L G)
    (hD : ContinuousOn D G)
    (hsub : ∀ c, ∃ K ⊆ G, IsCompact K ∧ ∀ s ∈ G, L s ≤ c → s ∈ K)
    (hlt : ∀ s ∈ G, s ≠ e → D s < 0) (hDe : D e = 0)
    (hsol : ∀ s ∈ G, ∃ u : ℝ → E, u 0 = s ∧ ∀ t, 0 ≤ t → u t ∈ G ∧
      HasDerivWithinAt (fun τ => L (u τ)) (D (u t)) (Ici 0) t) {u : ℝ → E} {t₀ : ℝ}
    (hu : ∀ t, t₀ ≤ t → u t ∈ G ∧ HasDerivWithinAt (fun τ => L (u τ)) (D (u t)) (Ici t₀) t) :
    Tendsto u atTop (𝓝 e) :=
  tendsto_of_strictLyapunov hL hD (fun _ hs hne => lt_of_strict hL hD hsub hlt hDe hsol hs hne)
    hsub (fun s hs => by
      rcases eq_or_ne s e with rfl | h
      · exact hDe.le
      · exact (hlt s hs h).le) hlt (fun t ht => (hu t ht).1) fun t ht => (hu t ht).2

end SIRS.Unified.Unordered
