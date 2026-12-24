module

public import SIRS.Demography.Fractions
public import SIRS.VaccinatedNetwork.Clock

@[expose] public section

/-!
# A solution in the limit set on which a decreasing function is constant

`exists_limit_solution`: let `u` be a solution in a compact set `K` and `W` a continuous function on `K` that does not
increase along `u`. Then some solution `w` consists of limit points of `u`, and `W` is constant along `w`.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

/-- Two solutions that start close to each other are close at a later time. -/
theorem exists_dist_le (hF : LocallyLipschitz F) {K : Set E} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℝ → E, Solves F u → Solves F v → (∀ t, 0 ≤ t → t ≤ T → u t ∈ K) →
      (∀ t, 0 ≤ t → t ≤ T → v t ∈ K) → dist (u T) (v T) ≤ C * dist (u 0) (v 0) := by
  obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact hK
  refine ⟨Real.exp (L * (T - 0)), Real.exp_pos _, fun u v hu hv huK hvK => ?_⟩
  have h1 : ∀ {u}, Solves F u → ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt u (F (u t)) (Ici t) t := fun hu t ht =>
    (hu t ht.1).mono (Ici_subset_Ici.2 ht.1)
  have h2 := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => K) (K := L) (a := 0) (b := T)
    (f := u) (g := v) (δ := dist (u 0) (v 0)) (fun _ _ => hL)
    (hu.continuousOn.mono Icc_subset_Ici_self) (h1 hu) (fun t ht => huK t ht.1 ht.2.le)
    (hv.continuousOn.mono Icc_subset_Ici_self) (h1 hv) (fun t ht => hvK t ht.1 ht.2.le) le_rfl T
    ⟨hT, le_rfl⟩
  rwa [mul_comm] at h2

theorem exists_limit_solution (hF : LocallyLipschitz F) {K : Set E} (hK : IsCompact K) {u : ℝ → E}
    (hu : Solves F u) (huK : ∀ t, 0 ≤ t → u t ∈ K) (hex : ∀ s ∈ K, ∃ w : ℝ → E, w 0 = s ∧ Solves F w)
    {W : E → ℝ} (hW : ContinuousOn W K) (hanti : AntitoneOn (fun t => W (u t)) (Ici 0)) :
    ∃ w : ℝ → E, Solves F w ∧ (∀ t, 0 ≤ t → w t ∈ K) ∧ (∀ t, 0 ≤ t → W (w t) = W (w 0)) ∧
      ∀ t, 0 ≤ t → ∀ ε > 0, ∀ T, ∃ s, T ≤ s ∧ 0 ≤ s ∧ dist (u s) (w t) < ε := by
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n : ℕ => u n) fun n => huK n n.cast_nonneg
  obtain ⟨w, hw0, hw⟩ := hex p hp
  -- the shifted solutions converge to `w`
  have hshift : ∀ t, 0 ≤ t → Tendsto (fun k => u (φ k + t)) atTop (𝓝 (w t)) := fun t ht => by
    obtain ⟨C, hC, hdist⟩ := exists_dist_le hF
      (hK.union ((isCompact_Icc (a := (0 : ℝ)) (b := t)).image_of_continuousOn
        (hw.continuousOn.mono Icc_subset_Ici_self))) ht
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have h1 := (tendsto_iff_dist_tendsto_zero.1 hlim).const_mul C
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h1
    have h2 := hdist (fun τ => u (φ k + τ)) w (VaccinatedNetwork.solves_translate hu (Nat.cast_nonneg _)) hw
      (fun τ hτ _ => Or.inl (huK _ (add_nonneg (Nat.cast_nonneg _) hτ)))
      fun τ hτ hτ' => Or.inr (mem_image_of_mem w ⟨hτ, hτ'⟩)
    simpa [hw0] using h2
  have hmem : ∀ t, 0 ≤ t → ∀ k, u (φ k + t) ∈ K := fun t ht k => huK _ (add_nonneg (Nat.cast_nonneg _) ht)
  have hwK : ∀ t, 0 ≤ t → w t ∈ K := fun t ht =>
    hK.isClosed.mem_of_tendsto (hshift t ht) (Eventually.of_forall (hmem t ht))
  have hφt : ∀ t : ℝ, Tendsto (fun k => (φ k : ℝ) + t) atTop atTop := fun t =>
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  -- `W` has a limit along `u`
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun t => W (u t)) atTop (𝓝 l) := by
    obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hW).bddBelow
    have h1 : Antitone fun t => W (u (max t 0)) := fun s t hst =>
      hanti (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hst)
    refine ⟨_, (tendsto_atTop_ciInf h1 ⟨m, ?_⟩).congr' ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hm (mem_image_of_mem W (huK _ (le_max_right _ _)))
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [max_eq_left ht]
  have hWl : ∀ t, 0 ≤ t → W (w t) = l := fun t ht => by
    have h1 : Tendsto (fun k => W (u (φ k + t))) atTop (𝓝 (W (w t))) :=
      (hW _ (hwK t ht)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hshift t ht, Eventually.of_forall (hmem t ht)⟩)
    exact tendsto_nhds_unique h1 (hl.comp (hφt t))
  refine ⟨w, hw, hwK, fun t ht => by rw [hWl t ht, hWl 0 le_rfl], fun t ht ε hε T => ?_⟩
  have h1 := (hshift t ht).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨k, h2, h3, h4⟩ := (h1.and (((hφt t).eventually_ge_atTop T).and ((hφt t).eventually_ge_atTop 0))).exists
  exact ⟨_, h3, h4, h2⟩

end SIRS.FatalNetwork
