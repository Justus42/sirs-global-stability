module

public import Mathlib

@[expose] public section

/-!
# Finitely many functions that decrease where they are largest

Tools for a Lyapunov function of the form `max_k f k`, which is not differentiable. Everything is
said about the finite family `f` itself: "the maximum is at most `a`" reads `∀ k, f k ≤ a`.

* `le_barrier`: a moving bound that is never crossed.
* `le_of_faces_neg`: the special case of a constant bound.
* `exists_lt_of_faces_neg`: a curve in a compact set gets below the level `c`, if on this set the
  largest `f k` decreases as long as it is at least `c`.
-/

open Set Filter Topology

namespace SIRS

variable {κ : Type*} [Fintype κ]

/-- If all `g k ≤ a` at time `t₀`, and any `g k` that touches the bound `a` from below grows slower
than `a`, then `g k ≤ a` at all later times. -/
theorem le_barrier {g g' : κ → ℝ → ℝ} {a a' : ℝ → ℝ} {t₀ : ℝ}
    (hg : ∀ k t, t₀ ≤ t → HasDerivWithinAt (g k) (g' k t) (Ici t₀) t)
    (ha : ∀ t, t₀ ≤ t → HasDerivWithinAt a (a' t) (Ici t₀) t) (h0 : ∀ k, g k t₀ ≤ a t₀)
    (hlt : ∀ t, t₀ ≤ t → (∀ j, g j t ≤ a t) → ∀ k, g k t = a t → g' k t < a' t)
    {t : ℝ} (ht : t₀ ≤ t) (k : κ) : g k t ≤ a t := by
  have hsub : Icc t₀ t ⊆ {τ | ∀ k, g k τ ≤ a τ} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ h0 ?_
    · have hc : ∀ k, IsClosed {τ ∈ Icc t₀ t | g k τ ≤ a τ} := fun k =>
        isClosed_Icc.isClosed_le
          (fun τ hτ => (hg k τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self)
          (fun τ hτ => (ha τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self)
      have : {τ | ∀ k, g k τ ≤ a τ} ∩ Icc t₀ t =
          Icc t₀ t ∩ ⋂ k, {τ ∈ Icc t₀ t | g k τ ≤ a τ} := by
        ext τ
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
        exact ⟨fun h => ⟨h.2, fun k => ⟨h.2, h.1 k⟩⟩, fun h => ⟨fun k => (h.2 k).2, h.1⟩⟩
      rw [this]
      exact isClosed_Icc.inter (isClosed_iInter hc)
    · rintro τ ⟨hτ, hτ0, -⟩ r (hr : τ < r)
      have hright : ∀ k, ∀ᶠ σ in 𝓝[>] τ, g k σ ≤ a σ := by
        intro k
        have h1 : HasDerivWithinAt (fun σ => g k σ - a σ) (g' k τ - a' τ) (Ici τ) τ :=
          ((hg k τ hτ0).sub (ha τ hτ0)).mono (Ici_subset_Ici.2 hτ0)
        rcases (hτ k).lt_or_eq with h | h
        · have h2 := (h1.continuousWithinAt.mono Ioi_subset_Ici_self).eventually_lt_const
            (sub_neg.2 h)
          exact h2.mono fun σ hσ => (sub_neg.1 hσ).le
        · have h2 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
            (h1.mono Ioi_subset_Ici_self)
          have h3 := h2.eventually_lt_const (sub_neg.2 (hlt τ hτ0 hτ k h))
          filter_upwards [h3, self_mem_nhdsWithin] with σ hσ (hσ' : τ < σ)
          rw [slope_def_field, div_neg_iff] at hσ
          rcases hσ with ⟨-, h4⟩ | ⟨h4, -⟩
          · linarith
          · linarith
      obtain ⟨σ, hσ, hσr⟩ := ((eventually_all.2 hright).and (Ioc_mem_nhdsGT hr)).exists
      exact ⟨σ, hσ, hσr⟩
  exact hsub ⟨ht, le_rfl⟩ k

variable {X : Type*} {f d : κ → X → ℝ} {u : ℝ → X} {t₀ : ℝ}

/-- A level that no `f k` can cross upwards. -/
theorem le_of_faces_neg {c : ℝ}
    (hu : ∀ k t, t₀ ≤ t → HasDerivWithinAt (fun τ => f k (u τ)) (d k (u t)) (Ici t₀) t)
    (hneg : ∀ t, t₀ ≤ t → (∀ j, f j (u t) ≤ c) → ∀ k, f k (u t) = c → d k (u t) < 0)
    (h0 : ∀ k, f k (u t₀) ≤ c) {t : ℝ} (ht : t₀ ≤ t) (k : κ) : f k (u t) ≤ c :=
  le_barrier (g := fun k τ => f k (u τ)) (a := fun _ => c) (a' := fun _ => 0) hu
    (fun _ _ => hasDerivWithinAt_const _ _ _) h0 hneg ht k

/-- If on a compact set the largest `f k` has negative derivative as long as it is at least `c`,
then a curve in this set cannot stay at or above the level `c` forever. -/
theorem exists_lt_of_faces_neg [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hf : ∀ k, Continuous (f k)) (hd : ∀ k, Continuous (d k)) {c : ℝ}
    (hneg : ∀ s ∈ K, ∀ k, c ≤ f k s → (∀ j, f j s ≤ f k s) → d k s < 0)
    (huK : ∀ t, t₀ ≤ t → u t ∈ K)
    (hu : ∀ k t, t₀ ≤ t → HasDerivWithinAt (fun τ => f k (u τ)) (d k (u t)) (Ici t₀) t) :
    ∃ t, t₀ ≤ t ∧ ∀ k, f k (u t) < c := by
  by_contra! hall
  -- the largest `f k` decreases at a uniform rate
  have hrate : ∀ k, ∃ η, 0 < η ∧
      ∀ s ∈ K, c ≤ f k s → (∀ j, f j s ≤ f k s) → d k s ≤ -η := by
    intro k
    have hC : IsCompact (K ∩ ({s | c ≤ f k s} ∩ ⋂ j, {s | f j s ≤ f k s})) :=
      hK.inter_right ((isClosed_le continuous_const (hf k)).inter
        (isClosed_iInter fun j => isClosed_le (hf j) (hf k)))
    rcases (K ∩ ({s | c ≤ f k s} ∩ ⋂ j, {s | f j s ≤ f k s})).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun s hs h1 h2 => absurd (he ▸ ⟨hs, h1, mem_iInter.2 h2⟩ : s ∈ (∅ : Set X))
        (notMem_empty s)⟩
    · obtain ⟨m, ⟨hmK, hm1, hm2⟩, hmax⟩ := hC.exists_isMaxOn hne (hd k).continuousOn
      refine ⟨-d k m, neg_pos.2 (hneg m hmK k hm1 (mem_iInter.1 hm2)), fun s hs h1 h2 => ?_⟩
      rw [neg_neg]
      exact hmax ⟨hs, h1, mem_iInter.2 h2⟩
  choose η hη hrate using hrate
  obtain ⟨k₀, -⟩ := hall t₀ le_rfl
  have hne : (Finset.univ : Finset κ).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ η hne
  obtain ⟨M, -, hM⟩ := Finset.exists_max_image Finset.univ (fun k => f k (u t₀)) hne
  have hbar : ∀ t, t₀ ≤ t → ∀ k, f k (u t) ≤ f M (u t₀) - η m / 2 * (t - t₀) := by
    intro t ht k
    refine le_barrier (g := fun k τ => f k (u τ)) (a := fun τ => f M (u t₀) - η m / 2 * (τ - t₀))
      (a' := fun _ => -(η m / 2)) hu (fun τ _ => ?_) (fun k => ?_) (fun τ hτ hle k hk => ?_) ht k
    · exact ((((hasDerivWithinAt_id τ _).sub_const t₀).const_mul (η m / 2)).const_sub _).congr_deriv
        (by ring)
    · simpa using hM k (Finset.mem_univ k)
    · obtain ⟨j, hj⟩ := hall τ hτ
      have h1 := hrate k (u τ) (huK τ hτ) (hj.trans ((hle j).trans hk.ge))
        fun j => (hle j).trans hk.ge
      have h2 := hm k (Finset.mem_univ k)
      have h3 := hη m
      change d k (u τ) < _
      linarith
  have h1 : Tendsto (fun t => f M (u t₀) - η m / 2 * (t - t₀)) atTop atBot := by
    have : Tendsto (fun t => f M (u t₀) + -(η m / 2) * (t - t₀)) atTop atBot :=
      tendsto_atBot_add_const_left _ _
        ((tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop_of_neg
          (by linarith [hη m]))
    exact this.congr fun t => by ring
  obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop t₀).and (h1.eventually (eventually_lt_atBot c))).exists
  obtain ⟨j, hj⟩ := hall t ht
  linarith [hbar t ht j]

end SIRS
