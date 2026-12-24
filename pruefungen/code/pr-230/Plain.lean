module

public import SIRS.TwoVariants.Persistence

public section
open Set Filter Topology
namespace PrueferPR230

/-- The usual criterion for `n` cities, without any definition of the author except in the proof.
`W`, `M`: infection rates. `(u₁, p₁)`: equilibrium with variant 1 only, `(v₂, q₂)`: with variant 2
only. The five fractions are separate functions with sum `1`. -/
theorem criterion {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ) (γ₁ γ₂ δ₁ δ₂ : Fin n → ℝ)
    (hW : W.IsIrreducible) (hM : M.IsIrreducible)
    (hγ₁ : ∀ i, 0 < γ₁ i) (hγ₂ : ∀ i, 0 < γ₂ i) (hδ₁ : ∀ i, 0 < δ₁ i) (hδ₂ : ∀ i, 0 < δ₂ i)
    (hR₁ : 1 < spectralRadius ℂ
      ((Matrix.diagonal (fun i => (γ₁ i)⁻¹) * W).map (algebraMap ℝ ℂ)))
    (hR₂ : 1 < spectralRadius ℂ
      ((Matrix.diagonal (fun i => (γ₂ i)⁻¹) * M).map (algebraMap ℝ ℂ)))
    (u₁ p₁ v₂ q₂ : Fin n → ℝ)
    (h₁ : ∀ i, 0 ≤ u₁ i ∧ 0 ≤ p₁ i ∧ 0 ≤ 1 - u₁ i - p₁ i ∧
      (1 - u₁ i - p₁ i) * ∑ j, W i j * u₁ j = γ₁ i * u₁ i ∧ γ₁ i * u₁ i = δ₁ i * p₁ i)
    (h₁' : ∃ i, 0 < u₁ i)
    (h₂ : ∀ i, 0 ≤ v₂ i ∧ 0 ≤ q₂ i ∧ 0 ≤ 1 - v₂ i - q₂ i ∧
      (1 - v₂ i - q₂ i) * ∑ j, M i j * v₂ j = γ₂ i * v₂ i ∧ γ₂ i * v₂ i = δ₂ i * q₂ i)
    (h₂' : ∃ i, 0 < v₂ i)
    (hI₂ : 1 < spectralRadius ℂ ((Matrix.diagonal (fun i => (γ₂ i)⁻¹) *
      Matrix.of fun i j => (1 - u₁ i - p₁ i) * M i j).map (algebraMap ℝ ℂ)))
    (hI₁ : 1 < spectralRadius ℂ ((Matrix.diagonal (fun i => (γ₁ i)⁻¹) *
      Matrix.of fun i j => (1 - v₂ i - q₂ i) * W i j).map (algebraMap ℝ ℂ))) :
    ∃ η : ℝ, 0 < η ∧ ∀ x u v p q : ℝ → Fin n → ℝ,
      (∀ t : ℝ, 0 ≤ t → ∀ i, x t i + u t i + v t i + p t i + q t i = 1) →
      (∀ t : ℝ, 0 ≤ t → ∀ i,
        HasDerivWithinAt (fun τ => u τ i) (x t i * ∑ j, W i j * u t j - γ₁ i * u t i) (Ici 0) t ∧
        HasDerivWithinAt (fun τ => v τ i) (x t i * ∑ j, M i j * v t j - γ₂ i * v t i) (Ici 0) t ∧
        HasDerivWithinAt (fun τ => p τ i) (γ₁ i * u t i - δ₁ i * p t i) (Ici 0) t ∧
        HasDerivWithinAt (fun τ => q τ i) (γ₂ i * v t i - δ₂ i * q t i) (Ici 0) t) →
      (∀ i, 0 ≤ x 0 i ∧ 0 ≤ u 0 i ∧ 0 ≤ v 0 i ∧ 0 ≤ p 0 i ∧ 0 ≤ q 0 i) →
      (∃ i, 0 < u 0 i) → (∃ i, 0 < v 0 i) →
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ i,
        η ≤ x t i ∧ η ≤ u t i ∧ η ≤ v t i ∧ η ≤ p t i ∧ η ≤ q t i := by
  let P : SIRS.TwoVariants.Params (Fin n) := ⟨W, M, γ₁, γ₂, δ₁, δ₂⟩
  obtain ⟨-, e₁, e₂, s₁, s₂, a, b, c⟩ := SIRS.TwoVariants.persistenceTheorem n P
    ⟨hW, hγ₁, hδ₁⟩ ⟨hM, hγ₂, hδ₂⟩ hR₁ hR₂
  have k₁ : (u₁, (0 : Fin n → ℝ), p₁, (0 : Fin n → ℝ)) = e₁ := s₁.unique _
    { admissible := fun i => by
        obtain ⟨h1, h2, h3, -⟩ := h₁ i
        refine ⟨?_, h1, le_rfl, h2, le_rfl⟩
        change 0 ≤ 1 - u₁ i - 0 - p₁ i - 0
        linarith
      u_ne_zero := fun h => by
        obtain ⟨i, hi⟩ := h₁'
        exact hi.ne' (congrFun h i)
      v_eq_zero := rfl
      stationary := by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
          (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
        · change (1 - u₁ i - 0 - p₁ i - 0) * ∑ j, W i j * u₁ j - γ₁ i * u₁ i = 0
          rw [sub_zero, sub_zero]; linarith [(h₁ i).2.2.2.1]
        · change (1 - u₁ i - 0 - p₁ i - 0) * ∑ j, M i j * 0 - γ₂ i * 0 = 0
          simp
        · change γ₁ i * u₁ i - δ₁ i * p₁ i = 0
          linarith [(h₁ i).2.2.2.2]
        · change γ₂ i * 0 - δ₂ i * 0 = 0
          simp }
  have k₂ : ((0 : Fin n → ℝ), v₂, (0 : Fin n → ℝ), q₂) = e₂ := s₂.unique _
    { admissible := fun i => by
        obtain ⟨h1, h2, h3, -⟩ := h₂ i
        refine ⟨?_, le_rfl, h1, le_rfl, h2⟩
        change 0 ≤ 1 - 0 - v₂ i - 0 - q₂ i
        linarith
      u_eq_zero := rfl
      v_ne_zero := fun h => by
        obtain ⟨i, hi⟩ := h₂'
        exact hi.ne' (congrFun h i)
      stationary := by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
          (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
        · change (1 - 0 - v₂ i - 0 - q₂ i) * ∑ j, W i j * 0 - γ₁ i * 0 = 0
          simp
        · change (1 - 0 - v₂ i - 0 - q₂ i) * ∑ j, M i j * v₂ j - γ₂ i * v₂ i = 0
          rw [sub_zero, sub_zero]; linarith [(h₂ i).2.2.2.1]
        · change γ₁ i * 0 - δ₁ i * 0 = 0
          simp
        · change γ₂ i * v₂ i - δ₂ i * q₂ i = 0
          linarith [(h₂ i).2.2.2.2] }
  subst k₁ k₂
  have x₁ : ∀ i, SIRS.TwoVariants.State.x (u₁, (0 : Fin n → ℝ), p₁, (0 : Fin n → ℝ)) i
      = 1 - u₁ i - p₁ i := fun i => by
    change 1 - u₁ i - 0 - p₁ i - 0 = _
    ring
  have x₂ : ∀ i, SIRS.TwoVariants.State.x ((0 : Fin n → ℝ), v₂, (0 : Fin n → ℝ), q₂) i
      = 1 - v₂ i - q₂ i := fun i => by
    change 1 - 0 - v₂ i - 0 - q₂ i = _
    ring
  have i₂ := a (by
    simp only [SIRS.TwoVariants.Params.invasionNumber₂, x₁]
    exact hI₂)
  have i₁ := b (by
    simp only [SIRS.TwoVariants.Params.invasionNumber₁, x₂]
    exact hI₁)
  obtain ⟨η, hη, h⟩ := c i₂ i₁
  refine ⟨η, hη, fun x u v p q hsum hd h0 hu hv => ?_⟩
  have hx : ∀ t, 0 ≤ t → ∀ i, SIRS.TwoVariants.State.x (u t, v t, p t, q t) i = x t i := fun t ht i => by
    change 1 - u t i - v t i - p t i - q t i = x t i
    linarith [hsum t ht i]
  obtain ⟨T, hT0, hT⟩ := h (fun t => (u t, v t, p t, q t))
    (fun t ht => by
      refine (HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => (hd t ht i).1)
        (HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => (hd t ht i).2.1)
          (HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => (hd t ht i).2.2.1)
            (hasDerivWithinAt_pi.2 fun i => (hd t ht i).2.2.2)))).congr_deriv ?_
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
      · change _ = SIRS.TwoVariants.State.x (u t, v t, p t, q t) i * ∑ j, W i j * u t j - _
        rw [hx t ht]; rfl
      · change _ = SIRS.TwoVariants.State.x (u t, v t, p t, q t) i * ∑ j, M i j * v t j - _
        rw [hx t ht]; rfl)
    (fun i => by
      obtain ⟨h1, h2⟩ := h0 i
      exact ⟨by rw [hx 0 le_rfl]; exact h1, h2⟩)
    (fun h => by obtain ⟨i, hi⟩ := hu; exact hi.ne' (congrFun h i))
    (fun h => by obtain ⟨i, hi⟩ := hv; exact hi.ne' (congrFun h i))
  exact ⟨T, fun t ht i => by
    obtain ⟨h1, h2⟩ := hT t ht i
    exact ⟨by rw [← hx t (hT0.trans ht) i]; exact h1, h2⟩⟩

/-- The example, with all numbers written out. -/
theorem three : ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ → SIRS.TwoVariants.State (Fin 3),
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt s (SIRS.TwoVariants.Params.field
      ⟨!![3, 1, 1; 0, 2, 4; 3, 0, 1], !![2, 6, 0; 0, 5, 2; 1, 0, 0], fun _ => 1, fun _ => 1,
        fun _ => 1 / 100, fun _ => 1 / 100⟩ (s t)) (Ici 0) t) →
    (∀ i, 0 ≤ (s 0).x i ∧ 0 ≤ (s 0).u i ∧ 0 ≤ (s 0).v i ∧ 0 ≤ (s 0).p i ∧ 0 ≤ (s 0).q i) →
    (s 0).u ≠ 0 → (s 0).v ≠ 0 → ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ i,
      η ≤ (s t).x i ∧ η ≤ (s t).u i ∧ η ≤ (s t).v i ∧ η ≤ (s t).p i ∧ η ≤ (s t).q i :=
  SIRS.TwoVariants.threeCityPersistence

end PrueferPR230
#print axioms PrueferPR230.criterion
#print axioms PrueferPR230.three
#print axioms SIRS.TwoVariants.persistenceTheorem
#print axioms SIRS.TwoVariants.threeCityPersistence
#check @SIRS.TwoVariants.persistenceTheorem
#check @SIRS.TwoVariants.threeCityPersistence
