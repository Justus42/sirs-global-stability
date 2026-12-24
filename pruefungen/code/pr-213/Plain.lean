module

public import SIRS.TwoVariants.Main

/-! Reader's restatement of parts of `threeCityTheorem` in plain formulas, without the author's
definitions in the statements. Every theorem here is derived from `threeCityTheorem`. -/

open Set Filter Topology

namespace Reader

/-- The twelve equations, written out; `x` is `1 - u - v - p - q`. -/
structure Sol (u v p q : ℝ → Fin 3 → ℝ) : Prop where
  u0 : ∀ t ≥ 0, HasDerivWithinAt (fun s => u s 0) ((1 - u t 0 - v t 0 - p t 0 - q t 0) * (3 * u t 0 + u t 1 + u t 2) - u t 0) (Ici 0) t
  u1 : ∀ t ≥ 0, HasDerivWithinAt (fun s => u s 1) ((1 - u t 1 - v t 1 - p t 1 - q t 1) * (2 * u t 1 + 4 * u t 2) - u t 1) (Ici 0) t
  u2 : ∀ t ≥ 0, HasDerivWithinAt (fun s => u s 2) ((1 - u t 2 - v t 2 - p t 2 - q t 2) * (3 * u t 0 + u t 2) - u t 2) (Ici 0) t
  v0 : ∀ t ≥ 0, HasDerivWithinAt (fun s => v s 0) ((1 - u t 0 - v t 0 - p t 0 - q t 0) * (2 * v t 0 + 6 * v t 1) - v t 0) (Ici 0) t
  v1 : ∀ t ≥ 0, HasDerivWithinAt (fun s => v s 1) ((1 - u t 1 - v t 1 - p t 1 - q t 1) * (5 * v t 1 + 2 * v t 2) - v t 1) (Ici 0) t
  v2 : ∀ t ≥ 0, HasDerivWithinAt (fun s => v s 2) ((1 - u t 2 - v t 2 - p t 2 - q t 2) * v t 0 - v t 2) (Ici 0) t
  p' : ∀ i, ∀ t ≥ 0, HasDerivWithinAt (fun s => p s i) (u t i - p t i / 100) (Ici 0) t
  q' : ∀ i, ∀ t ≥ 0, HasDerivWithinAt (fun s => q s i) (v t i - q t i / 100) (Ici 0) t

/-- All five fractions are nonnegative. -/
def Adm (u v p q : Fin 3 → ℝ) : Prop :=
  ∀ i, 0 ≤ 1 - u i - v i - p i - q i ∧ 0 ≤ u i ∧ 0 ≤ v i ∧ 0 ≤ p i ∧ 0 ≤ q i

/-- All twelve numbers differ by less than `ε`. -/
def Near (ε : ℝ) (u v p q u' v' p' q' : Fin 3 → ℝ) : Prop :=
  ∀ i, |u i - u' i| < ε ∧ |v i - v' i| < ε ∧ |p i - p' i| < ε ∧ |q i - q' i| < ε

theorem near_iff {ε : ℝ} (hε : 0 < ε) (s e : SIRS.TwoVariants.State (Fin 3)) :
    dist s e < ε ↔ Near ε s.1 s.2.1 s.2.2.1 s.2.2.2 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  simp only [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, Real.dist_eq, Near]
  exact ⟨fun h i => ⟨h.1 i, h.2.1 i, h.2.2.1 i, h.2.2.2 i⟩,
    fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2⟩⟩

theorem sol_of {z : ℝ → SIRS.TwoVariants.State (Fin 3)}
    (h : SIRS.Solves SIRS.TwoVariants.threeCities.field z) :
    Sol (fun t => (z t).1) (fun t => (z t).2.1) (fun t => (z t).2.2.1) (fun t => (z t).2.2.2) := by
  have hu := fun i t (ht : t ≥ 0) => SIRS.TwoVariants.State.hasDerivWithinAt_u (h t ht) i
  have hv := fun i t (ht : t ≥ 0) => SIRS.TwoVariants.State.hasDerivWithinAt_v (h t ht) i
  have hp := fun i t (ht : t ≥ 0) => SIRS.TwoVariants.State.hasDerivWithinAt_p (h t ht) i
  have hq := fun i t (ht : t ≥ 0) => SIRS.TwoVariants.State.hasDerivWithinAt_q (h t ht) i
  constructor
  · exact fun t ht => (hu 0 t ht).congr_deriv (by simp [SIRS.TwoVariants.State.u, SIRS.TwoVariants.State.v, SIRS.TwoVariants.State.p, SIRS.TwoVariants.State.q, SIRS.TwoVariants.State.x, SIRS.TwoVariants.Params.field, SIRS.TwoVariants.Params.du, SIRS.TwoVariants.threeCities, Fin.sum_univ_three])
  · exact fun t ht => (hu 1 t ht).congr_deriv (by simp [SIRS.TwoVariants.State.u, SIRS.TwoVariants.State.v, SIRS.TwoVariants.State.p, SIRS.TwoVariants.State.q, SIRS.TwoVariants.State.x, SIRS.TwoVariants.Params.field, SIRS.TwoVariants.Params.du, SIRS.TwoVariants.threeCities, Fin.sum_univ_three])
  · exact fun t ht => (hu 2 t ht).congr_deriv (by simp [SIRS.TwoVariants.State.u, SIRS.TwoVariants.State.v, SIRS.TwoVariants.State.p, SIRS.TwoVariants.State.q, SIRS.TwoVariants.State.x, SIRS.TwoVariants.Params.field, SIRS.TwoVariants.Params.du, SIRS.TwoVariants.threeCities, Fin.sum_univ_three])
  · exact fun t ht => (hv 0 t ht).congr_deriv (by simp [SIRS.TwoVariants.State.u, SIRS.TwoVariants.State.v, SIRS.TwoVariants.State.p, SIRS.TwoVariants.State.q, SIRS.TwoVariants.State.x, SIRS.TwoVariants.Params.field, SIRS.TwoVariants.Params.dv, SIRS.TwoVariants.threeCities, Fin.sum_univ_three])
  · exact fun t ht => (hv 1 t ht).congr_deriv (by simp [SIRS.TwoVariants.State.u, SIRS.TwoVariants.State.v, SIRS.TwoVariants.State.p, SIRS.TwoVariants.State.q, SIRS.TwoVariants.State.x, SIRS.TwoVariants.Params.field, SIRS.TwoVariants.Params.dv, SIRS.TwoVariants.threeCities, Fin.sum_univ_three])
  · exact fun t ht => (hv 2 t ht).congr_deriv (by simp [SIRS.TwoVariants.State.u, SIRS.TwoVariants.State.v, SIRS.TwoVariants.State.p, SIRS.TwoVariants.State.q, SIRS.TwoVariants.State.x, SIRS.TwoVariants.Params.field, SIRS.TwoVariants.Params.dv, SIRS.TwoVariants.threeCities, Fin.sum_univ_three])
  · exact fun i t ht => (hp i t ht).congr_deriv (by
      change 1 * (z t).1 i - 1 / 100 * (z t).2.2.1 i = _; ring)
  · exact fun i t ht => (hq i t ht).congr_deriv (by
      change 1 * (z t).2.1 i - 1 / 100 * (z t).2.2.2 i = _; ring)

/-- Part 2, instability, in plain formulas. -/
theorem unstable : ∃ ε > 0, ∀ η > 0, ∃ u v p q : ℝ → Fin 3 → ℝ, Sol u v p q ∧
    Adm (u 0) (v 0) (p 0) (q 0) ∧
    Near η (u 0) (v 0) (p 0) (q 0) ![4/1212, 6/1212, 6/1212] ![6/1212, 4/1212, 2/1212]
      ![400/1212, 600/1212, 600/1212] ![600/1212, 400/1212, 200/1212] ∧
    ∃ t ≥ 0, ¬ Near ε (u t) (v t) (p t) (q t) ![4/1212, 6/1212, 6/1212] ![6/1212, 4/1212, 2/1212]
      ![400/1212, 600/1212, 600/1212] ![600/1212, 400/1212, 200/1212] := by
  have h := SIRS.TwoVariants.threeCityTheorem.2.1.2.2
  unfold SIRS.StableIn at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun η hη => ?_⟩
  obtain ⟨z, hz, h0, hd, t, ht, hfar⟩ := h η hη
  exact ⟨_, _, _, _, sol_of hz, h0, (near_iff hη _ _).1 hd, t, ht,
    fun hn => absurd ((near_iff hε _ _).2 hn) (not_lt.2 hfar)⟩

/-- Part 2, the only equilibrium with both variants, for nine numbers `u`, `v`, `x`. -/
theorem only {u v p q : Fin 3 → ℝ} (ha : Adm u v p q) (hu : ∃ i, u i ≠ 0) (hv : ∃ i, v i ≠ 0)
    (h : SIRS.TwoVariants.threeCities.field (u, v, p, q) = 0) :
    u = ![4/1212, 6/1212, 6/1212] ∧ v = ![6/1212, 4/1212, 2/1212] := by
  have := SIRS.TwoVariants.threeCityTheorem.2.1.2.1 (u, v, p, q)
    ⟨ha, fun h' => hu.elim fun i hi => hi (congrFun h' i), fun h' => hv.elim fun i hi => hi (congrFun h' i), h⟩
  exact ⟨congrArg Prod.fst this, congrArg (fun s => s.2.1) this⟩

/-- Parts 3 and 4 together, in plain words: there is a state without variant 2 which attracts all
starts with variant 1 only, and to which no solution with variant 2 converges. -/
theorem invaded : ∃ e : SIRS.TwoVariants.State (Fin 3), e.2.1 = 0 ∧ e.1 ≠ 0 ∧
    (∀ z, SIRS.Solves SIRS.TwoVariants.threeCities.field z → Adm (z 0).1 (z 0).2.1 (z 0).2.2.1 (z 0).2.2.2 →
      (z 0).1 ≠ 0 → (z 0).2.1 = 0 → Tendsto z atTop (𝓝 e)) ∧
    ∀ z, SIRS.Solves SIRS.TwoVariants.threeCities.field z → Adm (z 0).1 (z 0).2.1 (z 0).2.2.1 (z 0).2.2.2 →
      (z 0).2.1 ≠ 0 → ¬ Tendsto z atTop (𝓝 e) := by
  obtain ⟨e₁, -, h1, -, ⟨h2, -⟩, -⟩ := SIRS.TwoVariants.threeCityTheorem.2.2
  refine ⟨e₁, h1.equilibrium.v_eq_zero, h1.equilibrium.u_ne_zero, h1.tendsto, fun z hz h0 hv hlim => ?_⟩
  obtain ⟨ε, hε, h3⟩ := SIRS.TwoVariants.leaves₁ h2
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
  obtain ⟨t, ht, h4⟩ := h3 z hz h0 hv (max T 0) (le_max_right _ _)
  exact absurd (hT t ((le_max_left _ _).trans ht)) (not_lt.2 h4)

end Reader

/-- The theorem has exactly the type `ThreeCityStatement`, no further assumptions. -/
example : SIRS.TwoVariants.ThreeCityStatement := SIRS.TwoVariants.threeCityTheorem

#check @SIRS.TwoVariants.threeCityTheorem
#print axioms SIRS.TwoVariants.threeCityTheorem
#print axioms SIRS.TwoVariants.leaves₁
#print axioms SIRS.TwoVariants.leaves₂
#print axioms SIRS.TwoVariants.Params.Invades₂.not_stable
#print axioms Reader.unstable
#print axioms Reader.only
#print axioms Reader.invaded
