import SIRS.Global.Main

/-!
Reviewer's own version of the conjecture. The statement `own_conjecture` uses Mathlib basics only:
no definition of the repository, no `Matrix.IsIrreducible`, no `spectralRadius`, no `HasDerivWithinAt`.

* three separate families `x y z : ℝ → Fin n → ℝ`
* irreducible: no nonempty proper set `S` of cities without a link from outside
* `R0 > 1`: some complex root of `det (k • 1 - diag(γ)⁻¹ W)` has modulus above one
* solution: continuous for `t ≥ 0`, differential equations for `t > 0` only
* convergence with `ε` and `T`
-/

open Set Filter Topology

namespace Own

/-- Classical irreducibility gives Mathlib's, once every city can be infected by somebody. -/
theorem irreducible_of_classical {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hirr : ∀ S : Set (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j)
    (hrow : ∀ i, ∃ j, 0 < W i j) : W.IsIrreducible := by
  refine ⟨hW, ?_⟩
  let _ := Matrix.toQuiver W
  intro i j
  -- everything reachable from `i` by at least one step
  let S : Set (Fin n) := {k | ∃ p : Quiver.Path i k, 0 < p.length}
  have hS : S = univ := by
    by_contra hne
    obtain ⟨k, hk⟩ := hrow i
    have hkS : k ∈ S := ⟨Quiver.Hom.toPath (⟨hk⟩ : i ⟶ k), by simp⟩
    obtain ⟨a, ⟨p, hp⟩, b, hb, hab⟩ := hirr S ⟨k, hkS⟩ hne
    exact hb ⟨p.cons (⟨hab⟩ : a ⟶ b), by simp⟩
  exact (hS ▸ mem_univ j : j ∈ S)

/-- `R0 > 1` and classical irreducibility exclude a zero row. -/
theorem row_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {γ : Fin n → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hirr : ∀ S : Set (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j)
    {k : ℂ} (hk : 1 < ‖k‖)
    (hdet : (k • (1 : Matrix (Fin n) (Fin n) ℂ)
      - Matrix.of fun i j => ((W i j / γ i : ℝ) : ℂ)).det = 0) (i : Fin n) :
    ∃ j, 0 < W i j := by
  by_contra! h
  have h0 : ∀ j, W i j = 0 := fun j => le_antisymm (h j) (hW i j)
  by_cases hu : ({i} : Set (Fin n)) = univ
  · -- a single city with `W = 0`
    have hall : ∀ a, a = i := fun a => (hu ▸ mem_univ a : a ∈ ({i} : Set (Fin n)))
    have hz : (Matrix.of fun i j => ((W i j / γ i : ℝ) : ℂ)) = 0 := by
      ext a b
      rw [hall a]
      simp [h0]
    rw [hz, sub_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
    have : k = 0 := eq_zero_of_pow_eq_zero hdet
    rw [this, norm_zero] at hk
    linarith
  · obtain ⟨a, ha, b, -, hab⟩ := hirr {i} (singleton_nonempty i) hu
    rw [mem_singleton_iff.1 ha, h0] at hab
    exact lt_irrefl _ hab

theorem own_conjecture (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (γ δ : Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hirr : ∀ S : Set (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR0 : ∃ k : ℂ, 1 < ‖k‖ ∧ (k • (1 : Matrix (Fin n) (Fin n) ℂ)
      - Matrix.of fun i j => ((W i j / γ i : ℝ) : ℂ)).det = 0) :
    ∃ xe ye ze : Fin n → ℝ,
      -- an endemic equilibrium
      ((∀ i, 0 ≤ xe i ∧ 0 ≤ ye i ∧ 0 ≤ ze i ∧ xe i + ye i + ze i = 1) ∧ (∃ i, ye i ≠ 0) ∧
        ∀ i, xe i * ∑ j, W i j * ye j - γ i * ye i = 0 ∧ γ i * ye i - δ i * ze i = 0) ∧
      -- the only one
      (∀ x y z : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + y i + z i = 1) →
        (∃ i, y i ≠ 0) →
        (∀ i, x i * ∑ j, W i j * y j - γ i * y i = 0 ∧ γ i * y i - δ i * z i = 0) →
        x = xe ∧ y = ye ∧ z = ze) ∧
      -- all solutions with `y ≠ 0` at time `0` converge to it
      ∀ x y z : ℝ → Fin n → ℝ,
        (∀ i, 0 ≤ x 0 i ∧ 0 ≤ y 0 i ∧ 0 ≤ z 0 i) → (∃ i, y 0 i ≠ 0) →
        (∀ t, 0 ≤ t → ∀ i, x t i + y t i + z t i = 1) →
        (∀ i, ContinuousOn (fun t => y t i) (Ici 0)) →
        (∀ i, ContinuousOn (fun t => z t i) (Ici 0)) →
        (∀ t, 0 < t → ∀ i,
          HasDerivAt (fun s => y s i) (x t i * ∑ j, W i j * y t j - γ i * y t i) t) →
        (∀ t, 0 < t → ∀ i, HasDerivAt (fun s => z s i) (γ i * y t i - δ i * z t i) t) →
        ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i,
          |x t i - xe i| < ε ∧ |y t i - ye i| < ε ∧ |z t i - ze i| < ε := by
  obtain ⟨k, hk, hdet⟩ := hR0
  let P : SIRS.Params (Fin n) := ⟨W, γ, δ⟩
  have hP : P.Valid := ⟨irreducible_of_classical hW hirr (row_pos hW hirr hk hdet), hγ, hδ⟩
  have hR : 1 < P.R0 := by
    have hM : (Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map (algebraMap ℝ ℂ)
        = Matrix.of fun i j => ((W i j / γ i : ℝ) : ℂ) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.diagonal_mul, Matrix.of_apply, P]
      rw [div_eq_inv_mul]
      rfl
    have hmem : k ∈ spectrum ℂ ((Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map
        (algebraMap ℝ ℂ)) := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hM,
        Algebra.algebraMap_eq_smul_one]
      exact hdet
    have h1 : ‖k‖ₑ ≤ P.R0 := by
      rw [SIRS.Params.R0, spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun (k : ℂ) _ => ‖k‖ₑ) k hmem
    refine lt_of_lt_of_le ?_ h1
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hk
  obtain ⟨e, he, huniq, hconv⟩ := SIRS.globalStabilityConjecture n P hP hR
  refine ⟨e.x, e.y, e.z, ⟨fun i => ⟨he.admissible.x_nonneg i, he.admissible.y_nonneg i,
    he.admissible.z_nonneg i, e.x_add_y_add_z i⟩, Function.ne_iff.1 he.y_ne_zero,
    fun i => ⟨he.dy_eq_zero i, he.dz_eq_zero i⟩⟩, ?_, ?_⟩
  · intro x y z hadm hy hst
    have hx : ∀ i, SIRS.State.x (y, z) i = x i := fun i => by
      have := (hadm i).2.2.2
      change 1 - y i - z i = x i
      linarith
    have h : (y, z) = e := huniq (y, z)
      ⟨⟨fun i => (hx i).symm ▸ (hadm i).1, fun i => (hadm i).2.1, fun i => (hadm i).2.2.1⟩,
        Function.ne_iff.2 hy, Prod.ext
          (funext fun i => by
            change SIRS.State.x (y, z) i * ∑ j, W i j * y j - γ i * y i = 0
            rw [hx i]; exact (hst i).1)
          (funext fun i => (hst i).2)⟩
    subst h
    exact ⟨(funext hx).symm, rfl, rfl⟩
  · intro x y z hadm hy hsum hcy hcz hdy hdz ε hε
    let u : ℝ → SIRS.State (Fin n) := fun t => (y t, z t)
    have hx : ∀ t, 0 ≤ t → ∀ i, (u t).x i = x t i := fun t ht i => by
      have := hsum t ht i
      change 1 - y t i - z t i = x t i
      linarith
    have hcont : ContinuousOn u (Ici 0) :=
      (continuousOn_pi.2 hcy).prodMk (continuousOn_pi.2 hcz)
    have hder : ∀ t, 0 < t → HasDerivAt u (P.field (u t)) t := fun t ht => by
      refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_pi.2 fun i => hdz t ht i)
      have := hdy t ht i
      rw [← hx t ht.le i] at this
      exact this
    have hu : P.IsSolution u := by
      intro t ht
      rcases ht.eq_or_lt with rfl | ht
      · -- the one-sided derivative at time `0` comes from continuity
        refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
          (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
          ((hcont 0 self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
        have h1 : Tendsto (fun s => P.field (u s)) (𝓝[>] 0) (𝓝 (P.field (u 0))) :=
          (P.contDiff_field.continuous.tendsto _).comp
            ((hcont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
        exact h1.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs using (hder s hs).deriv.symm)
      · exact (hder t ht).hasDerivWithinAt
    have hlim := hconv u hu
      ⟨fun i => (hx 0 le_rfl i).symm ▸ (hadm i).1, fun i => (hadm i).2.1, fun i => (hadm i).2.2⟩
      (Function.ne_iff.2 hy)
    have ev : ∀ᶠ t in atTop, ∀ i,
        |x t i - e.x i| < ε ∧ |y t i - e.y i| < ε ∧ |z t i - e.z i| < ε := by
      refine eventually_all.2 fun i => ?_
      have h1 := (((SIRS.State.continuous_x i).tendsto e).comp hlim).eventually
        (Metric.ball_mem_nhds _ hε)
      have h2 := (((SIRS.State.continuous_y i).tendsto e).comp hlim).eventually
        (Metric.ball_mem_nhds _ hε)
      have h3 := (((SIRS.State.continuous_z i).tendsto e).comp hlim).eventually
        (Metric.ball_mem_nhds _ hε)
      filter_upwards [h1, h2, h3, eventually_ge_atTop 0] with t h1 h2 h3 ht
      have h1' : |(u t).x i - e.x i| < ε := h1
      rw [hx t ht i] at h1'
      exact ⟨h1', h2, h3⟩
    exact eventually_atTop.1 ev

/-- The hypotheses can be satisfied for a single city: `W = 2`, `γ = δ = 1`, so `R0 = 2`. -/
example : (∀ i j : Fin 1, (0 : ℝ) ≤ !![2] i j) ∧
    (∀ S : Set (Fin 1), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, (0 : ℝ) < !![2] i j) ∧
    ∃ k : ℂ, 1 < ‖k‖ ∧ (k • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      - Matrix.of fun i j => (((!![2] : Matrix (Fin 1) (Fin 1) ℝ) i j / 1 : ℝ) : ℂ)).det = 0 := by
  refine ⟨fun i j => by fin_cases i; fin_cases j; norm_num, fun S ⟨a, ha⟩ hne => ?_,
    2, by norm_num, by simp⟩
  exact absurd (eq_univ_of_forall fun b => Subsingleton.elim a b ▸ ha) hne

/-- And for the one-way ring of three cities with slow loss of immunity, `R0 = 2`. -/
example : (∀ i j : Fin 3, (0 : ℝ) ≤ !![0, 2, 0; 0, 0, 4; 6, 0, 0] i j) ∧
    (∀ S : Set (Fin 3), S.Nonempty → S ≠ univ →
      ∃ i ∈ S, ∃ j ∉ S, (0 : ℝ) < !![0, 2, 0; 0, 0, 4; 6, 0, 0] i j) ∧
    ∃ k : ℂ, 1 < ‖k‖ ∧ (k • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.of fun i j =>
      (((!![0, 2, 0; 0, 0, 4; 6, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) i j
        / (![1, 2, 3] : Fin 3 → ℝ) i : ℝ) : ℂ)).det = 0 := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num, fun S ⟨a, ha⟩ hne => ?_,
    2, by norm_num, by rw [Matrix.det_fin_three]; simp; norm_num⟩
  by_contra! h
  have step : ∀ i j : Fin 3, i ∈ S → (0 : ℝ) < !![0, 2, 0; 0, 0, 4; 6, 0, 0] i j → j ∈ S :=
    fun i j hi hij => by
      by_contra hj
      exact absurd hij (not_lt.2 (h i hi j hj))
  have s0 : (0 : Fin 3) ∈ S → (1 : Fin 3) ∈ S := fun h => step 0 1 h (by norm_num)
  have s1 : (1 : Fin 3) ∈ S → (2 : Fin 3) ∈ S := fun h => step 1 2 h (by simp)
  have s2 : (2 : Fin 3) ∈ S → (0 : Fin 3) ∈ S := fun h => step 2 0 h (by simp)
  refine hne (eq_univ_of_forall fun b => ?_)
  fin_cases a <;> fin_cases b <;> simp_all

end Own

#print axioms Own.own_conjecture
#print axioms SIRS.globalStabilityConjecture

/-- No city: `R0 = 0`, so the case `n = 0` of the conjecture says nothing (and claims nothing). -/
example (P : SIRS.Params (Fin 0)) : ¬ 1 < P.R0 := by
  have h : ((Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map (algebraMap ℝ ℂ)) = 0 :=
    Subsingleton.elim _ _
  rw [SIRS.Params.R0, h]
  simp
