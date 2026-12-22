import SIRS.FastWaning.Example

/-!
Independent restatement of Satz 1 and Satz 2 of pull request 14, for the review.

`satz2_plain`, `satz1_plain` and `existence_plain` mention no definition of the repository: only real
functions, finite sums, absolute values, `HasDerivAt`, `ContinuousOn`. They are derived from the
theorems of the pull request. Choices, each at least as strong as the plain German text:

* solution: `x, y, z` continuous on `[0, ∞)`, two-sided derivative at every `t > 0`, NOTHING about the
  derivative at `t = 0`; admissibility is only asked at `t = 0`;
* irreducible: no nonempty proper set of cities is closed under "is infected by";
  this says nothing for a single city;
* `1 < R0`: `diag(γ)⁻¹ W` has a complex eigenvalue `k` with `1 < ‖k‖`, eigenvector written out;
* convergence: ε and T.
-/

open Set Filter Topology

namespace Review

/-- The plain conclusion: exactly one endemic equilibrium, and every solution converges to it. -/
abbrev PlainConclusion {n : ℕ} (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ) : Prop :=
  ∃ X Y Z : Fin n → ℝ,
    -- it is an endemic equilibrium
    ((∀ i, 0 ≤ X i ∧ 0 ≤ Y i ∧ 0 ≤ Z i ∧ X i + Y i + Z i = 1) ∧ (∃ i, Y i ≠ 0) ∧
      (∀ i, X i * ∑ j, W i j * Y j - γ i * Y i = 0) ∧ (∀ i, γ i * Y i - δ i * Z i = 0)) ∧
    -- it is the only one
    (∀ X' Y' Z' : Fin n → ℝ,
      (∀ i, 0 ≤ X' i ∧ 0 ≤ Y' i ∧ 0 ≤ Z' i ∧ X' i + Y' i + Z' i = 1) → (∃ i, Y' i ≠ 0) →
      (∀ i, X' i * ∑ j, W i j * Y' j - γ i * Y' i = 0) → (∀ i, γ i * Y' i - δ i * Z' i = 0) →
      X' = X ∧ Y' = Y ∧ Z' = Z) ∧
    -- every solution converges to it
    ∀ x y z : Fin n → ℝ → ℝ,
      (∀ i t, 0 ≤ t → x i t + y i t + z i t = 1) →
      (∀ i, 0 ≤ x i 0 ∧ 0 ≤ y i 0 ∧ 0 ≤ z i 0) → (∃ i, y i 0 ≠ 0) →
      (∀ i, ContinuousOn (y i) (Ici 0)) → (∀ i, ContinuousOn (z i) (Ici 0)) →
      (∀ i t, 0 < t → HasDerivAt (y i) (x i t * ∑ j, W i j * y j t - γ i * y i t) t) →
      (∀ i t, 0 < t → HasDerivAt (z i) (γ i * y i t - δ i * z i t) t) →
      ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T, ∀ i,
        |x i t - X i| < ε ∧ |y i t - Y i| < ε ∧ |z i t - Z i| < ε

/-- No nonempty proper set of cities is closed. -/
abbrev PlainIrreducible {n : ℕ} (W : Fin n → Fin n → ℝ) : Prop :=
  ∀ S : Set (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j

/-- `diag(γ)⁻¹ W` has an eigenvalue of absolute value above `1`. -/
abbrev PlainR0 {n : ℕ} (W : Fin n → Fin n → ℝ) (γ : Fin n → ℝ) : Prop :=
  ∃ (k : ℂ) (v : Fin n → ℂ), 1 < ‖k‖ ∧ (∃ i, v i ≠ 0) ∧
    ∀ i, ∑ j, ((W i j / γ i : ℝ) : ℂ) * v j = k * v i

variable {n : ℕ} {W : Fin n → Fin n → ℝ} {γ δ : Fin n → ℝ}

def pack (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ) : SIRS.Params (Fin n) := ⟨Matrix.of W, γ, δ⟩

theorem matrix_apply (k : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) k -
      (Matrix.diagonal (fun i => (γ i)⁻¹) * Matrix.of W).map (algebraMap ℝ ℂ)).mulVec v) i
      = k * v i - ∑ j, ((W i j / γ i : ℝ) : ℂ) * v j := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, div_eq_inv_mul]

/-- The `R0` of the repository exceeds `1` exactly if the plain condition holds. -/
theorem plainR0_iff : PlainR0 W γ ↔ 1 < (pack W γ δ).R0 := by
  rw [SIRS.Params.R0, spectralRadius_eq_of_unital]
  simp only [lt_iSup_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  have hn : ∀ k : ℂ, (1 : ENNReal) < ‖k‖ₑ ↔ 1 < ‖k‖ := fun k => by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h => h.1, fun h => ⟨h, one_pos.trans h⟩⟩
  constructor
  · rintro ⟨k, v, hk, ⟨i, hi⟩, hv⟩
    refine ⟨k, ⟨v, fun h => hi (congrFun h i), funext fun i => ?_⟩, (hn k).2 hk⟩
    exact (matrix_apply k v i).trans (sub_eq_zero.2 (hv i).symm)
  · rintro ⟨k, ⟨v, hv0, hv⟩, hk⟩
    refine ⟨k, v, (hn k).1 hk, ?_, fun i => ?_⟩
    · by_contra! h
      exact hv0 (funext h)
    · have := (matrix_apply (W := W) (γ := γ) k v i).symm.trans (congrFun hv i)
      exact (sub_eq_zero.1 this).symm

/-- The plain hypotheses give `Valid`. For one city `0 < W` comes from `1 < R0`. -/
theorem valid (hW : ∀ i j, 0 ≤ W i j) (hirr : PlainIrreducible W) (hγ : ∀ i, 0 < γ i)
    (hδ : ∀ i, 0 < δ i) (hR : PlainR0 W γ) : (pack W γ δ).Valid := by
  refine ⟨⟨hW, ?_⟩, hγ, hδ⟩
  let _ := Matrix.toQuiver (Matrix.of W)
  intro i j
  let S : Set (Fin n) := {j | ∃ p : Quiver.Path i j, 0 < p.length}
  change j ∈ S
  have hclosed : ∀ a ∈ S, ∀ b, 0 < W a b → b ∈ S := fun a ⟨p, _⟩ b h =>
    ⟨p.cons ⟨h⟩, by rw [Quiver.Path.length_cons]; omega⟩
  by_cases hS : S.Nonempty
  · by_contra hj
    obtain ⟨a, ha, b, hb, hab⟩ := hirr S hS (fun h => hj (h ▸ mem_univ j))
    exact hb (hclosed a ha b hab)
  · exfalso
    have hrow : ∀ b, W i b = 0 := fun b => by
      refine le_antisymm (not_lt.1 fun h => hS ⟨b, ?_⟩) (hW i b)
      exact ⟨Quiver.Hom.toPath ⟨h⟩, Nat.one_pos⟩
    have huniv : ({i} : Set (Fin n)) = univ := by
      by_contra h
      obtain ⟨a, rfl, b, -, hab⟩ := hirr {i} (singleton_nonempty i) h
      exact hab.ne' (hrow b)
    obtain ⟨k, v, hk, ⟨a, ha⟩, hv⟩ := hR
    obtain rfl : a = i := by have := mem_univ a; rwa [← huniv] at this
    have h1 := hv a
    simp only [hrow, zero_div, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero] at h1
    have : k = 0 := (mul_eq_zero.1 h1.symm).resolve_right ha
    rw [this, norm_zero] at hk
    linarith

/-- A continuous curve that solves the equations for `t > 0` also has the right one-sided derivative
at `t = 0`. So the convention of the repository at `t = 0` loses nothing. -/
theorem isSolution {x y z : Fin n → ℝ → ℝ} (hsum : ∀ i t, 0 ≤ t → x i t + y i t + z i t = 1)
    (hyc : ∀ i, ContinuousOn (y i) (Ici 0)) (hzc : ∀ i, ContinuousOn (z i) (Ici 0))
    (hy : ∀ i t, 0 < t → HasDerivAt (y i) (x i t * ∑ j, W i j * y j t - γ i * y i t) t)
    (hz : ∀ i t, 0 < t → HasDerivAt (z i) (γ i * y i t - δ i * z i t) t) :
    (pack W γ δ).IsSolution fun t => (fun i => y i t, fun i => z i t) := by
  set u : ℝ → SIRS.State (Fin n) := fun t => (fun i => y i t, fun i => z i t) with hu
  have hpos : ∀ t, 0 < t → HasDerivAt u ((pack W γ δ).field (u t)) t := fun t ht => by
    refine (hasDerivAt_pi.2 fun i => ?_).prodMk (hasDerivAt_pi.2 fun i => hz i t ht)
    have h1 : x i t = 1 - y i t - z i t := by linarith [hsum i t ht.le]
    have h2 := hy i t ht
    rw [h1] at h2
    exact h2
  have hc : ContinuousOn u (Ici 0) :=
    (continuousOn_pi.2 hyc).prodMk (continuousOn_pi.2 hzc)
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun t ht => (hpos t ht).differentiableAt.differentiableWithinAt)
      ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    have h1 : Tendsto (fun t => (pack W γ δ).field (u t)) (𝓝[>] 0)
        (𝓝 ((pack W γ δ).field (u 0))) :=
      ((pack W γ δ).contDiff_field.continuous.tendsto _).comp
        ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos t ht).deriv.symm
  · exact (hpos t ht).hasDerivWithinAt

/-- From the repository's conclusion to the plain one. -/
theorem plain_of_globallyStable (h : SIRS.GloballyStable (pack W γ δ)) :
    PlainConclusion W γ δ := by
  obtain ⟨e, he, huniq, hconv⟩ := h
  refine ⟨e.x, e.y, e.z, ⟨fun i => ⟨he.admissible.x_nonneg i, he.admissible.y_nonneg i,
    he.admissible.z_nonneg i, e.x_add_y_add_z i⟩, ?_, he.dy_eq_zero, he.dz_eq_zero⟩, ?_, ?_⟩
  · by_contra! h
    exact he.y_ne_zero (funext h)
  · intro X' Y' Z' hadm ⟨i, hi⟩ h1 h2
    have hx : ∀ i, SIRS.State.x ((Y', Z') : SIRS.State (Fin n)) i = X' i := fun i => by
      change 1 - Y' i - Z' i = X' i
      linarith [(hadm i).2.2.2]
    have hE : (pack W γ δ).IsEndemic (Y', Z') := by
      refine ⟨⟨fun i => (hx i).symm ▸ (hadm i).1, fun i => (hadm i).2.1, fun i => (hadm i).2.2.1⟩,
        fun h => hi (congrFun h i), Prod.ext (funext fun i => ?_) (funext h2)⟩
      change SIRS.State.x ((Y', Z') : SIRS.State (Fin n)) i * _ - _ = 0
      rw [hx i]
      exact h1 i
    have h3 := huniq _ hE
    exact ⟨funext fun i => by rw [← hx i, h3], congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  · intro x y z hsum h0 ⟨i, hi⟩ hyc hzc hy hz ε hε
    have hx0 : ∀ i, 1 - y i 0 - z i 0 = x i 0 := fun i => by linarith [hsum i 0 le_rfl]
    have ht := hconv _ (isSolution hsum hyc hzc hy hz)
      ⟨fun i => (h0 i).1.trans_eq (hx0 i).symm, fun i => (h0 i).2.1, fun i => (h0 i).2.2⟩
      fun h => hi (congrFun h i)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 ht (ε / 2) (half_pos hε)
    refine ⟨max T 0, fun t ht i => ?_⟩
    have h1 := hT t ((le_max_left _ _).trans ht)
    have h2 : |y i t - e.y i| < ε / 2 :=
      ((dist_le_pi_dist _ _ i).trans (le_max_left _ _)).trans_lt h1
    have h3 : |z i t - e.z i| < ε / 2 :=
      ((dist_le_pi_dist _ _ i).trans (le_max_right _ _)).trans_lt h1
    have h4 : x i t - e.x i = -(y i t - e.y i) - (z i t - e.z i) := by
      have := hsum i t ((le_max_right _ _).trans ht)
      have := e.x_add_y_add_z i
      linarith
    refine ⟨?_, by linarith, by linarith⟩
    rw [h4]
    calc _ ≤ |(-(y i t - e.y i))| + |z i t - e.z i| := abs_sub _ _
      _ < ε := by rw [abs_neg]; linarith

/-- **Satz 2 in plain terms.** -/
theorem satz2_plain (n : ℕ) (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hirr : ∀ S : Set (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR0 : ∃ (k : ℂ) (v : Fin n → ℂ), 1 < ‖k‖ ∧ (∃ i, v i ≠ 0) ∧
      ∀ i, ∑ j, ((W i j / γ i : ℝ) : ℂ) * v j = k * v i)
    (h : ∀ i, γ i ≤ δ i) : PlainConclusion W γ δ :=
  plain_of_globallyStable
    (SIRS.globallyStable_of_le (valid hW hirr hγ hδ hR0) (plainR0_iff.1 hR0) h)

/-- **Satz 1 in plain terms.** -/
theorem satz1_plain (n : ℕ) (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hirr : ∀ S : Set (Fin n), S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR0 : ∃ (k : ℂ) (v : Fin n → ℂ), 1 < ‖k‖ ∧ (∃ i, v i ≠ 0) ∧
      ∀ i, ∑ j, ((W i j / γ i : ℝ) : ℂ) * v j = k * v i)
    (h : ∀ i, (γ i ^ 2 - δ i ^ 2) * ((∑ j, W i j) + δ i) < 2 * γ i * δ i ^ 2) :
    PlainConclusion W γ δ :=
  plain_of_globallyStable
    (SIRS.globallyStable_of_waning (valid hW hirr hγ hδ hR0) (plainR0_iff.1 hR0) h)

/-- **Existence** (pull request 13) in plain terms: the statement about solutions is not empty. -/
theorem existence_plain (n : ℕ) (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (a b c : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ c i ∧ a i + b i + c i = 1) :
    ∃ x y z : Fin n → ℝ → ℝ, (∀ i, x i 0 = a i ∧ y i 0 = b i ∧ z i 0 = c i) ∧
      (∀ i t, 0 ≤ t → 0 ≤ x i t ∧ 0 ≤ y i t ∧ 0 ≤ z i t ∧ x i t + y i t + z i t = 1) ∧
      (∀ i, ContinuousOn (y i) (Ici 0)) ∧ (∀ i, ContinuousOn (z i) (Ici 0)) ∧
      (∀ i t, 0 < t → HasDerivAt (y i) (x i t * ∑ j, W i j * y j t - γ i * y i t) t) ∧
      (∀ i t, 0 < t → HasDerivAt (z i) (γ i * y i t - δ i * z i t) t) := by
  have hP : (pack W γ δ).Nonneg := ⟨hW, fun i => (hγ i).le, fun i => (hδ i).le⟩
  have hx : ∀ i, 1 - b i - c i = a i := fun i => by linarith [(h0 i).2.2.2]
  obtain ⟨u, hu0, hu, hadm⟩ := SIRS.Params.globalExistence hP (b, c)
    ⟨fun i => (h0 i).1.trans_eq (hx i).symm, fun i => (h0 i).2.1, fun i => (h0 i).2.2.1⟩
  refine ⟨fun i t => (u t).x i, fun i t => (u t).y i, fun i t => (u t).z i,
    fun i => ⟨?_, congrFun (congrArg Prod.fst hu0) i, congrFun (congrArg Prod.snd hu0) i⟩,
    fun i t ht => ⟨(hadm t ht).x_nonneg i, (hadm t ht).y_nonneg i, (hadm t ht).z_nonneg i,
      (u t).x_add_y_add_z i⟩,
    fun i t ht => (SIRS.State.hasDerivWithinAt_y (hu t ht) i).continuousWithinAt,
    fun i t ht => (SIRS.State.hasDerivWithinAt_z (hu t ht) i).continuousWithinAt,
    fun i t ht => (SIRS.State.hasDerivWithinAt_y (hu t ht.le) i).hasDerivAt (Ici_mem_nhds ht),
    fun i t ht => (SIRS.State.hasDerivWithinAt_z (hu t ht.le) i).hasDerivAt (Ici_mem_nhds ht)⟩
  exact (congrArg (fun s : SIRS.State (Fin n) => s.x i) hu0).trans (hx i)

/-! ### The hypotheses can be met: a one-way ring of three cities, checked without the repository -/

def rW : Fin 3 → Fin 3 → ℝ := ![![0, 2, 0], ![0, 0, 4], ![6, 0, 0]]

theorem ring_plain : PlainConclusion rW ![1, 2, 3] ![1, 2, 3] := by
  refine satz2_plain 3 rW _ _ (fun i j => ?_) (fun S hS hne => ?_) (fun i => ?_) (fun i => ?_)
    ⟨2, fun _ => 1, by norm_num, ⟨0, one_ne_zero⟩, fun i => ?_⟩ (fun i => le_rfl)
  · fin_cases i <;> fin_cases j <;> norm_num [rW]
  · by_contra! h
    have h01 : (0 : Fin 3) ∈ S → 1 ∈ S := fun h0 => by
      by_contra h1; have := h 0 h0 1 h1; norm_num [rW] at this
    have h12 : (1 : Fin 3) ∈ S → 2 ∈ S := fun h0 => by
      by_contra h1; have := h 1 h0 2 h1; norm_num [rW] at this
    have h20 : (2 : Fin 3) ∈ S → 0 ∈ S := fun h0 => by
      by_contra h1; have := h 2 h0 0 h1; norm_num [rW] at this
    refine hne (eq_univ_of_forall fun i => ?_)
    obtain ⟨a, ha⟩ := hS
    fin_cases a <;> fin_cases i <;> simp_all
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num [rW, Fin.sum_univ_three]

end Review

#print axioms Review.satz2_plain
#print axioms Review.satz1_plain
#print axioms Review.existence_plain
#print axioms Review.ring_plain
#print axioms Review.plainR0_iff
#print axioms SIRS.globallyStable_of_le
#print axioms SIRS.globallyStable_of_waning
#print axioms SIRS.Params.globalExistence
#print axioms SIRS.Examples.ring_globallyStable
#print axioms SIRS.Examples.ringMixed_globallyStable
#check @SIRS.globallyStable_of_le
#check @SIRS.globallyStable_of_waning
#check @SIRS.Params.globalExistence
