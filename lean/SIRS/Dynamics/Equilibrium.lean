module

public import SIRS.Model

@[expose] public section

/-!
# If `1 < R0`, an endemic equilibrium exists

For any number of cities. The proof needs neither Perron-Frobenius nor Brouwer:

1. an eigenvector `w` of `diag(γ)⁻¹ W` over `ℂ` with eigenvalue `k`, `1 < |k|`, gives `v = |w| ≥ 0`
   with `|k| γ i v i ≤ ∑ j, W i j v j`;
2. equilibria are the fixed points of the monotone map
   `y i ↦ F i / (γ i + (1 + γ i / δ i) F i)`, `F i = ∑ j, W i j y j`;
3. this map sends the order interval between a small multiple of `v` and the state
   `(1 + γ i / δ i)⁻¹` into itself, so Knaster-Tarski gives a fixed point that is not zero.

Uniqueness is not proved here. It follows wherever convergence of all solutions is known, because an
equilibrium is a constant solution.
-/

open Set

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι}

/-- `1 < R0` gives a nonnegative vector that `W` enlarges by more than the recovery. -/
theorem exists_growing_vector [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ (r : ℝ) (v : ι → ℝ), 1 < r ∧ 0 ≤ v ∧ v ≠ 0 ∧
      ∀ i, r * (P.γ i * v i) ≤ ∑ j, P.W i j * v j := by
  rw [Params.R0, spectralRadius_eq_of_unital] at hR
  simp only [lt_iSup_iff] at hR
  obtain ⟨k, hk, hk1⟩ := hR
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hk
  obtain ⟨w, hw0, hw⟩ := hk
  have hk1' : 1 < ‖k‖ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff'] at hk1
    exact hk1.1
  refine ⟨‖k‖, fun i => ‖w i‖, hk1', fun i => norm_nonneg _, fun h => hw0 (funext fun i => ?_),
    fun i => ?_⟩
  · exact norm_eq_zero.1 (congrFun h i)
  have hγ := hP.γ_pos i
  have h1 : k * w i = ∑ j, ((P.γ i)⁻¹ * P.W i j : ℝ) * w j := by
    have h2 := congrFun hw i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h2
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    simpa [Matrix.mulVec, dotProduct, Matrix.diagonal_mul] using h2
  have h2 : ‖k‖ * ‖w i‖ ≤ ∑ j, (P.γ i)⁻¹ * P.W i j * ‖w j‖ := by
    rw [← norm_mul, h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hγ.le) (hP.irreducible.nonneg i j))]
  calc ‖k‖ * (P.γ i * ‖w i‖) = P.γ i * (‖k‖ * ‖w i‖) := by ring
    _ ≤ P.γ i * ∑ j, (P.γ i)⁻¹ * P.W i j * ‖w j‖ := mul_le_mul_of_nonneg_left h2 hγ.le
    _ = ∑ j, P.W i j * ‖w j‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp

/-- **If `1 < R0`, an endemic equilibrium exists**, for any number of cities. -/
theorem exists_isEndemic [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ e : State ι, P.IsEndemic e := by
  obtain ⟨r, v, hr, hv, hv0, hrv⟩ := exists_growing_vector hP hR
  have hγ := hP.γ_pos
  have hδ := hP.δ_pos
  have hW := hP.irreducible.nonneg
  have hr0 : 0 < r := one_pos.trans hr
  let κ : ι → ℝ := fun i => 1 + P.γ i / P.δ i
  have hκ : ∀ i, 0 < κ i := fun i => add_pos one_pos (div_pos (hγ i) (hδ i))
  let F : (ι → ℝ) → ι → ℝ := fun y i => ∑ j, P.W i j * y j
  have hF0 : ∀ y, 0 ≤ y → ∀ i, 0 ≤ F y i := fun y hy i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (hy j)
  have hFmono : ∀ y y', y ≤ y' → ∀ i, F y i ≤ F y' i := fun y y' h i =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hW i j)
  let T : (ι → ℝ) → ι → ℝ := fun y i => F y i / (P.γ i + κ i * F y i)
  have hden : ∀ y, 0 ≤ y → ∀ i, 0 < P.γ i + κ i * F y i := fun y hy i =>
    add_pos_of_pos_of_nonneg (hγ i) (mul_nonneg (hκ i).le (hF0 y hy i))
  have hTmono : ∀ y y', 0 ≤ y → y ≤ y' → T y ≤ T y' := fun y y' hy h i => by
    change _ / _ ≤ _ / _
    rw [div_le_div_iff₀ (hden y hy i) (hden y' (hy.trans h) i)]
    have := mul_le_mul_of_nonneg_left (hFmono y y' h i) (hγ i).le
    linarith
  -- the upper end
  let top : ι → ℝ := fun i => 1 / κ i
  have hTtop : ∀ y, 0 ≤ y → T y ≤ top := fun y hy i => by
    change _ / _ ≤ 1 / _
    rw [div_le_div_iff₀ (hden y hy i) (hκ i)]
    linarith [hγ i]
  -- the lower end: a small multiple of `v`
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ i, κ i * v i ≤ M :=
    ⟨1 + ∑ i, κ i * v i,
      add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun i _ => mul_nonneg (hκ i).le (hv i)),
      fun i => (Finset.single_le_sum (f := fun i => κ i * v i)
        (fun i _ => mul_nonneg (hκ i).le (hv i)) (Finset.mem_univ i)).trans (by linarith)⟩
  have hr1 : 0 < 1 - 1 / r := by
    have := (div_lt_one hr0).2 hr
    linarith
  set ε : ℝ := (1 - 1 / r) / M with hε
  have hε0 : 0 < ε := div_pos hr1 hM0
  let low : ι → ℝ := fun i => ε * v i
  have hlow0 : 0 ≤ low := fun i => mul_nonneg hε0.le (hv i)
  have hκlow : ∀ i, κ i * low i ≤ 1 - 1 / r := fun i => by
    have h1 : ε * (κ i * v i) ≤ ε * M := mul_le_mul_of_nonneg_left (hM i) hε0.le
    have h2 : ε * M = 1 - 1 / r := div_mul_cancel₀ _ hM0.ne'
    calc κ i * low i = ε * (κ i * v i) := by simp only [low]; ring
      _ ≤ 1 - 1 / r := h2 ▸ h1
  have hlowT : low ≤ T low := fun i => by
    change _ ≤ _ / _
    rw [le_div_iff₀ (hden low hlow0 i)]
    have h1 : r * (P.γ i * low i) ≤ F low i := by
      have h2 := mul_le_mul_of_nonneg_left (hrv i) hε0.le
      have h3 : F low i = ε * ∑ j, P.W i j * v j := by
        simp only [F, low, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h3]
      calc r * (P.γ i * low i) = ε * (r * (P.γ i * v i)) := by simp only [low]; ring
        _ ≤ _ := h2
    have h4 : P.γ i * low i ≤ 1 / r * F low i := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hr0]
      linarith
    have h5 := mul_le_mul_of_nonneg_right (hκlow i) (hF0 low hlow0 i)
    linarith
  have hlowtop : low ≤ top := hlowT.trans (hTtop low hlow0)
  -- Knaster-Tarski on the order interval
  have : Fact (low ≤ top) := ⟨hlowtop⟩
  let Φ : Icc low top →o Icc low top :=
    { toFun := fun y => ⟨T y, hlowT.trans (hTmono _ _ hlow0 y.2.1), hTtop _ (hlow0.trans y.2.1)⟩
      monotone' := fun y y' h => hTmono y y' (hlow0.trans y.2.1) h }
  obtain ⟨y, hylow, hfix⟩ : ∃ y : ι → ℝ, low ≤ y ∧ T y = y :=
    ⟨Φ.gfp, Φ.gfp.2.1, congrArg Subtype.val Φ.map_gfp⟩
  have hy0 : 0 ≤ y := hlow0.trans hylow
  let e : State ι := (y, fun i => P.γ i / P.δ i * y i)
  have hyi : ∀ i, F y i / (P.γ i + κ i * F y i) = y i := fun i => congrFun hfix i
  have hx : ∀ i, e.x i = P.γ i / (P.γ i + κ i * F y i) := fun i => by
    have h1 : e.x i = 1 - κ i * y i := by
      change 1 - y i - P.γ i / P.δ i * y i = 1 - (1 + P.γ i / P.δ i) * y i
      ring
    rw [h1, ← hyi i]
    have := (hden y hy0 i).ne'
    field_simp
    ring
  refine ⟨e, ⟨fun i => ?_, hy0, fun i => ?_⟩, fun h => hv0 (funext fun i => ?_), ?_⟩
  · rw [hx i]
    exact (div_pos (hγ i) (hden y hy0 i)).le
  · exact mul_nonneg (div_pos (hγ i) (hδ i)).le (hy0 i)
  · have h1 : ε * v i ≤ 0 := (hylow i).trans (congrFun h i).le
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 hε0) (hv i)
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change e.x i * F y i - P.γ i * y i = 0
      rw [hx i]
      linear_combination P.γ i * hyi i
    · change P.γ i * y i - P.δ i * (P.γ i / P.δ i * y i) = 0
      have := (hδ i).ne'
      field_simp
      ring

end SIRS
