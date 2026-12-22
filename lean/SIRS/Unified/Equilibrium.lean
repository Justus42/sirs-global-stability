module

public import SIRS.Demography.Reduction
public import SIRS.Unified.Dynamics

@[expose] public section

/-!
# The disease-free state, `R0`, and the endemic equilibrium for `1 < R0`

* `field_diseaseFree`: the disease-free state is an admissible equilibrium;
* `exists_T`: with `y i` infected people, city `i` is in balance if `x i = x₀ i - T i * y i`;
* `exists_subinvariant`, `exists_growing`: what `R0 ≤ 1` and `1 < R0` mean for the matrix
  `x₀ i * W i j`;
* `exists_equilibrium`: if `1 < R0`, there is an admissible equilibrium with infection. As in
  `SIRS/Dynamics/Equilibrium.lean` it is a fixed point of a monotone map (Knaster-Tarski).
-/

open Set Filter Topology

namespace SIRS.Unified

variable {ι : Type*} {P : Params ι}

namespace Params.Valid

theorem μI_nonneg (hP : P.Valid) (i : ι) : 0 ≤ P.μI i := (hP.μS_nonneg i).trans (hP.μS_le_μI i)

theorem μR_nonneg (hP : P.Valid) (i : ι) : 0 ≤ P.μR i := (hP.μS_nonneg i).trans (hP.μS_le_μR i)

theorem removal_pos (hP : P.Valid) (i : ι) : 0 < P.γ i + P.μI i :=
  add_pos_of_pos_of_nonneg (hP.γ_pos i) (hP.μI_nonneg i)

theorem waning_pos (hP : P.Valid) (i : ι) : 0 < P.δ i + P.μR i :=
  add_pos_of_pos_of_nonneg (hP.δ_pos i) (hP.μR_nonneg i)

theorem x₀_pos (hP : P.Valid) (i : ι) : 0 < P.x₀ i := by
  have h1 := hP.δ_pos i
  have h2 := hP.ν_nonneg i
  unfold x₀
  split_ifs with h
  · positivity
  · have h3 := (hP.μS_nonneg i).lt_of_ne' h
    have h4 := mul_pos h3 (hP.waning_pos i)
    have h5 := mul_nonneg h2 (hP.μR_nonneg i)
    exact div_pos h4 (by linarith)

/-- **Balance in one city.** There is `T > 0` such that, with `y` infected people, the numbers
`x = x₀ - T * y` and `z = (γ y + ν x) / (δ + μR)` make the loss of susceptible people equal to the
removal of infected people; a closed city then has the size `1`. -/
theorem exists_T (hP : P.Valid) (i : ι) : ∃ T, 0 < T ∧ ∀ y x z : ℝ, x = P.x₀ i - T * y →
    z = (P.γ i * y + P.ν i * x) / (P.δ i + P.μR i) →
      P.μS i * (1 - x) - P.ν i * x + P.δ i * z = (P.γ i + P.μI i) * y ∧
      (P.μS i = 0 → x + y + z = 1) := by
  have hγ := hP.γ_pos i
  have hδ := hP.δ_pos i
  have hν := hP.ν_nonneg i
  have he := hP.waning_pos i
  by_cases h : P.μS i = 0
  · obtain ⟨hI, hR⟩ := hP.closed i h
    refine ⟨(P.γ i + P.δ i) / (P.δ i + P.ν i), by positivity, fun y x z hx hz => ?_⟩
    have h1 : 0 < P.δ i + P.ν i := by positivity
    rw [x₀, ite_eq_left h] at hx
    rw [hR, add_zero] at hz
    rw [h, hI, hz, hx]
    constructor
    · field_simp
      ring
    · intro _
      field_simp
      ring
  · have hS := (hP.μS_nonneg i).lt_of_ne' h
    have h1 := mul_pos hS he
    have h2 := mul_nonneg hν (hP.μR_nonneg i)
    have hI := hS.trans_le (hP.μS_le_μI i)
    have hR := hS.trans_le (hP.μS_le_μR i)
    have h3 : 0 < P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i := by linarith
    have h4 : 0 < (P.δ i + P.μR i) * P.μI i + P.μR i * P.γ i := by positivity
    refine ⟨((P.δ i + P.μR i) * P.μI i + P.μR i * P.γ i)
      / (P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i), by positivity,
      fun y x z hx hz => ⟨?_, fun h' => absurd h' h⟩⟩
    rw [x₀, ite_eq_right h] at hx
    have h5 : x * (P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i)
        = P.μS i * (P.δ i + P.μR i) - ((P.δ i + P.μR i) * P.μI i + P.μR i * P.γ i) * y := by
      rw [hx]; field_simp
    have h6 : z * (P.δ i + P.μR i) = P.γ i * y + P.ν i * x := by rw [hz]; field_simp
    have h7 : (P.μS i * (1 - x) - P.ν i * x + P.δ i * z - (P.γ i + P.μI i) * y)
        * (P.δ i + P.μR i) = 0 := by
      linear_combination P.δ i * h6 - h5
    linarith [(mul_eq_zero.1 h7).resolve_right he.ne']

/-- The equations and the bounds for the disease-free state. -/
theorem diseaseFree_spec (hP : P.Valid) (i : ι) :
    P.μS i * (1 - P.x₀ i) - P.ν i * P.x₀ i + P.δ i * P.diseaseFree.z i = 0 ∧
    P.ν i * P.x₀ i - (P.δ i + P.μR i) * P.diseaseFree.z i = 0 ∧ 0 ≤ P.diseaseFree.z i ∧
    (P.μS i = 0 → P.x₀ i + P.diseaseFree.z i = 1) ∧ P.x₀ i + P.diseaseFree.z i ≤ 1 := by
  obtain ⟨T, -, hT⟩ := hP.exists_T i
  have hz : P.diseaseFree.z i = P.ν i * P.x₀ i / (P.δ i + P.μR i) := rfl
  have he := hP.waning_pos i
  obtain ⟨h1, h2⟩ := hT 0 (P.x₀ i) (P.diseaseFree.z i) (by ring) (by rw [hz]; ring)
  have h3 : P.ν i * P.x₀ i - (P.δ i + P.μR i) * P.diseaseFree.z i = 0 := by
    rw [hz]; field_simp; ring
  have h4 : 0 ≤ P.diseaseFree.z i :=
    div_nonneg (mul_nonneg (hP.ν_nonneg i) (hP.x₀_pos i).le) he.le
  rw [mul_zero] at h1
  refine ⟨h1, h3, h4, fun h => by linarith [h2 h], ?_⟩
  rcases (hP.μS_nonneg i).eq_or_lt with h | h
  · linarith [h2 h.symm]
  · have h5 := mul_le_mul_of_nonneg_right (hP.μS_le_μR i) h4
    refine le_of_mul_le_mul_left ?_ h
    linarith

theorem diseaseFree_mem (hP : P.Valid) : P.diseaseFree ∈ P.admissible := fun i =>
  ⟨(hP.x₀_pos i).le, le_rfl, (hP.diseaseFree_spec i).2.2.1, fun h => by
    have := (hP.diseaseFree_spec i).2.2.2.1 h
    change P.x₀ i + 0 + P.diseaseFree.z i = 1
    linarith⟩

variable [Fintype ι]

/-- The disease-free state is an equilibrium. -/
theorem field_diseaseFree (hP : P.Valid) : P.field P.diseaseFree = 0 := by
  have h0 : ∀ i, P.newInfections P.diseaseFree i = 0 := fun i => by
    have : ∀ j, P.g i j (P.diseaseFree.y j) = 0 := fun j => (hP.saturating i j).zero
    simp [newInfections, this]
  refine State.ext fun i => ?_
  obtain ⟨h1, h2, -⟩ := hP.diseaseFree_spec i
  refine ⟨?_, ?_, ?_⟩
  · change P.μS i * (1 - P.x₀ i) - P.ν i * P.x₀ i + P.δ i * P.diseaseFree.z i
      - P.newInfections P.diseaseFree i = 0
    rw [h0, h1, sub_zero]
  · change P.newInfections P.diseaseFree i - (P.γ i + P.μI i) * 0 = 0
    rw [h0, mul_zero, sub_zero]
  · change P.γ i * 0 + P.ν i * P.x₀ i - (P.δ i + P.μR i) * P.diseaseFree.z i = 0
    rw [mul_zero, zero_add, h2]

/-! ### `R0` -/

/-- An auxiliary model without births and deaths that has the same `R0`. -/
noncomputable def linear (P : Params ι) : SIRS.Params ι :=
  ⟨Matrix.of fun i j => P.x₀ i * P.W i j, fun i => P.γ i + P.μI i, P.δ⟩

omit [Fintype ι] in
theorem linear_valid (hP : P.Valid) : (linear P).Valid where
  irreducible := by
    have h : ∀ i j, 0 < (linear P).W i j ↔ 0 < P.W i j := fun i j =>
      mul_pos_iff_of_pos_left (hP.x₀_pos i)
    have h1 : Matrix.toQuiver (linear P).W = Matrix.toQuiver P.W := by
      unfold Matrix.toQuiver
      simp only [h]
    refine ⟨fun i j => mul_nonneg (hP.x₀_pos i).le (hP.irreducible.nonneg i j), ?_⟩
    rw [h1]
    exact hP.irreducible.connected
  γ_pos := hP.removal_pos
  δ_pos := hP.δ_pos

theorem R0_eq [DecidableEq ι] (hP : P.Valid) : P.R0 = (linear P).R0 :=
  spectralRadius_div_eq_R0 (Matrix.of fun i j => P.x₀ i * P.W i j)
    (fun i => (hP.removal_pos i).ne') P.δ

theorem exists_subinvariant [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, P.x₀ i * ∑ j, P.W i j * v j ≤ (P.γ i + P.μI i) * v i := by
  obtain ⟨v, hv, h⟩ := exists_subinvariant_vector hP.linear_valid (hP.R0_eq ▸ hR)
  refine ⟨v, hv, fun i => le_trans (le_of_eq ?_) (h i)⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem exists_growing [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ (r : ℝ) (v : ι → ℝ), 1 < r ∧ 0 ≤ v ∧ v ≠ 0 ∧
      ∀ i, r * ((P.γ i + P.μI i) * v i) ≤ P.x₀ i * ∑ j, P.W i j * v j := by
  obtain ⟨r, v, hr, hv, hv0, h⟩ := exists_growing_vector hP.linear_valid (hP.R0_eq ▸ hR)
  refine ⟨r, v, hr, hv, hv0, fun i => (h i).trans (le_of_eq ?_)⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- **If `1 < R0`, there is an equilibrium with infection.** -/
theorem exists_equilibrium [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ e ∈ P.admissible, e ∈ infected ι ∧ P.field e = 0 := by
  obtain ⟨r, v, hr, hv, hv0, hrv⟩ := hP.exists_growing hR
  choose T hT0 hT using hP.exists_T
  have hx := hP.x₀_pos
  have hrem := hP.removal_pos
  have hW := hP.irreducible.nonneg
  -- the map whose fixed points are the equilibria
  let F : (ι → ℝ) → ι → ℝ := fun y i => ∑ j, P.W i j * P.g i j (y j)
  have hF0 : ∀ y, 0 ≤ y → ∀ i, 0 ≤ F y i := fun y hy i => force_nonneg hP hy i
  have hFmono : ∀ y y', 0 ≤ y → y ≤ y' → ∀ i, F y i ≤ F y' i := fun y y' hy h i =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((hP.saturating i j).increasing (hy j) ((hy j).trans (h j)) (h j)) (hW i j)
  let Φ : (ι → ℝ) → ι → ℝ := fun y i => P.x₀ i * F y i / (P.γ i + P.μI i + T i * F y i)
  have hden : ∀ y, 0 ≤ y → ∀ i, 0 < P.γ i + P.μI i + T i * F y i := fun y hy i =>
    add_pos_of_pos_of_nonneg (hrem i) (mul_nonneg (hT0 i).le (hF0 y hy i))
  have hΦmono : ∀ y y', 0 ≤ y → y ≤ y' → Φ y ≤ Φ y' := fun y y' hy h i => by
    change _ / _ ≤ _ / _
    rw [div_le_div_iff₀ (hden y hy i) (hden y' (hy.trans h) i)]
    have := mul_le_mul_of_nonneg_left (hFmono y y' hy h i) (mul_pos (hx i) (hrem i)).le
    linarith
  -- the upper end
  let top : ι → ℝ := fun i => P.x₀ i / T i
  have hΦtop : ∀ y, 0 ≤ y → Φ y ≤ top := fun y hy i => by
    change _ / _ ≤ _ / _
    rw [div_le_div_iff₀ (hden y hy i) (hT0 i)]
    linarith [mul_pos (hx i) (hrem i)]
  -- the lower end: a small multiple of `v`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (1 + r) / 2 := ⟨_, rfl⟩
  have hσ1 : 1 < σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hr0 : 0 < r := by linarith
  have hθ : σ / r < 1 := by rw [div_lt_one hr0]; linarith
  have hθ0 : 0 < σ / r := by positivity
  have hσ2 : 0 < 1 - 1 / σ := by
    have := (div_lt_one hσ0).2 hσ1
    linarith
  obtain ⟨ε, ⟨hε1, hε2⟩, hε0⟩ : ∃ ε : ℝ, ((∀ k : ι × ι, σ / r * (ε * v k.2) ≤ P.g k.1 k.2 (ε * v k.2))
      ∧ ∀ i, T i * (ε * v i) ≤ (1 - 1 / σ) * P.x₀ i) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : ι × ι, σ / r * (ε * v k.2) ≤ P.g k.1 k.2 (ε * v k.2) := by
      refine eventually_all.2 fun k => ?_
      rcases (hv k.2).eq_or_lt with h | h
      · refine Eventually.of_forall fun ε => ?_
        rw [← h, Pi.zero_apply, mul_zero, mul_zero, (hP.saturating k.1 k.2).zero]
      · have h2 : Tendsto (fun ε => ε * v k.2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Continuous fun ε : ℝ => ε * v k.2 := by fun_prop
            simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact mul_pos hε h
        filter_upwards [(h2.eventually ((hP.saturating k.1 k.2).slope.eventually_const_lt hθ)),
          self_mem_nhdsWithin] with ε h3 hε
        exact ((lt_div_iff₀ (mul_pos hε h)).1 h3).le
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, T i * (ε * v i) ≤ (1 - 1 / σ) * P.x₀ i := by
      refine eventually_all.2 fun i => nhdsWithin_le_nhds ?_
      have h3 : Tendsto (fun ε : ℝ => T i * (ε * v i)) (𝓝 0) (𝓝 0) := by
        have : Continuous fun ε : ℝ => T i * (ε * v i) := by fun_prop
        simpa using this.tendsto 0
      exact h3.eventually_le_const (mul_pos hσ2 (hx i))
    exact ((h1.and h2).and self_mem_nhdsWithin).exists
  let low : ι → ℝ := fun i => ε * v i
  have hlow0 : 0 ≤ low := fun i => mul_nonneg hε0.le (hv i)
  have hlowΦ : low ≤ Φ low := fun i => by
    change _ ≤ _ / _
    rw [le_div_iff₀ (hden low hlow0 i)]
    have h1 : σ / r * (ε * ∑ j, P.W i j * v j) ≤ F low i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (hε1 (i, j)) (hW i j)
      simp only at this
      linarith
    have h2 : σ * ((P.γ i + P.μI i) * low i) ≤ P.x₀ i * F low i := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (hx i).le)
      have h3 := mul_le_mul_of_nonneg_left (hrv i) (mul_pos hθ0 hε0).le
      refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
      · simp only [low]; field_simp
      · ring
    have h4 : (P.γ i + P.μI i) * low i ≤ 1 / σ * (P.x₀ i * F low i) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hσ0]
      linarith
    have h5 := mul_le_mul_of_nonneg_right (hε2 i) (hF0 low hlow0 i)
    change T i * low i * F low i ≤ _ at h5
    linarith
  have hlowtop : low ≤ top := hlowΦ.trans (hΦtop low hlow0)
  -- Knaster-Tarski on the order interval
  have : Fact (low ≤ top) := ⟨hlowtop⟩
  let Ψ : Icc low top →o Icc low top :=
    { toFun := fun y => ⟨Φ y, hlowΦ.trans (hΦmono _ _ hlow0 y.2.1), hΦtop _ (hlow0.trans y.2.1)⟩
      monotone' := fun y y' h => hΦmono y y' (hlow0.trans y.2.1) h }
  obtain ⟨y, hylow, hfix⟩ : ∃ y : ι → ℝ, low ≤ y ∧ Φ y = y :=
    ⟨Ψ.gfp, Ψ.gfp.2.1, congrArg Subtype.val Ψ.map_gfp⟩
  have hy0 : 0 ≤ y := hlow0.trans hylow
  let x : ι → ℝ := fun i => P.x₀ i - T i * y i
  let z : ι → ℝ := fun i => (P.γ i * y i + P.ν i * x i) / (P.δ i + P.μR i)
  have hyi : ∀ i, P.x₀ i * F y i / (P.γ i + P.μI i + T i * F y i) = y i := fun i => congrFun hfix i
  have hxi : ∀ i, x i = P.x₀ i * (P.γ i + P.μI i) / (P.γ i + P.μI i + T i * F y i) := fun i => by
    have h1 := hden y hy0 i
    change P.x₀ i - T i * y i = _
    rw [← hyi i]
    field_simp
    ring
  have hx0 : ∀ i, 0 ≤ x i := fun i => by
    rw [hxi i]
    exact (div_pos (mul_pos (hx i) (hrem i)) (hden y hy0 i)).le
  have hinf : ∀ i, x i * F y i = (P.γ i + P.μI i) * y i := fun i => by
    rw [hxi i]
    linear_combination (P.γ i + P.μI i) * hyi i
  have hbal := fun i => hT i (y i) (x i) (z i) rfl rfl
  refine ⟨(x, y, z), fun i => ⟨hx0 i, hy0 i, ?_, (hbal i).2⟩, ?_, State.ext fun i => ⟨?_, ?_, ?_⟩⟩
  · exact div_nonneg (add_nonneg (mul_nonneg (hP.γ_pos i).le (hy0 i))
      (mul_nonneg (hP.ν_nonneg i) (hx0 i))) (hP.waning_pos i).le
  · by_contra h
    refine hv0 (funext fun i => ?_)
    have h1 : y i = 0 := by_contra fun h' => h ⟨i, h'⟩
    have h2 : ε * v i ≤ 0 := (hylow i).trans h1.le
    exact le_antisymm (nonpos_of_mul_nonpos_right h2 hε0) (hv i)
  · change P.μS i * (1 - x i) - P.ν i * x i + P.δ i * z i - x i * F y i = 0
    rw [hinf i, (hbal i).1, sub_self]
  · change x i * F y i - (P.γ i + P.μI i) * y i = 0
    rw [hinf i, sub_self]
  · change P.γ i * y i + P.ν i * x i
      - (P.δ i + P.μR i) * ((P.γ i * y i + P.ν i * x i) / (P.δ i + P.μR i)) = 0
    rw [mul_div_cancel₀ _ (hP.waning_pos i).ne', sub_self]

end Params.Valid

end SIRS.Unified
