module

public import SIRS.Unified.Equilibrium
public import SIRS.Unordered.Statement

@[expose] public section

/-!
# Solutions and equilibria without an order between the death rates

The proofs follow `SIRS/Unified/Dynamics.lean` and `SIRS/Unified/Equilibrium.lean`. New are the bound for
the size of a city (`Size`), because `x + y + z` may now exceed `1`, and `Valid` in place of
`Unified.Params.Valid`.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

variable {ι : Type*} {P : Params ι}

namespace Valid

theorem μS_nonneg (hP : Valid P) (i : ι) : 0 ≤ P.μS i := by
  rcases hP.deaths i with h | h
  · exact h.1.le
  · exact h.1.ge

theorem μI_nonneg (hP : Valid P) (i : ι) : 0 ≤ P.μI i := by
  rcases hP.deaths i with h | h
  · exact h.2.1.le
  · exact h.2.1.ge

theorem μR_nonneg (hP : Valid P) (i : ι) : 0 ≤ P.μR i := by
  rcases hP.deaths i with h | h
  · exact h.2.2.le
  · exact h.2.2.ge

theorem closed (hP : Valid P) (i : ι) (h : P.μS i = 0) : P.μI i = 0 ∧ P.μR i = 0 := by
  rcases hP.deaths i with h' | h'
  · exact absurd h h'.1.ne'
  · exact h'.2

theorem opened (hP : Valid P) (i : ι) (h : 0 < P.μS i) : 0 < P.μI i ∧ 0 < P.μR i := by
  rcases hP.deaths i with h' | h'
  · exact h'.2
  · exact absurd h'.1 h.ne'

theorem removal_pos (hP : Valid P) (i : ι) : 0 < P.γ i + P.μI i :=
  add_pos_of_pos_of_nonneg (hP.γ_pos i) (hP.μI_nonneg i)

theorem waning_pos (hP : Valid P) (i : ι) : 0 < P.δ i + P.μR i :=
  add_pos_of_pos_of_nonneg (hP.δ_pos i) (hP.μR_nonneg i)

theorem x₀_pos (hP : Valid P) (i : ι) : 0 < P.x₀ i := by
  have h1 := hP.δ_pos i
  have h2 := hP.ν_nonneg i
  unfold Params.x₀
  split_ifs with h
  · positivity
  · have h3 := (hP.μS_nonneg i).lt_of_ne' h
    have h4 := mul_pos h3 (hP.waning_pos i)
    have h5 := mul_nonneg h2 (hP.μR_nonneg i)
    exact div_pos h4 (by linarith)

/-- **Balance in one city.** There is `T > 0` such that, with `y` infected people, the numbers
`x = x₀ - T * y` and `z = (γ y + ν x) / (δ + μR)` make the loss of susceptible people equal to the
removal of infected people; a closed city then has the size `1`. -/
theorem exists_T (hP : Valid P) (i : ι) : ∃ T, 0 < T ∧ ∀ y x z : ℝ, x = P.x₀ i - T * y →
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
    rw [Params.x₀, ite_eq_left h] at hx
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
    obtain ⟨hI, hR⟩ := hP.opened i hS
    have h3 : 0 < P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i := by linarith
    have h4 : 0 < (P.δ i + P.μR i) * P.μI i + P.μR i * P.γ i := by positivity
    refine ⟨((P.δ i + P.μR i) * P.μI i + P.μR i * P.γ i)
      / (P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i), by positivity,
      fun y x z hx hz => ⟨?_, fun h' => absurd h' h⟩⟩
    rw [Params.x₀, ite_eq_right h] at hx
    have h5 : x * (P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i)
        = P.μS i * (P.δ i + P.μR i) - ((P.δ i + P.μR i) * P.μI i + P.μR i * P.γ i) * y := by
      rw [hx]; field_simp
    have h6 : z * (P.δ i + P.μR i) = P.γ i * y + P.ν i * x := by rw [hz]; field_simp
    have h7 : (P.μS i * (1 - x) - P.ν i * x + P.δ i * z - (P.γ i + P.μI i) * y)
        * (P.δ i + P.μR i) = 0 := by
      linear_combination P.δ i * h6 - h5
    linarith [(mul_eq_zero.1 h7).resolve_right he.ne']

/-- The equations and the bounds for the disease-free state. -/
theorem diseaseFree_spec (hP : Valid P) (i : ι) :
    P.μS i * (1 - P.x₀ i) - P.ν i * P.x₀ i + P.δ i * P.diseaseFree.z i = 0 ∧
    P.ν i * P.x₀ i - (P.δ i + P.μR i) * P.diseaseFree.z i = 0 ∧ 0 ≤ P.diseaseFree.z i ∧
    (P.μS i = 0 → P.x₀ i + P.diseaseFree.z i = 1) := by
  obtain ⟨T, -, hT⟩ := hP.exists_T i
  have hz : P.diseaseFree.z i = P.ν i * P.x₀ i / (P.δ i + P.μR i) := rfl
  have he := hP.waning_pos i
  obtain ⟨h1, h2⟩ := hT 0 (P.x₀ i) (P.diseaseFree.z i) (by ring) (by rw [hz]; ring)
  have h3 : P.ν i * P.x₀ i - (P.δ i + P.μR i) * P.diseaseFree.z i = 0 := by
    rw [hz]; field_simp; ring
  have h4 : 0 ≤ P.diseaseFree.z i :=
    div_nonneg (mul_nonneg (hP.ν_nonneg i) (hP.x₀_pos i).le) he.le
  rw [mul_zero] at h1
  exact ⟨h1, h3, h4, fun h => by linarith [h2 h]⟩

theorem diseaseFree_mem (hP : Valid P) : P.diseaseFree ∈ P.admissible := fun i =>
  ⟨(hP.x₀_pos i).le, le_rfl, (hP.diseaseFree_spec i).2.2.1, fun h => by
    have := (hP.diseaseFree_spec i).2.2.2 h
    change P.x₀ i + 0 + P.diseaseFree.z i = 1
    linarith⟩

variable [Fintype ι]

/-- The disease-free state is an equilibrium. -/
theorem field_diseaseFree (hP : Valid P) : P.field P.diseaseFree = 0 := by
  have h0 : ∀ i, P.newInfections P.diseaseFree i = 0 := fun i => by
    have : ∀ j, P.g i j (P.diseaseFree.y j) = 0 := fun j => (hP.saturating i j).zero
    simp [Params.newInfections, this]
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

omit [Fintype ι] in
theorem linear_valid (hP : Valid P) : (Params.Valid.linear P).Valid where
  irreducible := by
    have h : ∀ i j, 0 < (Params.Valid.linear P).W i j ↔ 0 < P.W i j := fun i j =>
      mul_pos_iff_of_pos_left (hP.x₀_pos i)
    have h1 : Matrix.toQuiver (Params.Valid.linear P).W = Matrix.toQuiver P.W := by
      unfold Matrix.toQuiver
      simp only [h]
    refine ⟨fun i j => mul_nonneg (hP.x₀_pos i).le (hP.irreducible.nonneg i j), ?_⟩
    rw [h1]
    exact hP.irreducible.connected
  γ_pos := hP.removal_pos
  δ_pos := hP.δ_pos

theorem R0_eq [DecidableEq ι] (hP : Valid P) : P.R0 = (Params.Valid.linear P).R0 :=
  spectralRadius_div_eq_R0 (Matrix.of fun i j => P.x₀ i * P.W i j)
    (fun i => (hP.removal_pos i).ne') P.δ

theorem exists_subinvariant [DecidableEq ι] (hP : Valid P) (hR : P.R0 ≤ 1) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, P.x₀ i * ∑ j, P.W i j * v j ≤ (P.γ i + P.μI i) * v i := by
  obtain ⟨v, hv, h⟩ := exists_subinvariant_vector hP.linear_valid (hP.R0_eq ▸ hR)
  refine ⟨v, hv, fun i => le_trans (le_of_eq ?_) (h i)⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem exists_growing [DecidableEq ι] (hP : Valid P) (hR : 1 < P.R0) :
    ∃ (r : ℝ) (v : ι → ℝ), 1 < r ∧ 0 ≤ v ∧ v ≠ 0 ∧
      ∀ i, r * ((P.γ i + P.μI i) * v i) ≤ P.x₀ i * ∑ j, P.W i j * v j := by
  obtain ⟨r, v, hr, hv, hv0, h⟩ := exists_growing_vector hP.linear_valid (hP.R0_eq ▸ hR)
  refine ⟨r, v, hr, hv, hv0, fun i => (h i).trans (le_of_eq ?_)⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- **If `1 < R0`, there is an equilibrium with infection.** -/
theorem exists_equilibrium [DecidableEq ι] (hP : Valid P) (hR : 1 < P.R0) :
    ∃ e ∈ P.admissible, e ∈ infected ι ∧ P.field e = 0 := by
  obtain ⟨r, v, hr, hv, hv0, hrv⟩ := hP.exists_growing hR
  choose T hT0 hT using hP.exists_T
  have hx := hP.x₀_pos
  have hrem := hP.removal_pos
  have hW := hP.irreducible.nonneg
  -- the map whose fixed points are the equilibria
  let F : (ι → ℝ) → ι → ℝ := fun y i => ∑ j, P.W i j * P.g i j (y j)
  have hF0 : ∀ y, 0 ≤ y → ∀ i, 0 ≤ F y i := fun y hy i => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hP.irreducible.nonneg i j) ((hP.saturating i j).nonneg (hy j))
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

end Valid

variable [Fintype ι] {u : ℝ → State ι}

theorem Valid.locallyLipschitz_field (hP : Valid P) : LocallyLipschitz P.field := by
  have hq : LocallyLipschitz fun s : State ι => fun k : ι × ι => P.g k.1 k.2 (s.y k.2) := by
    refine locallyLipschitz_pi fun k => ?_
    have h1 : LipschitzWith 1 fun s : State ι => s.y k.2 :=
      LipschitzWith.of_dist_le_mul fun s s' => by
        rw [NNReal.coe_one, one_mul]
        exact (dist_le_pi_dist s.y s'.y k.2).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (hP.saturating k.1 k.2).lipschitz.comp h1.locallyLipschitz
  have h2 : P.field = P.polyField ∘ fun s => (s, fun k : ι × ι => P.g k.1 k.2 (s.y k.2)) := rfl
  rw [h2]
  exact P.contDiff_polyField.locallyLipschitz.comp (LocallyLipschitz.id.prodMk hq)

theorem Valid.continuous_field (hP : Valid P) : Continuous P.field :=
  hP.locallyLipschitz_field.continuous

theorem force_nonneg (hP : Valid P) {y : ι → ℝ} (hy : ∀ j, 0 ≤ y j) (i : ι) :
    0 ≤ ∑ j, P.W i j * P.g i j (y j) :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (hP.irreducible.nonneg i j) ((hP.saturating i j).nonneg (hy j))

theorem force_le (hP : Valid P) {y : ι → ℝ} (hy : ∀ j, 0 ≤ y j) (i : ι) :
    ∑ j, P.W i j * P.g i j (y j) ≤ ∑ j, P.W i j * y j :=
  Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ((hP.saturating i j).le_self (hy j)) (hP.irreducible.nonneg i j)

/-- `M` bounds the size of a city: a city larger than `M` shrinks. -/
def Size (P : Params ι) (M : ℝ) : Prop :=
  1 ≤ M ∧ ∀ i, P.μS i ≤ M * P.μI i ∧ P.μS i ≤ M * P.μR i

/-- **Existence for all times**, with a bound for the size of the cities. -/
theorem exists_solution_le (hP : Valid P) {M : ℝ} (hS : Size P M) {s : State ι} (hs : s ∈ P.admissible)
    (hsM : s ∈ Bounded ι M) : ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧
      ∀ t, 0 ≤ t → u t ∈ P.admissible ∩ Bounded ι M := by
  have hM := hS.1
  have hB : (0 : ℝ) ≤ M + 1 := by linarith
  -- the right-hand side with coordinates cut off to `[0, M + 1]`
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : State ι))
    (b := (fun _ => M + 1, fun _ => M + 1, fun _ => M + 1))).exists_bound_of_continuousOn
    hP.continuous_field.continuousOn
  obtain ⟨u, hu0, hu⟩ := exists_solution_of_bounded
    (hP.locallyLipschitz_field.comp (State.lipschitzWith_cutTo (M + 1)).locallyLipschitz)
    (L := L.toNNReal) (fun s => (hL _ ⟨⟨fun i => cutTo_nonneg _ _, fun i => cutTo_nonneg _ _,
      fun i => cutTo_nonneg _ _⟩, fun i => cutTo_le hB _, fun i => cutTo_le hB _,
      fun i => cutTo_le hB _⟩).trans (Real.le_coe_toNNReal L)) s
  simp only [Function.comp_apply] at hu
  obtain ⟨c, hc⟩ : ∃ c : ℝ → State ι, c = fun t => (u t).cutTo (M + 1) := ⟨_, rfl⟩
  have hcu : ∀ t, (u t).cutTo (M + 1) = c t := fun t => by rw [hc]
  simp only [hcu] at hu
  have cx : ∀ t i, (c t).x i = cutTo (M + 1) ((u t).x i) := fun t i => by rw [hc]; rfl
  have cy : ∀ t i, (c t).y i = cutTo (M + 1) ((u t).y i) := fun t i => by rw [hc]; rfl
  have cz : ∀ t i, (c t).z i = cutTo (M + 1) ((u t).z i) := fun t i => by rw [hc]; rfl
  have c0 : ∀ t i, 0 ≤ (c t).x i ∧ 0 ≤ (c t).y i ∧ 0 ≤ (c t).z i := fun t i => by
    rw [cx, cy, cz]; exact ⟨cutTo_nonneg _ _, cutTo_nonneg _ _, cutTo_nonneg _ _⟩
  have hF : ∀ t i, 0 ≤ ∑ j, P.W i j * P.g i j ((c t).y j) := fun t i =>
    force_nonneg hP (fun j => (c0 t j).2.1) i
  have hγ := hP.γ_pos
  have hδ := hP.δ_pos
  have hν := hP.ν_nonneg
  have hS0 := hP.μS_nonneg
  have dx : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).x i)
      (P.μS i * (1 - (c t).x i) - P.ν i * (c t).x i + P.δ i * (c t).z i
        - (c t).x i * ∑ j, P.W i j * P.g i j ((c t).y j)) (Ici 0) t := fun i t ht =>
    State.hasDerivWithinAt_x (hu t ht) i
  have dy : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).y i)
      ((c t).x i * ∑ j, P.W i j * P.g i j ((c t).y j) - (P.γ i + P.μI i) * (c t).y i)
      (Ici 0) t := fun i t ht => State.hasDerivWithinAt_y (hu t ht) i
  have dz : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).z i)
      (P.γ i * (c t).y i + P.ν i * (c t).x i - (P.δ i + P.μR i) * (c t).z i)
      (Ici 0) t := fun i t ht => State.hasDerivWithinAt_z (hu t ht) i
  -- no number gets negative
  have hx : ∀ i t, 0 ≤ t → 0 ≤ (u t).x i := fun i t ht => by
    refine nonneg_of_deriv (dx i) (by rw [hu0]; exact (hs i).1) (fun t _ h => ?_) ht
    rw [cx, cutTo_of_nonpos h.le]
    have := mul_nonneg (hδ i).le (c0 t i).2.2
    linarith [hS0 i]
  have hy : ∀ i t, 0 ≤ t → 0 ≤ (u t).y i := fun i t ht => by
    refine nonneg_of_deriv (dy i) (by rw [hu0]; exact (hs i).2.1) (fun t _ h => ?_) ht
    have h1 := mul_nonneg (c0 t i).1 (hF t i)
    rw [cy t i, cutTo_of_nonpos h.le]
    linarith
  have hz : ∀ i t, 0 ≤ t → 0 ≤ (u t).z i := fun i t ht => by
    refine nonneg_of_deriv (dz i) (by rw [hu0]; exact (hs i).2.2.1) (fun t _ h => ?_) ht
    rw [cz t i, cutTo_of_nonpos h.le]
    have := mul_nonneg (hγ i).le (c0 t i).2.1
    have := mul_nonneg (hν i) (c0 t i).1
    linarith
  -- the size of a city
  have dN : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).x i + (u τ).y i + (u τ).z i)
      (P.μS i * (1 - (c t).x i) - P.μI i * (c t).y i - P.μR i * (c t).z i) (Ici 0) t :=
    fun i t ht => (((dx i t ht).add (dy i t ht)).add (dz i t ht)).congr_deriv (by ring)
  have hN : ∀ i t, 0 ≤ t → (u t).x i + (u t).y i + (u t).z i ≤ M := fun i t ht => by
    have h1 := nonneg_of_deriv (f := fun t => M - ((u t).x i + (u t).y i + (u t).z i))
      (fun t ht => (dN i t ht).const_sub M) (by simp only [hu0]; linarith [hsM i])
      (fun t ht h => ?_) ht
    · linarith
    -- the cut-off numbers still add up to at least `M`
    have h2 : M ≤ (c t).x i + (c t).y i + (c t).z i := by
      have hx' := hx i t ht
      have hy' := hy i t ht
      have hz' := hz i t ht
      have c0' := c0 t i
      by_cases h3 : (u t).x i ≤ M + 1
      · by_cases h4 : (u t).y i ≤ M + 1
        · by_cases h5 : (u t).z i ≤ M + 1
          · rw [cx, cy, cz, cutTo_of_mem hx' h3, cutTo_of_mem hy' h4, cutTo_of_mem hz' h5]
            linarith
          · have := min_le_cutTo (M + 1) ((u t).z i)
            rw [min_eq_right (by linarith), ← cz] at this
            linarith
        · have := min_le_cutTo (M + 1) ((u t).y i)
          rw [min_eq_right (by linarith), ← cy] at this
          linarith
      · have := min_le_cutTo (M + 1) ((u t).x i)
        rw [min_eq_right (by linarith), ← cx] at this
        linarith
    have h3 := mul_le_mul_of_nonneg_right (hS.2 i).1 (c0 t i).2.1
    have h4 := mul_le_mul_of_nonneg_right (hS.2 i).2 (c0 t i).2.2
    have h5 := mul_le_mul_of_nonneg_left h2 (hS0 i)
    have h6 := mul_le_mul_of_nonneg_right hM (mul_nonneg (hS0 i) (c0 t i).1)
    have h7 : 0 ≤ M * (P.μS i * (c t).x i + P.μI i * (c t).y i + P.μR i * (c t).z i - P.μS i) := by
      linarith
    have := nonneg_of_mul_nonneg_right h7 (by linarith)
    linarith
  -- so the cut-off changes nothing
  have hcut : ∀ t, 0 ≤ t → c t = u t := fun t ht => State.ext fun i => by
    have := hx i t ht
    have := hy i t ht
    have := hz i t ht
    have := hN i t ht
    rw [cx, cy, cz]
    exact ⟨cutTo_of_mem (by assumption) (by linarith), cutTo_of_mem (by assumption) (by linarith),
      cutTo_of_mem (by assumption) (by linarith)⟩
  refine ⟨u, hu0, fun t ht => by have := hu t ht; rwa [hcut t ht] at this,
    fun t ht => ⟨fun i => ⟨hx i t ht, hy i t ht, hz i t ht, fun h0 => ?_⟩, fun i => hN i t ht⟩⟩
  -- the size of a closed city is constant
  obtain ⟨hI, hR⟩ := hP.closed i h0
  have dN' : ∀ t, 0 ≤ t → HasDerivWithinAt (fun τ => (u τ).x i + (u τ).y i + (u τ).z i) 0 (Ici 0) t :=
    fun t ht => (dN i t ht).congr_deriv (by rw [h0, hI, hR]; ring)
  have hs1 := (hs i).2.2.2 h0
  have h1 := nonneg_of_deriv (fun t ht => (dN' t ht).const_sub 1)
    (by simp only [hu0]; linarith) (fun t _ _ => by simp) ht
  have h2 := nonneg_of_deriv (fun t ht => (dN' t ht).sub_const 1)
    (by simp only [hu0]; linarith) (fun t _ _ => by simp) ht
  linarith

/-- Every state is bounded by some `M` that bounds the size of the cities. -/
theorem exists_bound (hP : Valid P) (s : State ι) : ∃ M, Size P M ∧ s ∈ Bounded ι M := by
  obtain ⟨M, hM, hs⟩ := Unified.exists_bound s
  have h0 : ∀ i, 0 ≤ P.μS i / P.μI i + P.μS i / P.μR i := fun i =>
    add_nonneg (div_nonneg (hP.μS_nonneg i) (hP.μI_nonneg i))
      (div_nonneg (hP.μS_nonneg i) (hP.μR_nonneg i))
  have h1 : 0 ≤ ∑ i, (P.μS i / P.μI i + P.μS i / P.μR i) := Finset.sum_nonneg fun i _ => h0 i
  refine ⟨M + ∑ i, (P.μS i / P.μI i + P.μS i / P.μR i), ⟨by linarith, fun i => ?_⟩, fun i => by
    linarith [hs i]⟩
  have h2 := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)
  rcases (hP.μS_nonneg i).eq_or_lt with h | h
  · rw [← h, (hP.closed i h.symm).1, (hP.closed i h.symm).2]; simp
  · obtain ⟨hI, hR⟩ := hP.opened i h
    have h3 := div_pos h hI
    have h4 := div_pos h hR
    rw [← div_le_iff₀ hI, ← div_le_iff₀ hR]
    exact ⟨by linarith, by linarith⟩

/-- **Existence and uniqueness** of solutions for all times. -/
theorem exists_unique_solution (hP : Valid P) {s : State ι} (hs : s ∈ P.admissible) :
    ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ P.admissible) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t := by
  obtain ⟨M, hM, hsM⟩ := exists_bound hP s
  obtain ⟨u, hu0, hu, hadm⟩ := exists_solution_le hP hM hs hsM
  exact ⟨u, hu0, hu, fun t ht => (hadm t ht).1, fun v hv0 hv t ht =>
    hv.eq_of_eq hP.locallyLipschitz_field hu (hv0.trans hu0.symm) ht⟩

/-- Solutions stay admissible, and bounded by `M`. -/
theorem stays_bounded (hP : Valid P) (hu : Solves P.field u) {M : ℝ} (hM : Size P M)
    (h0 : u 0 ∈ P.admissible ∩ Bounded ι M) {t : ℝ} (ht : 0 ≤ t) :
    u t ∈ P.admissible ∩ Bounded ι M := by
  obtain ⟨v, hv0, hv, hadm⟩ := exists_solution_le hP hM h0.1 h0.2
  rw [hu.eq_of_eq hP.locallyLipschitz_field hv hv0.symm ht]
  exact hadm t ht

/-- Solutions stay admissible. -/
theorem stays_admissible (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible) {t : ℝ}
    (ht : 0 ≤ t) : u t ∈ P.admissible := by
  obtain ⟨M, hM, hsM⟩ := exists_bound hP (u 0)
  exact (stays_bounded hP hu hM ⟨h0, hsM⟩ ht).1

/-- **The infection reaches every city at once.** -/
theorem inner_of_infected (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (hI : u 0 ∈ infected ι) {t : ℝ} (ht : 0 < t) : u t ∈ Inner ι := by
  have hadm : ∀ t, 0 ≤ t → u t ∈ P.admissible := fun t ht => stays_admissible hP hu h0 ht
  have hf : ∀ t, 0 ≤ t → ∀ i, 0 ≤ ∑ j, P.W i j * P.g i j ((u t).y j) := fun t ht =>
    force_nonneg hP fun j => (hadm t ht j).2.1
  -- what the vanishing of a number at time `t` implies
  have hz : ∀ i, (u t).z i = 0 → (u t).y i = 0 ∧ P.ν i * (u t).x i = 0 := fun i hi => by
    have h1 : P.γ i * (u t).y i + P.ν i * (u t).x i - (P.δ i + P.μR i) * (u t).z i = 0 :=
      deriv_eq_zero_of_zero (fun t ht => State.hasDerivWithinAt_z (hu t ht) i)
        (fun t ht => (hadm t ht i).2.2.1) ht hi
    have h2 := mul_nonneg (hP.γ_pos i).le (hadm t ht.le i).2.1
    have h3 := mul_nonneg (hP.ν_nonneg i) (hadm t ht.le i).1
    rw [hi, mul_zero, sub_zero] at h1
    exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left (hP.γ_pos i).ne', by linarith⟩
  have hx : ∀ i, (u t).x i ≠ 0 := fun i hi => by
    have h1 : P.μS i * (1 - (u t).x i) - P.ν i * (u t).x i + P.δ i * (u t).z i
        - (u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j) = 0 :=
      deriv_eq_zero_of_zero (fun t ht => State.hasDerivWithinAt_x (hu t ht) i)
        (fun t ht => (hadm t ht i).1) ht hi
    rw [hi, zero_mul, mul_zero, sub_zero, sub_zero, sub_zero, mul_one] at h1
    have h2 := mul_nonneg (hP.δ_pos i).le (hadm t ht.le i).2.2.1
    have h3 := hP.μS_nonneg i
    have h4 : (u t).z i = 0 :=
      (mul_eq_zero.1 (by linarith : P.δ i * (u t).z i = 0)).resolve_left (hP.δ_pos i).ne'
    have h5 := (hadm t ht.le i).2.2.2 (by linarith)
    rw [hi, h4, (hz i h4).1] at h5
    norm_num at h5
  have hy : ∀ i j, 0 < P.W i j → (u t).y i = 0 → (u t).y j = 0 := fun i j hW hi => by
    have h1 : (u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j) - (P.γ i + P.μI i) * (u t).y i = 0 :=
      deriv_eq_zero_of_zero (fun t ht => State.hasDerivWithinAt_y (hu t ht) i)
        (fun t ht => (hadm t ht i).2.1) ht hi
    rw [hi, mul_zero, sub_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hP.irreducible.nonneg i k) ((hP.saturating i k).nonneg (hadm t ht.le k).2.1)).1
      ((mul_eq_zero.1 h1).resolve_left (hx i)) j (Finset.mem_univ j)
    by_contra h3
    exact ((hP.saturating i j).pos ((hadm t ht.le j).2.1.lt_of_ne' h3)).ne'
      ((mul_eq_zero.1 h2).resolve_left hW.ne')
  -- the city infected at time `0` is still infected
  obtain ⟨j₀, hj₀⟩ := hI
  have hj₁ : 0 < (u t).y j₀ := pos_of_deriv (c := P.γ j₀ + P.μI j₀)
    (fun t ht => State.hasDerivWithinAt_y (hu t ht) j₀) (fun t ht => by
      change _ ≤ (u t).x j₀ * ∑ j, P.W j₀ j * P.g j₀ j ((u t).y j) - (P.γ j₀ + P.μI j₀) * (u t).y j₀
      have := mul_nonneg (hadm t ht j₀).1 (hf t ht j₀)
      linarith) ((h0 j₀).2.1.lt_of_ne' hj₀) ht.le
  have hy' : ∀ i, (u t).y i ≠ 0 := fun i hi => by
    let _ := Matrix.toQuiver P.W
    obtain ⟨p, -⟩ := hP.irreducible.connected i j₀
    have hall : ∀ {b : ι} (_ : Quiver.Path i b), (u t).y b = 0 := by
      intro b p
      induction p with
      | nil => exact hi
      | cons _ a ih => exact hy _ _ a.down ih
    exact hj₁.ne' (hall p)
  exact fun i => ⟨(hadm t ht.le i).1.lt_of_ne' (hx i), (hadm t ht.le i).2.1.lt_of_ne' (hy' i),
    (hadm t ht.le i).2.2.1.lt_of_ne' fun h => hy' i (hz i h).1⟩

/-- **Without infection at time `0` there is none later.** -/
theorem no_infection (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (hI : ∀ i, (u 0).y i = 0) {t : ℝ} (ht : 0 ≤ t) (i : ι) : (u t).y i = 0 := by
  obtain ⟨M, hM, hsM⟩ := exists_bound hP (u 0)
  have hadm := fun t (ht : 0 ≤ t) => stays_bounded hP hu hM ⟨h0, hsM⟩ ht
  have hW := hP.irreducible.nonneg
  have hC : 0 ≤ ∑ i, ∑ j, P.W i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  refine le_antisymm (neg_nonneg.1 ?_) ((hadm t ht).1 i).2.1
  refine nonneg_of_quasipositive (f := fun i t => -(u t).y i) (f' := fun i t => -(P.field (u t)).y i)
    (C := M * ∑ i, ∑ j, P.W i j) (mul_nonneg (by linarith [hM.1]) hC)
    (fun i t ht => (State.hasDerivWithinAt_y (hu t ht) i).neg) (fun i => by simp [hI i])
    (fun i t ht _ => ?_) i ht
  have hs := (hadm t ht).1
  have hsM := (hadm t ht).2
  simp only [neg_neg]
  have h1 : ∑ j, P.W i j * (u t).y j ≤ (∑ i, ∑ j, P.W i j) * ∑ l, max ((u t).y l) 0 := by
    calc ∑ j, P.W i j * (u t).y j ≤ ∑ j, P.W i j * ∑ l, max ((u t).y l) 0 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hW i j)
          exact (le_max_left _ 0).trans (Finset.single_le_sum (f := fun l => max ((u t).y l) 0)
            (fun _ _ => le_max_right _ _) (Finset.mem_univ j))
      _ = (∑ j, P.W i j) * ∑ l, max ((u t).y l) 0 := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ∑ j, P.W i j)
            (fun i _ => Finset.sum_nonneg fun j _ => hW i j) (Finset.mem_univ i))
          (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have h2 : (u t).x i ≤ M := by linarith [hsM i, (hs i).2.1, (hs i).2.2.1]
  have h3 := force_nonneg hP (fun j => (hs j).2.1) i
  have h4 := force_le hP (fun j => (hs j).2.1) i
  have h5 := mul_le_mul_of_nonneg_right h2 h3
  have h6 := mul_le_mul_of_nonneg_left (h4.trans h1) (by linarith [hM.1] : 0 ≤ M)
  have h7 := mul_nonneg (add_nonneg (hP.γ_pos i).le (hP.μI_nonneg i))
    (hs i).2.1
  change _ ≤ -((u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j) - (P.γ i + P.μI i) * (u t).y i)
  linarith

theorem inner_of_equilibrium (hP : Valid P) {e : State ι} (he : e ∈ P.admissible)
    (hI : e ∈ infected ι) (hF : P.field e = 0) : e ∈ Inner ι :=
  inner_of_infected hP (solves_const hF) he hI one_pos

end SIRS.Unified.Unordered
