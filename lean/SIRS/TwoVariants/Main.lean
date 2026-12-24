module

public import SIRS.TwoVariants.Instability
public import SIRS.TwoVariants.Invasion

@[expose] public section

/-!
# Two variants in three cities: the main result

`threeCityTheorem` proves `ThreeCityStatement` of `SIRS/TwoVariants/Statement.lean`. The equilibria
with one variant are not rational. All that is used about them is a lower bound for the susceptible
fractions (`lower_bound`), which is enough for both invasion conditions.

`leaves₁`, `leaves₂` state a consequence of invasion for the example.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

/-! ### Each variant alone -/

theorem irreducible_of_ring {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, 0 ≤ A i j)
    (h0 : 0 < A 0 1) (h1 : 0 < A 1 2) (h2 : 0 < A 2 0) : A.IsIrreducible where
  nonneg := h
  connected := by
    let _ := Matrix.toQuiver A
    have e0 : (0 : Fin 3) ⟶ 1 := ⟨h0⟩
    have e1 : (1 : Fin 3) ⟶ 2 := ⟨h1⟩
    have e2 : (2 : Fin 3) ⟶ 0 := ⟨h2⟩
    have to0 : ∀ i : Fin 3, Nonempty (Quiver.Path i 0) := by
      intro i
      fin_cases i
      · exact ⟨Quiver.Path.nil⟩
      · exact ⟨(e1.toPath).cons e2⟩
      · exact ⟨e2.toPath⟩
    have from0 : ∀ j : Fin 3, ∃ p : Quiver.Path (0 : Fin 3) j, 0 < p.length := by
      intro j
      fin_cases j
      · exact ⟨((e0.toPath).cons e1).cons e2, by simp⟩
      · exact ⟨e0.toPath, by simp⟩
      · exact ⟨(e0.toPath).cons e1, by simp⟩
    intro i j
    obtain ⟨p⟩ := to0 i
    obtain ⟨q, hq⟩ := from0 j
    exact ⟨p.comp q, by rw [Quiver.Path.length_comp]; omega⟩

theorem W_irreducible : threeCities.W.IsIrreducible :=
  irreducible_of_ring threeCities_nonneg.W_nonneg (by norm_num [threeCities])
    (by norm_num [threeCities]) (by norm_num [threeCities])

theorem M_irreducible : threeCities.M.IsIrreducible :=
  irreducible_of_ring threeCities_nonneg.M_nonneg (by norm_num [threeCities])
    (by norm_num [threeCities]) (by norm_num [threeCities])

/-- The assumptions of the threshold theorem hold for variant 1, zeros in `W` included. -/
theorem single₁_valid : threeCities.single₁.Valid :=
  ⟨W_irreducible, threeCities_nonneg.γ₁_pos, threeCities_nonneg.δ₁_pos⟩

/-- The assumptions of the threshold theorem hold for variant 2, zeros in `M` included. -/
theorem single₂_valid : threeCities.single₂.Valid :=
  ⟨M_irreducible, threeCities_nonneg.γ₂_pos, threeCities_nonneg.δ₂_pos⟩

theorem one_lt_R0₁ : 1 < threeCities.single₁.R0 :=
  one_lt_R0_of_left_vector single₁_valid (w := fun _ => 1) (fun _ => one_pos) fun j => by
    fin_cases j <;> norm_num [threeCities, Params.single₁, Fin.sum_univ_three]

theorem one_lt_R0₂ : 1 < threeCities.single₂.R0 :=
  one_lt_R0_of_left_vector single₂_valid (w := fun _ => 1) (fun _ => one_pos) fun j => by
    fin_cases j <;> norm_num [threeCities, Params.single₂, Fin.sum_univ_three]

/-! ### Bounds for the equilibria with one variant -/

/-- **A bound for the endemic equilibrium.** Let `γ = 1` and `δ = 1 / 100` in every city. If
`h i > (1 - h i) * ∑ j, W i j * h j` with all `h i > 0`, then at an endemic equilibrium the
susceptible fractions are at least `1 - h i`. -/
theorem lower_bound {ι : Type*} [Fintype ι] {P : SIRS.Params ι} (hP : P.Valid)
    (hγ : ∀ i, P.γ i = 1) (hδ : ∀ i, P.δ i = 1 / 100) {e : SIRS.State ι} (he : P.IsEndemic e)
    {h : ι → ℝ} (h0 : ∀ i, 0 < h i) (hh : ∀ i, (1 - h i) * ∑ j, P.W i j * h j < h i) (i : ι) :
    1 - h i ≤ e.x i := by
  -- `s i = 1 - x i` satisfies `s i = (1 - s i) * ∑ j, W i j * s j`
  have hs : ∀ i, 1 - e.x i = 101 * e.y i := fun i => by
    have h1 := he.dz_eq_zero i
    simp only [SIRS.Params.dz, hγ, hδ] at h1
    rw [SIRS.State.x]
    linarith
  have heq : ∀ i, 101 * e.y i = e.x i * ∑ j, P.W i j * (101 * e.y j) := fun i => by
    have h1 := he.dy_eq_zero i
    simp only [SIRS.Params.dy, hγ] at h1
    have h2 : ∑ j, P.W i j * (101 * e.y j) = 101 * ∑ j, P.W i j * e.y j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    linarith
  -- the city where `s i / h i` is largest
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => 101 * e.y i / h i)
    ⟨i, Finset.mem_univ i⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 101 * e.y k / h k := ⟨_, rfl⟩
  have hle : ∀ j, 101 * e.y j ≤ c * h j := fun j => by
    rw [hc]
    exact (div_le_iff₀ (h0 j)).1 (hk j (Finset.mem_univ j))
  have hck : 101 * e.y k = c * h k := by rw [hc, div_mul_cancel₀ _ (h0 k).ne']
  suffices hc1 : c ≤ 1 by
    have h1 := hle i
    have h2 := mul_le_mul_of_nonneg_right hc1 (h0 i).le
    linarith [hs i]
  by_contra! hc1
  have hx := he.admissible.x_nonneg k
  have hW0 : 0 ≤ ∑ j, P.W k j * h j := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hP.irreducible.nonneg k j) (h0 j).le
  have h1 : ∑ j, P.W k j * (101 * e.y j) ≤ c * ∑ j, P.W k j * h j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_left (hle j) (hP.irreducible.nonneg k j)
      linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hx
  rw [← heq k, hck] at h2
  have h3 : e.x k ≤ 1 - h k := by
    have := mul_le_mul_of_nonneg_right hc1.le (h0 k).le
    linarith [hs k]
  have h4 := mul_le_mul_of_nonneg_right h3 hW0
  have h5 : c * h k ≤ c * (e.x k * ∑ j, P.W k j * h j) := by linarith
  linarith [le_of_mul_le_mul_left h5 (by linarith), hh k]

/-- At the equilibrium with variant 1 only: `x ≥ (199, 174, 239) / 1000`. -/
theorem x_only₁ {e : SIRS.State (Fin 3)} (he : threeCities.single₁.IsEndemic e) :
    199 / 1000 ≤ e.x 0 ∧ 174 / 1000 ≤ e.x 1 ∧ 239 / 1000 ≤ e.x 2 := by
  have h := lower_bound single₁_valid (fun _ => rfl) (fun _ => rfl) he
    (h := ![801 / 1000, 826 / 1000, 761 / 1000]) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num [threeCities, Params.single₁, Fin.sum_univ_three])
  have h0 : 1 - 801 / 1000 ≤ e.x 0 := h 0
  have h1 : 1 - 826 / 1000 ≤ e.x 1 := h 1
  have h2 : 1 - 761 / 1000 ≤ e.x 2 := h 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- At the equilibrium with variant 2 only: `x ≥ (12, 16, 53) / 100`. -/
theorem x_only₂ {e : SIRS.State (Fin 3)} (he : threeCities.single₂.IsEndemic e) :
    12 / 100 ≤ e.x 0 ∧ 16 / 100 ≤ e.x 1 ∧ 53 / 100 ≤ e.x 2 := by
  have h := lower_bound single₂_valid (fun _ => rfl) (fun _ => rfl) he
    (h := ![88 / 100, 84 / 100, 47 / 100]) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num [threeCities, Params.single₂, Fin.sum_univ_three])
  have h0 : 1 - 88 / 100 ≤ e.x 0 := h 0
  have h1 : 1 - 84 / 100 ≤ e.x 1 := h 1
  have h2 : 1 - 47 / 100 ≤ e.x 2 := h 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Invasion -/

/-- With the weights `10, 77, 26`, variant 2 grows at the equilibrium with variant 1 only. -/
theorem condition₂ {x : Fin 3 → ℝ} (h : 199 / 1000 ≤ x 0 ∧ 174 / 1000 ≤ x 1 ∧ 239 / 1000 ≤ x 2)
    (j : Fin 3) : (![10, 77, 26] : Fin 3 → ℝ) j * threeCities.γ₂ j
      < ∑ i, (![10, 77, 26] : Fin 3 → ℝ) i * (x i * threeCities.M i j) := by
  obtain ⟨h0, h1, h2⟩ := h
  fin_cases j <;> simp [threeCities, Fin.sum_univ_three] <;> linarith

/-- With the weights `12, 2, 5`, variant 1 grows at the equilibrium with variant 2 only. -/
theorem condition₁ {x : Fin 3 → ℝ} (h : 12 / 100 ≤ x 0 ∧ 16 / 100 ≤ x 1 ∧ 53 / 100 ≤ x 2)
    (j : Fin 3) : (![12, 2, 5] : Fin 3 → ℝ) j * threeCities.γ₁ j
      < ∑ i, (![12, 2, 5] : Fin 3 → ℝ) i * (x i * threeCities.W i j) := by
  obtain ⟨h0, h1, h2⟩ := h
  fin_cases j <;> simp [threeCities, Fin.sum_univ_three] <;> linarith

/-- Rates `x i * A i j` with `x i > 0` still form an irreducible matrix. -/
theorem irreducible_scale {A : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i)
    (h : ∀ i j, 0 ≤ A i j) (h0 : 0 < A 0 1) (h1 : 0 < A 1 2) (h2 : 0 < A 2 0) :
    (Matrix.of fun i j => x i * A i j).IsIrreducible :=
  irreducible_of_ring (fun i j => mul_nonneg (hx i).le (h i j)) (mul_pos (hx 0) h0)
    (mul_pos (hx 1) h1) (mul_pos (hx 2) h2)

/-- **The example with three cities.** The statement is in `SIRS/TwoVariants/Statement.lean`. -/
theorem threeCityTheorem : ThreeCityStatement := by
  refine ⟨fun s hs => exists_unique_solution threeCities_nonneg hs,
    ⟨isCoexistence, fun c hc => eq_coexistence hc, not_stable⟩, ?_⟩
  obtain ⟨e₁, he₁, hs₁⟩ := settlesAlone₁ threeCities_nonneg rfl single₁_valid one_lt_R0₁
  obtain ⟨e₂, he₂, hs₂⟩ := settlesAlone₂ threeCities_nonneg rfl single₂_valid one_lt_R0₂
  have hx₁ : ∀ i, (ofSingle e₁).x i = e₁.x i := ofSingle_x e₁
  have hx₂ : ∀ i, (ofSingle e₂).swap.x i = e₂.x i := fun i => by
    rw [State.swap_x]; exact ofSingle_x e₂ i
  have hc₂ : ∀ j, (![10, 77, 26] : Fin 3 → ℝ) j * threeCities.γ₂ j
      < ∑ i, (![10, 77, 26] : Fin 3 → ℝ) i * ((ofSingle e₁).x i * threeCities.M i j) :=
    condition₂ (by rw [hx₁, hx₁, hx₁]; exact x_only₁ he₁)
  have hc₁ : ∀ j, (![12, 2, 5] : Fin 3 → ℝ) j * threeCities.γ₁ j
      < ∑ i, (![12, 2, 5] : Fin 3 → ℝ) i * ((ofSingle e₂).swap.x i * threeCities.W i j) :=
    condition₁ (by rw [hx₂, hx₂, hx₂]; exact x_only₂ he₂)
  have hw₂ : ∀ i, 0 < (![10, 77, 26] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hw₁ : ∀ i, 0 < (![12, 2, 5] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  refine ⟨ofSingle e₁, (ofSingle e₂).swap, hs₁, hs₂,
    ⟨invades₂ threeCities_nonneg hw₂ hc₂, ?_⟩, ⟨invades₁ threeCities_nonneg hw₁ hc₁, ?_⟩⟩
  · refine one_lt_R0_of_left_vector ⟨?_, threeCities_nonneg.γ₂_pos, threeCities_nonneg.δ₂_pos⟩
      hw₂ hc₂
    exact irreducible_scale (fun i => by rw [hx₁]; exact he₁.x_pos single₁_valid i)
      threeCities_nonneg.M_nonneg (by norm_num [threeCities]) (by norm_num [threeCities])
      (by norm_num [threeCities])
  · refine one_lt_R0_of_left_vector ⟨?_, threeCities_nonneg.γ₁_pos, threeCities_nonneg.δ₁_pos⟩
      hw₁ hc₁
    exact irreducible_scale (fun i => by rw [hx₂]; exact he₂.x_pos single₂_valid i)
      threeCities_nonneg.W_nonneg (by norm_num [threeCities]) (by norm_num [threeCities])
      (by norm_num [threeCities])

/-- **Consequence for the example.** Near the equilibrium `e₁` with variant 1 only there is no
solution that contains variant 2 and stays: at arbitrarily late times it is at distance at least `ε`
from `e₁`. So it does not converge to `e₁`. -/
theorem leaves₁ {e₁ : State (Fin 3)} (h : threeCities.Invades₂ e₁) :
    ∃ ε > 0, ∀ z : ℝ → State (Fin 3), Solves threeCities.field z → z 0 ∈ admissible (Fin 3) →
      (z 0).v ≠ 0 → ∀ T, 0 ≤ T → ∃ t, T ≤ t ∧ ε ≤ dist (z t) e₁ :=
  h.leaves threeCities_nonneg

/-- The same for the equilibrium with variant 2 only. -/
theorem leaves₂ {e₂ : State (Fin 3)} (h : threeCities.Invades₁ e₂) :
    ∃ ε > 0, ∀ z : ℝ → State (Fin 3), Solves threeCities.field z → z 0 ∈ admissible (Fin 3) →
      (z 0).u ≠ 0 → ∀ T, 0 ≤ T → ∃ t, T ≤ t ∧ ε ≤ dist (z t) e₂ :=
  h.leaves threeCities_nonneg

end SIRS.TwoVariants
