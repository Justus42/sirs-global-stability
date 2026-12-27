module

public import SIRS.InfectionResponse.Statement

@[expose] public section

/-!
# What the conditions on the response give

The first six theorems were written by the session that read the statement (report in
`pruefungen/schutzverlauf-vorsicht-lean-aussage/`). `ext g` is the response continued by `0` to negative arguments, so that it is
defined and monotone on the whole real line.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionResponse

namespace IsResponse

variable {g : ℝ → ℝ} {r : ℝ}

theorem nonneg (h : IsResponse g r) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  rw [← h.zero]; exact h.mono (mem_Ici.2 le_rfl) hx hx

/-- `g x ≤ r x`: the slope at `0` bounds `g` everywhere. -/
theorem le_slope (h : IsResponse g r) {x : ℝ} (hx : 0 ≤ x) : g x ≤ r * x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [h.zero, mul_zero]
  have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 h.slope).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun y hy => ⟨le_of_lt hy, ne_of_gt hy⟩))
  have h2 : g x / x ≤ r := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    rw [slope_def_field, h.zero, sub_zero, sub_zero, div_le_div_iff₀ hx hy.1]
    exact h.per_person y x hy.1 hy.2.le
  exact (div_le_iff₀ hx).1 h2

theorem pos (h : IsResponse g r) {x : ℝ} (hx : 0 < x) : 0 < g x := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 h.slope).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun y hy => ⟨le_of_lt hy, ne_of_gt hy⟩))
  obtain ⟨y, hy1, hy2⟩ := ((h1.eventually (lt_mem_nhds h.slope_pos)).and (Ioo_mem_nhdsGT hx)).exists
  rw [slope_def_field, h.zero, sub_zero, sub_zero, div_pos_iff_of_pos_right hy2.1] at hy1
  exact hy1.trans_le (h.mono hy2.1.le hx.le hy2.2.le)

/-- `g` is Lipschitz with constant `r`, so nothing has to be assumed about continuity. -/
theorem lipschitz (h : IsResponse g r) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : 0 ≤ g y - g x ∧ g y - g x ≤ r * (y - x) := by
  refine ⟨sub_nonneg.2 (h.mono hx (hx.trans hxy) hxy), ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · rw [h.zero, sub_zero, sub_zero]; exact le_slope h hxy
  have h1 := h.per_person x y hx hxy
  have h2 := mul_le_mul_of_nonneg_right (le_slope h hx.le) (sub_nonneg.2 hxy)
  refine le_of_mul_le_mul_right ?_ hx
  nlinarith

/-- Up to `M` the response is at least linear. -/
theorem lower (h : IsResponse g r) {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) (hM : 0 < M) : g M / M * x ≤ g x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [h.zero, mul_zero]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]; exact h.per_person x M hx hxM

/-- The main inequality: `x - log x` does not become larger under `g`, both sides relative to `x₁`. -/
theorem entropy (h : IsResponse g r) {x x₁ : ℝ} (hx : 0 < x) (h1 : 0 < x₁) :
    g x / g x₁ - Real.log (g x / g x₁) ≤ x / x₁ - Real.log (x / x₁) := by
  have p := pos h hx
  have p₁ := pos h h1
  set u := x / x₁ with hu
  set w := g x / g x₁ with hw
  have u0 : 0 < u := div_pos hx h1
  have w0 : 0 < w := div_pos p p₁
  have key : 0 ≤ (u - w) * (w - 1) := by
    rcases le_total x x₁ with hle | hle
    · have a : w ≤ 1 := (div_le_one p₁).2 (h.mono hx.le h1.le hle)
      have b : u ≤ w := by rw [hu, hw, div_le_div_iff₀ h1 p₁]; have := h.per_person x x₁ hx hle; linarith
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have a : 1 ≤ w := (one_le_div p₁).2 (h.mono h1.le hx.le hle)
      have b : w ≤ u := by rw [hu, hw, div_le_div_iff₀ p₁ h1]; have := h.per_person x₁ x h1 hle; linarith
      exact mul_nonneg (by linarith) (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (div_pos u0 w0)
  rw [Real.log_div u0.ne' w0.ne'] at h2
  have h3 : u / w - 1 ≤ u - w := by
    rw [div_sub_one w0.ne', div_le_iff₀ w0]; nlinarith
  linarith

/-- The same with the scales of the Lyapunov function: `ρ * g x₁ = σ * x₁ = q`. -/
theorem entropy' (h : IsResponse g r) {x x₁ ρ σ q : ℝ} (hx : 0 < x) (h1 : 0 < x₁) (hq : 0 < q) (e1 : ρ * g x₁ = q)
    (e2 : σ * x₁ = q) :
    ρ * g x - q * Real.log (ρ * g x / q) ≤ σ * x - q * Real.log (σ * x / q) := by
  have p := pos h hx
  have p₁ := pos h h1
  have a1 : ρ * g x / q = g x / g x₁ := by
    rw [div_eq_div_iff hq.ne' p₁.ne', ← e1]; ring
  have a2 : σ * x / q = x / x₁ := by
    rw [div_eq_div_iff hq.ne' h1.ne', ← e2]; ring
  have a3 : ρ * g x = q * (g x / g x₁) := by rw [← a1]; field_simp
  have a4 : σ * x = q * (x / x₁) := by rw [← a2]; field_simp
  rw [a1, a2, a3, a4]
  have := mul_le_mul_of_nonneg_left (entropy h hx h1) hq.le
  linarith

end IsResponse

/-- The response, continued by its value `0` at `0`. -/
noncomputable def ext (g : ℝ → ℝ) (x : ℝ) : ℝ := g (max x 0)

section

variable {g : ℝ → ℝ} {r : ℝ}

theorem ext_eq {x : ℝ} (hx : 0 ≤ x) : ext g x = g x := by rw [ext, max_eq_left hx]

theorem IsResponse.ext_nonneg (h : IsResponse g r) (x : ℝ) : 0 ≤ ext g x := h.nonneg (le_max_right _ _)

theorem IsResponse.ext_lip (h : IsResponse g r) (x y : ℝ) : |ext g x - ext g y| ≤ r * |x - y| := by
  have key : ∀ x y : ℝ, x ≤ y → |ext g x - ext g y| ≤ r * |x - y| := fun x y hxy => by
    have h1 : max x 0 ≤ max y 0 := max_le_max_right 0 hxy
    obtain ⟨h2, h3⟩ := h.lipschitz (le_max_right x 0) h1
    have h4 : max y 0 - max x 0 ≤ y - x := by
      rcases le_total x 0 with h5 | h5 <;> rcases le_total y 0 with h6 | h6 <;> simp [h5, h6] <;> linarith
    rw [abs_sub_comm, abs_sub_comm x y, ext, ext, abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact h3.trans (mul_le_mul_of_nonneg_left h4 h.slope_pos.le)
  rcases le_total x y with hxy | hxy
  · exact key x y hxy
  · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x hxy

theorem IsResponse.ext_measurable (h : IsResponse g r) : Measurable (ext g) :=
  Monotone.measurable fun _ _ hxy => h.mono (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hxy)

theorem IsResponse.ext_uniformContinuous (h : IsResponse g r) : UniformContinuous (ext g) := by
  refine LipschitzWith.uniformContinuous (K := Real.toNNReal r) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal r h.slope_pos.le]
  exact h.ext_lip x y

end

end SIRS.InfectionResponse
