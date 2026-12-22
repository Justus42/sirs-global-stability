module

public import SIRS.Lyapunov

@[expose] public section

/-!
# One city: `V` decreases (positive control)

This special case is known. It serves to test the definitions and the checks.
-/

namespace SIRS

variable {ι : Type*} [Fintype ι] [Unique ι]

/-- The weights `a = 1/x*`, `b = δ/(x* γ)`, `c = 1`. -/
noncomputable def oneCityWeights (P : Params ι) (e : State ι) : Weights ι where
  a i := 1 / e.x i
  b i := P.δ i / (e.x i * P.γ i)
  c _ := 1

omit [Unique ι] in
theorem oneCityWeights_pos {P : Params ι} (hP : P.Valid) {e : State ι} (he : P.IsEndemic e) :
    (oneCityWeights P e).Pos where
  a_pos i := one_div_pos.2 (he.x_pos hP i)
  b_pos i := div_pos (hP.δ_pos i) (mul_pos (he.x_pos hP i) (hP.γ_pos i))
  c_pos _ := one_pos

/-- For one city, `V'` is minus a sum of two squares with nonnegative factors. -/
theorem oneCity_Vdot {P : Params ι} (hP : P.Valid) {e : State ι} (he : P.IsEndemic e)
    {s : State ι} (hs : 0 < s.y default) :
    Vdot P (oneCityWeights P e) e s =
      -(P.W default default * s.y default / e.x default * (s.x default - e.x default) ^ 2)
      - P.δ default * (P.γ default + P.δ default) / (P.γ default * e.x default)
        * (s.z default - e.z default) ^ 2 := by
  have hx := (he.x_pos hP default).ne'
  have hy := he.y_pos hP default
  have hγ := (hP.γ_pos default).ne'
  have h1 := he.dy_eq_zero default
  have h2 := he.dz_eq_zero default
  simp only [Params.dy, Params.dz, Fintype.sum_unique] at h1 h2
  -- the equilibrium equations: `W x* = γ` and `γ y* = δ z*`
  have hW : P.W default default * e.x default = P.γ default :=
    mul_right_cancel₀ hy.ne' (by linarith)
  have hsx : s.y default = 1 - s.x default - s.z default := by
    linarith [s.x_add_y_add_z default]
  have hex : e.y default = 1 - e.x default - e.z default := by
    linarith [e.x_add_y_add_z default]
  have hz := (he.z_pos hP default).ne'
  have hWe : P.W default default = P.γ default / e.x default := by rw [eq_div_iff hx, hW]
  have hδe : P.δ default = P.γ default * (1 - e.x default - e.z default) / e.z default := by
    rw [eq_div_iff hz, ← hex]; linarith
  simp only [Vdot, oneCityWeights, Params.dy, Params.dz, Fintype.sum_unique]
  rw [hex, hWe, hδe]
  have hs' := hs.ne'
  have hsz : s.z default = 1 - s.x default - s.y default := by linarith
  rw [hsz]
  field_simp
  ring

/-- **One city:** `V` strictly decreases away from the endemic equilibrium. -/
theorem oneCity_strictlyDecreasing {P : Params ι} (hP : P.Valid) {e : State ι}
    (he : P.IsEndemic e) : VStrictlyDecreasing P (oneCityWeights P e) e := by
  intro s _ hy hne
  rw [oneCity_Vdot hP he (hy default)]
  have hx := he.x_pos hP default
  have hγ := hP.γ_pos default
  have hδ := hP.δ_pos default
  have hs := hy default
  have hW : 0 < P.W default default := by
    have h1 := he.dy_eq_zero default
    simp only [Params.dy, Fintype.sum_unique] at h1
    have h2 := mul_pos hγ (he.y_pos hP default)
    refine (hP.irreducible.nonneg _ _).lt_of_ne' fun h => ?_
    simp only [h, zero_mul, mul_zero] at h1
    linarith
  have hor : s.x default ≠ e.x default ∨ s.z default ≠ e.z default := by
    by_contra! hall
    refine hne (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have := s.x_add_y_add_z default
      have := e.x_add_y_add_z default
      rw [Unique.eq_default i]
      change s.y default = e.y default
      linarith
    · rw [Unique.eq_default i]
      exact hall.2
  have hA : 0 < P.W default default * s.y default / e.x default := by positivity
  have hB : 0 < P.δ default * (P.γ default + P.δ default) / (P.γ default * e.x default) := by
    positivity
  rcases hor with h | h
  · have := mul_pos hA (pow_pos (abs_pos.2 (sub_ne_zero.2 h)) 2)
    rw [sq_abs] at this
    have := mul_nonneg hB.le (sq_nonneg (s.z default - e.z default))
    linarith
  · have := mul_pos hB (pow_pos (abs_pos.2 (sub_ne_zero.2 h)) 2)
    rw [sq_abs] at this
    have := mul_nonneg hA.le (sq_nonneg (s.x default - e.x default))
    linarith

/-- **One city:** `V' ≤ 0`. -/
theorem oneCity_nonincreasing {P : Params ι} (hP : P.Valid) {e : State ι}
    (he : P.IsEndemic e) : VNonincreasing P (oneCityWeights P e) e := by
  intro s hs hy
  rcases eq_or_ne s e with rfl | hne
  · rw [oneCity_Vdot hP he (hy default)]
    simp
  · exact (oneCity_strictlyDecreasing hP he s hs hy hne).le

/-- **One city:** the classical form of `V` works. -/
theorem oneCity_hasLyapunovWeights {P : Params ι} (hP : P.Valid) : HasLyapunovWeights P :=
  fun e he => ⟨oneCityWeights P e, oneCityWeights_pos hP he, oneCity_nonincreasing hP he⟩

/-- **One city:** `R0 = W / γ`, as expected. -/
theorem oneCity_R0 [DecidableEq ι] {P : Params ι} (hP : P.Valid) :
    P.R0 = ENNReal.ofReal (P.W default default / P.γ default) := by
  have hq : 0 ≤ P.W default default / P.γ default :=
    div_nonneg (hP.irreducible.nonneg _ _) (hP.γ_pos _).le
  have hM : (Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map (algebraMap ℝ ℂ) =
      algebraMap ℂ (Matrix ι ι ℂ) ((P.W default default / P.γ default : ℝ) : ℂ) := by
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j]
    simp [Matrix.algebraMap_matrix_apply, div_eq_inv_mul]
  rw [Params.R0, hM, spectralRadius_eq_of_unital, spectrum.scalar_eq]
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hq]

end SIRS
