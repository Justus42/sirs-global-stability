module

public import SIRS.FatalNetwork.Transfer
public import SIRS.FatalNetwork.NetEquilibrium

@[expose] public section

/-!
# Vaccination of the newborn

If the fraction `p i` of the newborn is vaccinated, city `i` has at least `zm i = μ i * p i / e i` immune people in the long
run. With `x i = σ i * x' i`, `a i = σ i * a' i`, `y i = σ i * y' i`, `z i = σ i * z' i + zm i` and
`σ i = 1 - p i * (μ i + dZ i) / e i` the new numbers follow the model without vaccination of the newborn, where the
infection rates are multiplied by `σ`. Only the bound `0 ≤ z i` turns into `-zm i / σ i ≤ z' i`.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.Params

variable {ι : Type*} (P : Params ι)

/-- The rate of leaving the immune. -/
def e (i : ι) : ℝ := P.δ i + P.μ i + P.dZ i

/-- The immune that come from the newborn in the long run. -/
noncomputable def zm (i : ι) : ℝ := P.μ i * P.p i / P.e i

/-- The factor. -/
noncomputable def σ (i : ι) : ℝ := (P.e i - P.p i * (P.μ i + P.dZ i)) / P.e i

/-- The model without vaccination of the newborn. -/
noncomputable def toNet : Net ι where
  WA := Matrix.of fun i j => P.WA i j * P.σ j
  WI := Matrix.of fun i j => P.WI i j * P.σ j
  α := P.α
  κ := P.κ
  γ := P.γ
  δ := P.δ
  ν := P.ν
  μ := P.μ
  dA := P.dA
  dY := P.dY
  dZ := P.dZ
  ζ i := P.zm i / P.σ i

/-- The change of coordinates. -/
noncomputable def toState (s : State ι) : State ι :=
  (fun i => s.x i / P.σ i, fun i => s.a i / P.σ i, fun i => s.y i / P.σ i, fun i => (s.z i - P.zm i) / P.σ i)

/-- The inverse change of coordinates. -/
noncomputable def ofState (s : State ι) : State ι :=
  (fun i => P.σ i * s.x i, fun i => P.σ i * s.a i, fun i => P.σ i * s.y i, fun i => P.σ i * s.z i + P.zm i)

variable {P}

namespace Valid

variable (hP : P.Valid)

include hP

theorem e_pos (i : ι) : 0 < P.e i := by
  have h1 := hP.δμ_pos i
  have h2 := mul_nonneg (hP.μ_nonneg i) (hP.p_nonneg i)
  have h3 := hP.dZ_nonneg i
  unfold e; linarith

theorem num_pos (i : ι) : 0 < P.e i - P.p i * (P.μ i + P.dZ i) := by
  have h1 := hP.δμ_pos i
  have h2 := mul_nonneg (sub_nonneg.2 (hP.p_le_one i)) (hP.dZ_nonneg i)
  unfold e; linarith

theorem σ_pos (i : ι) : 0 < P.σ i := div_pos (hP.num_pos i) (hP.e_pos i)

theorem σ_mul (i : ι) : P.σ i * P.e i = P.e i - P.p i * (P.μ i + P.dZ i) := div_mul_cancel₀ _ (hP.e_pos i).ne'

theorem zm_mul (i : ι) : P.zm i * P.e i = P.μ i * P.p i := div_mul_cancel₀ _ (hP.e_pos i).ne'

/-- The births of the susceptible in the new coordinates. -/
theorem birth (i : ι) : P.μ i * (1 - P.p i) + P.δ i * P.zm i = P.μ i * P.σ i := by
  refine mul_right_cancel₀ (hP.e_pos i).ne' ?_
  have h1 := hP.σ_mul i
  have h2 := hP.zm_mul i
  unfold e at *
  linear_combination P.δ i * h2 - P.μ i * h1

theorem of_closed {i : ι} (h : P.μ i = 0) : P.σ i = 1 ∧ P.zm i = 0 := by
  have h1 := (hP.closed i h).2.2
  have h2 := (hP.e_pos i).ne'
  exact ⟨by rw [σ, h, h1, add_zero, mul_zero, sub_zero, div_self h2], by rw [zm, h, zero_mul, zero_div]⟩

theorem toNet_valid : P.toNet.Valid where
  WA_nonneg i j := mul_nonneg (hP.WA_nonneg i j) (hP.σ_pos j).le
  WI_nonneg i j := mul_nonneg (hP.WI_nonneg i j) (hP.σ_pos j).le
  irreducible := TwoStage.isIrreducible_of_pos hP.irreducible
    (fun i j => add_nonneg (mul_nonneg (hP.WA_nonneg i j) (hP.σ_pos j).le)
      (mul_nonneg (hP.WI_nonneg i j) (hP.σ_pos j).le)) fun i j h => by
        change 0 < P.WA i j * P.σ j + P.WI i j * P.σ j
        rw [← add_mul]
        exact mul_pos h (hP.σ_pos j)
  α_pos := hP.α_pos
  κ_nonneg := hP.κ_nonneg
  γ_nonneg := hP.γ_nonneg
  δ_nonneg := hP.δ_nonneg
  ν_nonneg := hP.ν_nonneg
  μ_nonneg := hP.μ_nonneg
  dA_nonneg := hP.dA_nonneg
  dY_nonneg := hP.dY_nonneg
  dZ_nonneg := hP.dZ_nonneg
  ζ_nonneg i := div_nonneg (div_nonneg (mul_nonneg (hP.μ_nonneg i) (hP.p_nonneg i)) (hP.e_pos i).le) (hP.σ_pos i).le
  ζ_le i := by
    change P.δ i * (P.zm i / P.σ i) ≤ P.μ i
    rw [mul_div_assoc', div_le_iff₀ (hP.σ_pos i), ← hP.birth i]
    linarith [mul_nonneg (hP.μ_nonneg i) (sub_nonneg.2 (hP.p_le_one i))]
  γμ_pos := hP.γμ_pos
  δμ_pos i := by
    have := hP.δμ_pos i
    have := mul_nonneg (hP.μ_nonneg i) (hP.p_nonneg i)
    change 0 < P.δ i + P.μ i
    linarith
  closed := hP.closed

variable [Fintype ι]

omit hP in
theorem force_ofState (s : State ι) (i : ι) : P.force (P.ofState s) i = P.toNet.force s i :=
  Finset.sum_congr rfl fun j _ => by
    change P.WA i j * (P.σ j * s.a j) + P.WI i j * (P.σ j * s.y j) = P.WA i j * P.σ j * s.a j + P.WI i j * P.σ j * s.y j
    ring

omit [Fintype ι] in
theorem ofState_toState (s : State ι) : P.ofState (P.toState s) = s := State.ext' fun i => by
  have h := (hP.σ_pos i).ne'
  exact ⟨mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, by
    change P.σ i * ((s.z i - P.zm i) / P.σ i) + P.zm i = _
    rw [mul_div_cancel₀ _ h, sub_add_cancel]⟩

omit [Fintype ι] in
theorem toState_ofState (s : State ι) : P.toState (P.ofState s) = s := State.ext' fun i => by
  have h := (hP.σ_pos i).ne'
  exact ⟨mul_div_cancel_left₀ _ h, mul_div_cancel_left₀ _ h, mul_div_cancel_left₀ _ h, by
    change (P.σ i * s.z i + P.zm i - P.zm i) / P.σ i = _
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ h]⟩

/-- The vector fields of the two models. -/
theorem field_ofState (s : State ι) (i : ι) :
    (P.field (P.ofState s)).x i = P.σ i * (P.toNet.field s).x i ∧ (P.field (P.ofState s)).a i = P.σ i * (P.toNet.field s).a i ∧
    (P.field (P.ofState s)).y i = P.σ i * (P.toNet.field s).y i ∧ (P.field (P.ofState s)).z i = P.σ i * (P.toNet.field s).z i := by
  have h1 := hP.birth i
  have h2 := hP.zm_mul i
  refine ⟨?_, ?_, ?_, ?_⟩
  · change P.μ i * (1 - P.p i) - P.μ i * (P.σ i * s.x i) + P.δ i * (P.σ i * s.z i + P.zm i) - P.ν i * (P.σ i * s.x i)
      - P.σ i * s.x i * P.force (P.ofState s) i = P.σ i * (P.μ i * (1 - s.x i) + P.δ i * s.z i - P.ν i * s.x i
        - s.x i * P.toNet.force s i)
    rw [force_ofState]; linear_combination h1
  · change P.σ i * s.x i * P.force (P.ofState s) i - (P.α i + P.κ i + P.μ i + P.dA i) * (P.σ i * s.a i)
      = P.σ i * (s.x i * P.toNet.force s i - (P.α i + P.κ i + P.μ i + P.dA i) * s.a i)
    rw [force_ofState]; ring
  · change P.α i * (P.σ i * s.a i) - (P.γ i + P.μ i + P.dY i) * (P.σ i * s.y i)
      = P.σ i * (P.α i * s.a i - (P.γ i + P.μ i + P.dY i) * s.y i)
    ring
  · change P.μ i * P.p i + P.κ i * (P.σ i * s.a i) + P.γ i * (P.σ i * s.y i) + P.ν i * (P.σ i * s.x i)
      - (P.δ i + P.μ i + P.dZ i) * (P.σ i * s.z i + P.zm i)
      = P.σ i * (P.κ i * s.a i + P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μ i + P.dZ i) * s.z i)
    unfold e at h2
    linear_combination -h2

omit hP in
theorem hasDerivWithinAt_state {u : ℝ → State ι} {u' : State ι} {S : Set ℝ} {t : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun t => (u t).x i) (u'.x i) S t ∧ HasDerivWithinAt (fun t => (u t).a i) (u'.a i) S t ∧
      HasDerivWithinAt (fun t => (u t).y i) (u'.y i) S t ∧ HasDerivWithinAt (fun t => (u t).z i) (u'.z i) S t) :
    HasDerivWithinAt u u' S t :=
  (hasDerivWithinAt_pi.2 fun i => (h i).1).prodMk ((hasDerivWithinAt_pi.2 fun i => (h i).2.1).prodMk
    ((hasDerivWithinAt_pi.2 fun i => (h i).2.2.1).prodMk (hasDerivWithinAt_pi.2 fun i => (h i).2.2.2)))

/-- **The change of coordinates.** -/
theorem conj : Conj P.field P.toNet.field P.admissible P.infected P.toNet.adm P.toNet.infected P.toState P.ofState where
  cont := by unfold toState; fun_prop
  cont' := by unfold ofState; fun_prop
  left := hP.ofState_toState
  right := hP.toState_ofState
  solves u hu t ht := by
    refine hasDerivWithinAt_state fun i => ?_
    have h1 := hP.field_ofState (P.toState (u t)) i
    rw [hP.ofState_toState] at h1
    have h2 := (hP.σ_pos i).ne'
    obtain ⟨k1, k2, k3, k4⟩ := h1
    refine ⟨((State.deriv_x (hu t ht) i).div_const (P.σ i)).congr_deriv ?_,
      ((State.deriv_a (hu t ht) i).div_const (P.σ i)).congr_deriv ?_,
      ((State.deriv_y (hu t ht) i).div_const (P.σ i)).congr_deriv ?_,
      (((State.deriv_z (hu t ht) i).sub_const (P.zm i)).div_const (P.σ i)).congr_deriv ?_⟩
    · rw [k1, mul_div_cancel_left₀ _ h2]
    · rw [k2, mul_div_cancel_left₀ _ h2]
    · rw [k3, mul_div_cancel_left₀ _ h2]
    · rw [k4, mul_div_cancel_left₀ _ h2]
  solves' u hu t ht := by
    refine hasDerivWithinAt_state fun i => ?_
    obtain ⟨k1, k2, k3, k4⟩ := hP.field_ofState (u t) i
    exact ⟨((State.deriv_x (hu t ht) i).const_mul (P.σ i)).congr_deriv k1.symm,
      ((State.deriv_a (hu t ht) i).const_mul (P.σ i)).congr_deriv k2.symm,
      ((State.deriv_y (hu t ht) i).const_mul (P.σ i)).congr_deriv k3.symm,
      (((State.deriv_z (hu t ht) i).const_mul (P.σ i)).add_const (P.zm i)).congr_deriv k4.symm⟩
  adm s := forall_congr' fun i => by
    have h2 := hP.σ_pos i
    have h3 : ∀ q, 0 ≤ q / P.σ i ↔ 0 ≤ q := fun q => by rw [le_div_iff₀ h2, zero_mul]
    change (0 ≤ s.x i / P.σ i ∧ 0 ≤ s.a i / P.σ i ∧ 0 ≤ s.y i / P.σ i ∧ -(P.zm i / P.σ i) ≤ (s.z i - P.zm i) / P.σ i ∧
      (P.μ i = 0 → s.x i / P.σ i + s.a i / P.σ i + s.y i / P.σ i + (s.z i - P.zm i) / P.σ i = 1)) ↔ _
    rw [← neg_div, div_le_div_iff_of_pos_right h2, le_sub_iff_add_le, neg_add_cancel, h3, h3, h3]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun hμ => ?_
    rw [(hP.of_closed hμ).1, (hP.of_closed hμ).2]
    simp only [div_one, sub_zero]
  inf s := exists_congr fun i => by
    have h2 := (hP.σ_pos i).ne'
    change (s.a i / P.σ i ≠ 0 ∨ (s.y i / P.σ i ≠ 0 ∧ ∃ k, 0 < P.WI k i * P.σ i)) ↔ _
    simp only [ne_eq, div_eq_zero_iff, h2, or_false, mul_pos_iff_of_pos_right (hP.σ_pos i)]

omit [Fintype ι] in
theorem x₀_eq (i : ι) : P.toNet.x₀ i = P.x₀ i / P.σ i := by
  rw [eq_div_iff (hP.σ_pos i).ne']
  by_cases hμ : P.μ i = 0
  · have h1 : P.toNet.x₀ i = P.δ i / (P.δ i + P.ν i) := ite_eq_left hμ
    have h2 : P.x₀ i = P.δ i / (P.δ i + P.ν i) := ite_eq_left hμ
    rw [h1, h2, (hP.of_closed hμ).1, mul_one]
  · have h1 : P.toNet.x₀ i = P.μ i * P.e i / (P.μ i * P.e i + P.ν i * (P.μ i + P.dZ i)) := ite_eq_right hμ
    have h2 : P.x₀ i = P.μ i * (P.e i - P.p i * (P.μ i + P.dZ i)) / (P.μ i * P.e i + P.ν i * (P.μ i + P.dZ i)) :=
      ite_eq_right hμ
    rw [h1, h2, ← hP.σ_mul i, div_mul_eq_mul_div]
    ring

omit [Fintype ι] in
theorem toState_free : P.toState P.diseaseFree = P.toNet.free := State.ext' fun i => by
  have h := (hP.σ_pos i).ne'
  have he := (hP.e_pos i).ne'
  refine ⟨(hP.x₀_eq i).symm, zero_div _, zero_div _, ?_⟩
  change ((P.μ i * P.p i + P.ν i * P.x₀ i) / P.e i - P.zm i) / P.σ i = P.ν i * P.toNet.x₀ i / P.e i
  rw [hP.x₀_eq i, zm]
  field_simp
  ring

/-- **The basic reproduction number is the same.** -/
theorem R0_eq [DecidableEq ι] : P.toNet.R0 = P.R0 := by
  have hg' : ∀ i, (P.σ i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hP.σ_pos i).ne'
  let D : (Matrix ι ι ℂ)ˣ :=
    { val := Matrix.diagonal fun i => (P.σ i : ℂ)
      inv := Matrix.diagonal fun i => (P.σ i : ℂ)⁻¹
      val_inv := by simp [Matrix.diagonal_mul_diagonal, hg']
      inv_val := by simp [Matrix.diagonal_mul_diagonal, hg'] }
  have h1 : ∀ i j, P.nextGen i j = P.σ i * P.toNet.nextGen i j * (P.σ j)⁻¹ := fun i j => by
    have k1 := (hP.σ_pos i).ne'
    have k2 := (hP.σ_pos j).ne'
    have k3 := (hP.toNet_valid.r_pos j).ne'
    have k4 := (hP.toNet_valid.g_pos j).ne'
    change P.x₀ i * (P.WA i j / P.toNet.r j + P.WI i j * P.α j / (P.toNet.r j * P.toNet.g j))
      = P.σ i * (P.toNet.x₀ i * (P.WA i j * P.σ j + P.WI i j * P.σ j * (P.α j / P.toNet.g j)) / P.toNet.r j) * (P.σ j)⁻¹
    rw [hP.x₀_eq i]
    field_simp
  have h : P.nextGen.map (algebraMap ℝ ℂ) = D * (P.toNet.nextGen.map (algebraMap ℝ ℂ)) * (D⁻¹ : (Matrix ι ι ℂ)ˣ) := by
    ext i j
    change _ = (Matrix.diagonal (fun i => (P.σ i : ℂ)) * (P.toNet.nextGen.map (algebraMap ℝ ℂ))
      * Matrix.diagonal fun i => (P.σ i : ℂ)⁻¹) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.map_apply, h1, Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [Net.R0, R0, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, h, spectrum.units_conjugate]

end Valid

end SIRS.FatalNetwork.Params
