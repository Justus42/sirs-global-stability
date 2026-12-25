module

public import SIRS.FatalNetwork.Main

@[expose] public section

/-!
# The immune in another unit

Let `f i ≥ 0` and `0 < k i ≤ 1` with `k i * ν i = ν i - f i`. If the immune of city `i` are counted as `k i * z i`, the city
satisfies the equations of a city with the birth and death rate `μ i + f i`, the vaccination rate `ν i - f i`, the rate
`δ i / k i` of losing immunity, the recovery rates `k i * κ i` and `k i * γ i`, and other additional death rates
(`Params.shift`). The size of a city is measured in new units, so that all numbers get a further factor `c i`, and the
infection rates are divided by it. `R0` and the vector field stay the same up to these units.

`Shift`: conditions under which the new rates are admissible. `Shift.thresholdLaw`, `Shift.extinction`: what is true
for the new rates is true for the old ones.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.Params

variable {ι : Type*} (P : Params ι) (f k : ι → ℝ)

/-- The susceptible newborn, and `k i` times the vaccinated newborn, as a fraction of all newborn. -/
def births (i : ι) : ℝ := 1 - P.p i + k i * P.p i

/-- The factor of the units. -/
noncomputable def unit (i : ι) : ℝ := (1 + f i / P.μ i) / P.births k i

/-- The rates of the new model. -/
noncomputable def shift : Params ι where
  WA := Matrix.of fun i j => P.WA i j / P.unit f k j
  WI := Matrix.of fun i j => P.WI i j / P.unit f k j
  α := P.α
  κ i := k i * P.κ i
  γ i := k i * P.γ i
  δ i := P.δ i / k i
  ν i := P.ν i - f i
  μ i := P.μ i + f i
  p i := k i * P.p i / P.births k i
  dA i := P.dA i - f i + (1 - k i) * P.κ i
  dY i := P.dY i - f i + (1 - k i) * P.γ i
  dZ i := P.δ i + P.dZ i - f i - P.δ i / k i

/-- The change of coordinates. -/
noncomputable def toShift (s : State ι) : State ι :=
  (fun i => P.unit f k i * s.x i, fun i => P.unit f k i * s.a i, fun i => P.unit f k i * s.y i,
    fun i => P.unit f k i * (k i * s.z i))

/-- The inverse change of coordinates. -/
noncomputable def ofShift (s : State ι) : State ι :=
  (fun i => s.x i / P.unit f k i, fun i => s.a i / P.unit f k i, fun i => s.y i / P.unit f k i,
    fun i => s.z i / P.unit f k i / k i)

/-- Conditions for `f` and `k`. -/
structure Shift : Prop where
  f_nonneg : ∀ i, 0 ≤ f i
  k_pos : ∀ i, 0 < k i
  k_le_one : ∀ i, k i ≤ 1
  vaccination : ∀ i, k i * P.ν i = P.ν i - f i
  immune : ∀ i, P.δ i / k i ≤ P.δ i + P.dZ i - f i
  le_dA : ∀ i, f i ≤ P.dA i
  le_dY : ∀ i, f i ≤ P.dY i
  closed : ∀ i, P.μ i = 0 → k i = 1

variable {P f k}

namespace Shift

variable (hS : P.Shift f k) (hP : P.Valid)

include hS hP

theorem births_pos (i : ι) : 0 < P.births k i := by
  rcases (hP.p_nonneg i).eq_or_lt with h | h
  · rw [births, ← h]; norm_num
  · have := mul_pos (hS.k_pos i) h
    have := hP.p_le_one i
    unfold births; linarith

theorem f_closed {i : ι} (h : P.μ i = 0) : f i = 0 :=
  le_antisymm ((hS.le_dA i).trans (hP.closed i h).1.le) (hS.f_nonneg i)

theorem unit_pos (i : ι) : 0 < P.unit f k i :=
  div_pos (by linarith [div_nonneg (hS.f_nonneg i) (hP.μ_nonneg i)]) (hS.births_pos hP i)

theorem unit_closed {i : ι} (h : P.μ i = 0) : P.unit f k i = 1 := by
  rw [unit, births, hS.f_closed hP h, hS.closed i h]; simp

/-- The births in the new units. -/
theorem unit_mul (i : ι) : P.unit f k i * P.μ i * P.births k i = P.μ i + f i := by
  have h1 := (hS.births_pos hP i).ne'
  rcases eq_or_ne (P.μ i) 0 with h | h
  · rw [h, hS.f_closed hP h]; ring
  · rw [unit]; field_simp

theorem birth_x (i : ι) : (P.μ i + f i) * (1 - k i * P.p i / P.births k i) = P.unit f k i * (P.μ i * (1 - P.p i)) := by
  have h1 := (hS.births_pos hP i).ne'
  rw [← hS.unit_mul hP i]
  field_simp
  unfold births; ring

theorem birth_z (i : ι) : (P.μ i + f i) * (k i * P.p i / P.births k i) = P.unit f k i * (k i * (P.μ i * P.p i)) := by
  have h1 := (hS.births_pos hP i).ne'
  rw [← hS.unit_mul hP i]
  field_simp

theorem valid : (P.shift f k).Valid where
  WA_nonneg i j := div_nonneg (hP.WA_nonneg i j) (hS.unit_pos hP j).le
  WI_nonneg i j := div_nonneg (hP.WI_nonneg i j) (hS.unit_pos hP j).le
  irreducible := TwoStage.isIrreducible_of_pos hP.irreducible
    (fun i j => add_nonneg (div_nonneg (hP.WA_nonneg i j) (hS.unit_pos hP j).le)
      (div_nonneg (hP.WI_nonneg i j) (hS.unit_pos hP j).le)) fun i j h => by
        change 0 < P.WA i j / P.unit f k j + P.WI i j / P.unit f k j
        rw [← add_div]
        exact div_pos h (hS.unit_pos hP j)
  α_pos := hP.α_pos
  κ_nonneg i := mul_nonneg (hS.k_pos i).le (hP.κ_nonneg i)
  γ_nonneg i := mul_nonneg (hS.k_pos i).le (hP.γ_nonneg i)
  δ_nonneg i := div_nonneg (hP.δ_nonneg i) (hS.k_pos i).le
  ν_nonneg i := (mul_nonneg (hS.k_pos i).le (hP.ν_nonneg i)).trans (hS.vaccination i).le
  μ_nonneg i := add_nonneg (hP.μ_nonneg i) (hS.f_nonneg i)
  p_nonneg i := div_nonneg (mul_nonneg (hS.k_pos i).le (hP.p_nonneg i)) (hS.births_pos hP i).le
  p_le_one i := (div_le_one (hS.births_pos hP i)).2 (by have := hP.p_le_one i; unfold births; linarith)
  dA_nonneg i := by
    have h1 := hS.le_dA i
    have h2 := mul_nonneg (sub_nonneg.2 (hS.k_le_one i)) (hP.κ_nonneg i)
    change 0 ≤ P.dA i - f i + (1 - k i) * P.κ i
    linarith
  dY_nonneg i := by
    have h1 := hS.le_dY i
    have h2 := mul_nonneg (sub_nonneg.2 (hS.k_le_one i)) (hP.γ_nonneg i)
    change 0 ≤ P.dY i - f i + (1 - k i) * P.γ i
    linarith
  dZ_nonneg i := by
    have h1 := hS.immune i
    change 0 ≤ P.δ i + P.dZ i - f i - P.δ i / k i
    linarith
  γμ_pos i := by
    change 0 < k i * P.γ i + (P.μ i + f i)
    have h1 := hS.f_nonneg i
    have h2 := mul_nonneg (hS.k_pos i).le (hP.γ_nonneg i)
    rcases (hP.μ_nonneg i).eq_or_lt with h | h
    · have h3 := hP.γμ_pos i
      rw [← h, add_zero] at h3
      have := mul_pos (hS.k_pos i) h3
      linarith
    · linarith
  δμ_pos i := by
    change 0 < P.δ i / k i + (P.μ i + f i) * (1 - k i * P.p i / P.births k i)
    rw [hS.birth_x hP i]
    have h1 := div_nonneg (hP.δ_nonneg i) (hS.k_pos i).le
    have h2 := mul_nonneg (hP.μ_nonneg i) (sub_nonneg.2 (hP.p_le_one i))
    have h3 := mul_nonneg (hS.unit_pos hP i).le h2
    rcases h2.eq_or_lt with h | h
    · have h4 := hP.δμ_pos i
      rw [← h, add_zero] at h4
      have := div_pos h4 (hS.k_pos i)
      linarith
    · have := mul_pos (hS.unit_pos hP i) h
      linarith
  closed i h := by
    have h0 : P.μ i + f i = 0 := h
    have h1 : P.μ i = 0 := le_antisymm (by linarith [hS.f_nonneg i]) (hP.μ_nonneg i)
    obtain ⟨h2, h3, h4⟩ := hP.closed i h1
    refine ⟨?_, ?_, ?_⟩
    · change P.dA i - f i + (1 - k i) * P.κ i = 0
      rw [h2, hS.f_closed hP h1, hS.closed i h1]; ring
    · change P.dY i - f i + (1 - k i) * P.γ i = 0
      rw [h3, hS.f_closed hP h1, hS.closed i h1]; ring
    · change P.δ i + P.dZ i - f i - P.δ i / k i = 0
      rw [h4, hS.f_closed hP h1, hS.closed i h1]; ring

theorem ofShift_toShift (s : State ι) : P.ofShift f k (P.toShift f k s) = s := State.ext' fun i => by
  have h1 := (hS.unit_pos hP i).ne'
  have h2 := (hS.k_pos i).ne'
  exact ⟨mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h1, by
    change P.unit f k i * (k i * s.z i) / P.unit f k i / k i = _
    rw [mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h2]⟩

theorem toShift_ofShift (s : State ι) : P.toShift f k (P.ofShift f k s) = s := State.ext' fun i => by
  have h1 := (hS.unit_pos hP i).ne'
  have h2 := (hS.k_pos i).ne'
  exact ⟨mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h1, by
    change P.unit f k i * (k i * (s.z i / P.unit f k i / k i)) = _
    rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h1]⟩

variable [Fintype ι]

theorem force_toShift (s : State ι) (i : ι) : (P.shift f k).force (P.toShift f k s) i = P.force s i :=
  Finset.sum_congr rfl fun j _ => by
    have h1 := (hS.unit_pos hP j).ne'
    change P.WA i j / P.unit f k j * (P.unit f k j * s.a j) + P.WI i j / P.unit f k j * (P.unit f k j * s.y j) = _
    field_simp

/-- The vector fields of the two models. -/
theorem field_toShift (s : State ι) (i : ι) :
    ((P.shift f k).field (P.toShift f k s)).x i = P.unit f k i * (P.field s).x i ∧
    ((P.shift f k).field (P.toShift f k s)).a i = P.unit f k i * (P.field s).a i ∧
    ((P.shift f k).field (P.toShift f k s)).y i = P.unit f k i * (P.field s).y i ∧
    ((P.shift f k).field (P.toShift f k s)).z i = P.unit f k i * (k i * (P.field s).z i) := by
  have h1 := hS.birth_x hP i
  have h2 := hS.birth_z hP i
  have h3 := hS.vaccination i
  have h4 : P.δ i / k i * k i = P.δ i := div_mul_cancel₀ _ (hS.k_pos i).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (P.μ i + f i) * (1 - k i * P.p i / P.births k i) - (P.μ i + f i) * (P.unit f k i * s.x i)
      + P.δ i / k i * (P.unit f k i * (k i * s.z i)) - (P.ν i - f i) * (P.unit f k i * s.x i)
      - P.unit f k i * s.x i * (P.shift f k).force (P.toShift f k s) i
      = P.unit f k i * (P.μ i * (1 - P.p i) - P.μ i * s.x i + P.δ i * s.z i - P.ν i * s.x i - s.x i * P.force s i)
    rw [hS.force_toShift hP]
    linear_combination h1 + P.unit f k i * s.z i * h4
  · change P.unit f k i * s.x i * (P.shift f k).force (P.toShift f k s) i
      - (P.α i + k i * P.κ i + (P.μ i + f i) + (P.dA i - f i + (1 - k i) * P.κ i)) * (P.unit f k i * s.a i)
      = P.unit f k i * (s.x i * P.force s i - (P.α i + P.κ i + P.μ i + P.dA i) * s.a i)
    rw [hS.force_toShift hP]; ring
  · change P.α i * (P.unit f k i * s.a i)
      - (k i * P.γ i + (P.μ i + f i) + (P.dY i - f i + (1 - k i) * P.γ i)) * (P.unit f k i * s.y i)
      = P.unit f k i * (P.α i * s.a i - (P.γ i + P.μ i + P.dY i) * s.y i)
    ring
  · change (P.μ i + f i) * (k i * P.p i / P.births k i) + k i * P.κ i * (P.unit f k i * s.a i)
      + k i * P.γ i * (P.unit f k i * s.y i) + (P.ν i - f i) * (P.unit f k i * s.x i)
      - (P.δ i / k i + (P.μ i + f i) + (P.δ i + P.dZ i - f i - P.δ i / k i)) * (P.unit f k i * (k i * s.z i))
      = P.unit f k i * (k i * (P.μ i * P.p i + P.κ i * s.a i + P.γ i * s.y i + P.ν i * s.x i
        - (P.δ i + P.μ i + P.dZ i) * s.z i))
    linear_combination h2 - P.unit f k i * s.x i * h3

/-- **The change of coordinates.** -/
theorem conj : Conj P.field (P.shift f k).field P.admissible P.infected (P.shift f k).admissible (P.shift f k).infected
    (P.toShift f k) (P.ofShift f k) where
  cont := by unfold toShift; fun_prop
  cont' := by unfold ofShift; fun_prop
  left := hS.ofShift_toShift hP
  right := hS.toShift_ofShift hP
  solves u hu t ht := by
    refine Valid.hasDerivWithinAt_state fun i => ?_
    obtain ⟨k1, k2, k3, k4⟩ := hS.field_toShift hP (u t) i
    exact ⟨((State.deriv_x (hu t ht) i).const_mul _).congr_deriv k1.symm,
      ((State.deriv_a (hu t ht) i).const_mul _).congr_deriv k2.symm,
      ((State.deriv_y (hu t ht) i).const_mul _).congr_deriv k3.symm,
      (((State.deriv_z (hu t ht) i).const_mul (k i)).const_mul _).congr_deriv k4.symm⟩
  solves' u hu t ht := by
    refine Valid.hasDerivWithinAt_state fun i => ?_
    obtain ⟨k1, k2, k3, k4⟩ := hS.field_toShift hP (P.ofShift f k (u t)) i
    rw [hS.toShift_ofShift hP] at k1 k2 k3 k4
    have h1 := (hS.unit_pos hP i).ne'
    have h2 := (hS.k_pos i).ne'
    refine ⟨((State.deriv_x (hu t ht) i).div_const _).congr_deriv ?_, ((State.deriv_a (hu t ht) i).div_const _).congr_deriv ?_,
      ((State.deriv_y (hu t ht) i).div_const _).congr_deriv ?_,
      (((State.deriv_z (hu t ht) i).div_const _).div_const (k i)).congr_deriv ?_⟩
    · rw [k1, mul_div_cancel_left₀ _ h1]
    · rw [k2, mul_div_cancel_left₀ _ h1]
    · rw [k3, mul_div_cancel_left₀ _ h1]
    · rw [k4, mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h2]
  adm s := forall_congr' fun i => by
    have h1 := hS.unit_pos hP i
    have h2 := hS.k_pos i
    change (0 ≤ P.unit f k i * s.x i ∧ 0 ≤ P.unit f k i * s.a i ∧ 0 ≤ P.unit f k i * s.y i ∧
      0 ≤ P.unit f k i * (k i * s.z i) ∧ (P.μ i + f i = 0 →
        P.unit f k i * s.x i + P.unit f k i * s.a i + P.unit f k i * s.y i + P.unit f k i * (k i * s.z i) = 1)) ↔ _
    rw [mul_nonneg_iff_of_pos_left h1, mul_nonneg_iff_of_pos_left h1, mul_nonneg_iff_of_pos_left h1,
      mul_nonneg_iff_of_pos_left h1, mul_nonneg_iff_of_pos_left h2]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    have h3 : P.μ i + f i = 0 ↔ P.μ i = 0 :=
      ⟨fun h => le_antisymm (by linarith [hS.f_nonneg i]) (hP.μ_nonneg i), fun h => by rw [h, hS.f_closed hP h, add_zero]⟩
    rw [h3]
    refine forall_congr' fun hμ => ?_
    rw [hS.unit_closed hP hμ, hS.closed i hμ]
    simp only [one_mul]
  inf s := exists_congr fun i => by
    have h1 := hS.unit_pos hP i
    change (P.unit f k i * s.a i ≠ 0 ∨ (P.unit f k i * s.y i ≠ 0 ∧ ∃ l, 0 < P.WI l i / P.unit f k i)) ↔ _
    simp only [ne_eq, mul_eq_zero, h1.ne', false_or, div_pos_iff_of_pos_right h1]

/-- The states without infection correspond to each other. -/
theorem toShift_free : P.toShift f k P.diseaseFree = (P.shift f k).diseaseFree := by
  have hc := hS.conj hP
  have h1 : P.diseaseFree ∈ P.admissible := by
    rw [← hP.conj.adm, hP.toState_free]; exact hP.toNet_valid.free_mem
  have h2 : P.diseaseFree ∉ P.infected := by
    rintro ⟨i, h | h⟩
    · exact h rfl
    · exact h.1 rfl
  have h3 : P.field P.diseaseFree = 0 := by
    have h4 : P.toNet.field P.toNet.free = 0 := by
      have hN := hP.toNet_valid
      refine State.ext' fun i => ?_
      have h5 : P.toNet.force P.toNet.free i = 0 := Finset.sum_eq_zero fun j _ => by
        change P.toNet.WA i j * 0 + P.toNet.WI i j * 0 = 0
        ring
      have h6 := hN.x₀_eq i
      have h7 := hN.free_z i
      refine ⟨?_, ?_, ?_, ?_⟩
      · change P.toNet.μ i * (1 - P.toNet.x₀ i) + P.toNet.δ i * P.toNet.free.z i - P.toNet.ν i * P.toNet.x₀ i
          - P.toNet.x₀ i * P.toNet.force P.toNet.free i = 0
        rw [h5]; linarith
      · change P.toNet.x₀ i * P.toNet.force P.toNet.free i - P.toNet.r i * 0 = 0
        rw [h5]; ring
      · change P.toNet.α i * 0 - P.toNet.g i * 0 = 0
        ring
      · change P.toNet.κ i * 0 + P.toNet.γ i * 0 + P.toNet.ν i * P.toNet.x₀ i - P.toNet.e i * P.toNet.free.z i = 0
        rw [h7]; ring
    have h5 := hP.conj.symm.zero h4
    rwa [← hP.toState_free, hP.ofState_toState] at h5
  have hP' := hS.valid hP
  have h4 : Tendsto (fun _ : ℝ => P.toShift f k P.diseaseFree) atTop (𝓝 (P.shift f k).diseaseFree) := by
    refine hP'.conj.tendsto ?_
    rw [hP'.toState_free]
    exact hP'.toNet_valid.tendsto_of_not_infected (hP'.conj.solves _ (solves_const (hc.zero h3)))
      ((hP'.conj.adm _).2 ((hc.adm _).2 h1)) fun h => h2 ((hc.inf _).1 ((hP'.conj.inf _).1 h))
  exact tendsto_nhds_unique tendsto_const_nhds h4

/-- **The basic reproduction number is the same.** -/
theorem R0_eq [DecidableEq ι] : (P.shift f k).R0 = P.R0 := by
  have hc : ∀ i, (P.unit f k i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hS.unit_pos hP i).ne'
  let D : (Matrix ι ι ℂ)ˣ :=
    { val := Matrix.diagonal fun i => (P.unit f k i : ℂ)
      inv := Matrix.diagonal fun i => (P.unit f k i : ℂ)⁻¹
      val_inv := by simp [Matrix.diagonal_mul_diagonal, hc]
      inv_val := by simp [Matrix.diagonal_mul_diagonal, hc] }
  have h1 : ∀ i j, (P.shift f k).nextGen i j = P.unit f k i * P.nextGen i j * (P.unit f k j)⁻¹ := fun i j => by
    have k0 : (P.shift f k).x₀ i = P.unit f k i * P.x₀ i :=
      (congrArg (fun s : State ι => s.x i) (hS.toShift_free hP)).symm
    have k1 : P.α j + k j * P.κ j + (P.μ j + f j) + (P.dA j - f j + (1 - k j) * P.κ j) = P.α j + P.κ j + P.μ j + P.dA j := by
      ring
    have k2 : k j * P.γ j + (P.μ j + f j) + (P.dY j - f j + (1 - k j) * P.γ j) = P.γ j + P.μ j + P.dY j := by ring
    change (P.shift f k).x₀ i * (P.WA i j / P.unit f k j / (P.α j + k j * P.κ j + (P.μ j + f j) + (P.dA j - f j + (1 - k j) * P.κ j))
      + P.WI i j / P.unit f k j * P.α j / ((P.α j + k j * P.κ j + (P.μ j + f j) + (P.dA j - f j + (1 - k j) * P.κ j))
        * (k j * P.γ j + (P.μ j + f j) + (P.dY j - f j + (1 - k j) * P.γ j))))
      = P.unit f k i * (P.x₀ i * (P.WA i j / (P.α j + P.κ j + P.μ j + P.dA j)
        + P.WI i j * P.α j / ((P.α j + P.κ j + P.μ j + P.dA j) * (P.γ j + P.μ j + P.dY j)))) * (P.unit f k j)⁻¹
    rw [k0, k1, k2]
    ring
  have h : (P.shift f k).nextGen.map (algebraMap ℝ ℂ)
      = D * (P.nextGen.map (algebraMap ℝ ℂ)) * (D⁻¹ : (Matrix ι ι ℂ)ˣ) := by
    ext i j
    change _ = (Matrix.diagonal (fun i => (P.unit f k i : ℂ)) * (P.nextGen.map (algebraMap ℝ ℂ))
      * Matrix.diagonal fun i => (P.unit f k i : ℂ)⁻¹) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.map_apply, h1, Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [R0, R0, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, h, spectrum.units_conjugate]

/-- **Extinction carries over.** -/
theorem extinction (h : StableIn (P.shift f k).field (P.shift f k).admissible (P.shift f k).diseaseFree ∧
    ∀ u : ℝ → State ι, Solves (P.shift f k).field u → u 0 ∈ (P.shift f k).admissible →
      Tendsto u atTop (𝓝 (P.shift f k).diseaseFree)) :
    StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ P.admissible → Tendsto u atTop (𝓝 P.diseaseFree) := by
  have hc := hS.conj hP
  rw [← hS.toShift_free hP] at h
  exact ⟨hc.stable h.1, fun u hu h0 => hc.tendsto (h.2 _ (hc.solves u hu) ((hc.adm _).2 h0))⟩

/-- **The whole threshold behaviour carries over.** -/
theorem thresholdLaw [DecidableEq ι] (h : ThresholdLaw (P.shift f k).field (P.shift f k).admissible (P.shift f k).infected
    (P.shift f k).diseaseFree (P.shift f k).R0) :
    ThresholdLaw P.field P.admissible P.infected P.diseaseFree P.R0 := by
  have hc := hS.conj hP
  rw [hS.R0_eq hP] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun s hs => hc.solutions (h1 _ ((hc.adm s).2 hs)), fun hR => ⟨fun e h4 h5 h6 =>
    (h2 hR).1 _ ((hc.adm e).2 h4) ((hc.inf e).2 h5) (hc.zero h6), hS.extinction hP (h2 hR).2⟩, fun hR => ?_⟩
  obtain ⟨k1, k2, e, he, hI, h0, huniq, k3, k4⟩ := h3 hR
  rw [← hS.toShift_free hP] at k1 k2
  refine ⟨fun h => k1 (hc.symm.stable (by rwa [hS.ofShift_toShift hP])), fun u hu h4 h5 => hc.tendsto
    (k2 _ (hc.solves u hu) ((hc.adm _).2 h4) fun h => h5 ((hc.inf _).1 h)), P.ofShift f k e, (hc.symm.adm e).2 he,
    (hc.symm.inf e).2 hI, hc.symm.zero h0, fun e' h4 h5 h6 => ?_, ?_, fun u hu h4 h5 => ?_⟩
  · rw [← huniq _ ((hc.adm e').2 h4) ((hc.inf e').2 h5) (hc.zero h6), hS.ofShift_toShift hP]
  · exact hc.stable (by rwa [hS.toShift_ofShift hP])
  · refine hc.tendsto ?_
    rw [hS.toShift_ofShift hP]
    exact k4 _ (hc.solves u hu) ((hc.adm _).2 h4) ((hc.inf _).2 h5)

end Shift

end SIRS.FatalNetwork.Params
