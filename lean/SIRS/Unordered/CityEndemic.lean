module

public import SIRS.Unordered.CityFree
public import SIRS.Unordered.Network
public import SIRS.Unordered.Scalar

@[expose] public section

/-!
# Functions for one city near the endemic equilibrium, and under condition (B)

The function is `v = G y + Q / X + U x`, where `G y = y - Y - Y * log (y / Y)`, `Q` is the quadratic function of
`SIRS/Unordered/Quadratic.lean` in the deviations from the equilibrium, and `U` depends on `x` alone.

* `cityV_quadratic`: what has to be shown for `U`;
* `exists_cityV_local`: near the equilibrium `U = 0` works, for all rates;
* `exists_cityV_of_boundB`: under condition (B) there is a suitable `U` for all states.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

/-- An open city and an equilibrium with positive numbers. -/
structure OpenCity (γ δ ν μS μI μR X Y Z : ℝ) : Prop where
  γ_pos : 0 < γ
  δ_pos : 0 < δ
  ν_nonneg : 0 ≤ ν
  μS_pos : 0 < μS
  μI_pos : 0 < μI
  μR_pos : 0 < μR
  X_pos : 0 < X
  Y_pos : 0 < Y
  Z_pos : 0 < Z
  eq_z : γ * Y + ν * X = (δ + μR) * Z
  eq_x : μS + δ * Z - (μS + ν) * X = (γ + μI) * Y

/-- The quadratic part `Q`. -/
noncomputable def quadQ (q m n X N Z : ℝ) : ℝ := X ^ 2 / 2 + (q * N ^ 2 + 2 * m * N * Z + n * Z ^ 2) / 2

/-- The function of one city. -/
noncomputable def quadV (q m n X Y Z : ℝ) (U : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.2.1 - Y - Y * Real.log (p.2.1 / Y))
    + quadQ q m n (p.1 - X) (p.1 - X + (p.2.1 - Y)) (p.2.2 - Z) / X + U p.1

variable {γ δ ν μS μI μR X Y Z E q m n k : ℝ}

/-- `Q'` in terms of the quadratic form of `SIRS/Unordered/Quadratic.lean`. -/
theorem quad_deriv (h : OpenCity γ δ ν μS μI μR X Y Z) (x y z J : ℝ) :
    (x - X + (q * (x - X + (y - Y)) + m * (z - Z))) * (μS * (1 - x) - ν * x + δ * z - J)
        + (q * (x - X + (y - Y)) + m * (z - Z)) * (J - (γ + μI) * y)
        + (m * (x - X + (y - Y)) + n * (z - Z)) * (γ * y + ν * x - (δ + μR) * z)
      = storageForm (μS + ν) (γ + μI) (δ + μR) γ δ ν E q m n (x - X) (x - X + (y - Y)) (z - Z)
        - E * (x - X) ^ 2 - (J - (γ + μI) * Y) * (x - X) := by
  unfold storageForm
  linear_combination ((x - X) + (q * (x - X + (y - Y)) + m * (z - Z))) * h.eq_x
    + (m * (x - X + (y - Y)) + n * (z - Z)) * h.eq_z

/-- **The general form.** The function `U` has the derivative `-φ`. -/
theorem cityV_quadratic (h : OpenCity γ δ ν μS μI μR X Y Z) (hk : 0 < k)
    (hq : ∀ X N Z : ℝ, storageForm (μS + ν) (γ + μI) (δ + μR) γ δ ν E q m n X N Z
      ≤ -(k * (X ^ 2 + N ^ 2 + Z ^ 2))) {U φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0))
    (hU : ∀ x, 0 < x → HasDerivAt U (-φ x) x) {Dom : Set (ℝ × ℝ × ℝ)} {Fs : Set ℝ}
    (hpos : ∀ p ∈ Dom, 0 < p.1 ∧ 0 < p.2.1)
    (hφU : ∀ x y z f : ℝ, (x, y, z) ∈ Dom → f ∈ Fs →
      (γ + μI) * Y * hfun (x / X) ≤ x * f * ((x / X - 1) ^ 2 / (x / X)) + E * X * (x / X - 1) ^ 2
        + φ x * (μS * (1 - x) - ν * x + δ * z - x * f)) :
    ∃ vx vy vz, CityV γ δ ν μS μI μR X Y Z Dom Fs (quadV q m n X Y Z U) vx vy vz := by
  have hX := h.X_pos
  have hY := h.Y_pos
  refine ⟨fun p => (p.1 - X + (q * (p.1 - X + (p.2.1 - Y)) + m * (p.2.2 - Z))) / X - φ p.1,
    fun p => 1 - Y / p.2.1 + (q * (p.1 - X + (p.2.1 - Y)) + m * (p.2.2 - Z)) / X,
    fun p => (m * (p.1 - X + (p.2.1 - Y)) + n * (p.2.2 - Z)) / X, hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn U (Ioi 0) := fun x hx => (hU x hx).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => U p.1) Dom :=
      h1.comp continuous_fst.continuousOn fun p hp => (hpos p hp).1
    have h3 : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.log (p.2.1 / Y)) Dom :=
      ContinuousOn.log (by fun_prop) fun p hp => (div_pos (hpos p hp).2 hY).ne'
    unfold quadV quadQ
    exact ((((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 - Y).continuousOn.sub
      (continuousOn_const.mul h3)).add (Continuous.continuousOn (by fun_prop))).add h2)
  · have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => φ p.1) Dom :=
      hφ.comp continuous_fst.continuousOn fun p hp => (hpos p hp).1
    exact (Continuous.continuousOn (by fun_prop)).sub h2
  · have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => Y / p.2.1) Dom :=
      continuousOn_const.div (Continuous.continuousOn (by fun_prop)) fun p hp => (hpos p hp).2.ne'
    exact (continuousOn_const.sub h2).add (Continuous.continuousOn (by fun_prop))
  · fun_prop
  · intro x y z x' y' z' S t hx hy hz hD
    obtain ⟨x0, y0⟩ := hpos _ hD
    simp only at x0 y0 ⊢
    have dX := hx.sub_const X
    have dY := hy.sub_const Y
    have dZ := hz.sub_const Z
    have dN := dX.add dY
    have dL := (hy.div_const Y).log (div_pos y0 hY).ne'
    have dU := (hU _ x0).comp_hasDerivWithinAt t hx
    have dQ := ((dX.pow 2).div_const 2).add ((((dN.pow 2).const_mul q).add
      ((dN.const_mul (2 * m)).mul dZ)).add ((dZ.pow 2).const_mul n) |>.div_const 2)
    refine (((dY.sub (dL.const_mul Y)).add (dQ.div_const X)).add dU).congr_deriv ?_
    simp only [Pi.add_apply]
    push_cast
    field_simp
    ring
  · intro x y z f hD hf
    obtain ⟨x0, y0⟩ := hpos _ hD
    simp only at x0 y0 ⊢
    have key := quad_deriv (q := q) (m := m) (n := n) (E := E) h x y z (x * f)
    have h1 := hq (x - X) (x - X + (y - Y)) (z - Z)
    have h2 := hφU x y z f hD hf
    obtain ⟨T, hT⟩ : ∃ T, T = storageForm (μS + ν) (γ + μI) (δ + μR) γ δ ν E q m n (x - X)
      (x - X + (y - Y)) (z - Z) := ⟨_, rfl⟩
    rw [← hT] at key h1
    have e1 : ((x - X + (q * (x - X + (y - Y)) + m * (z - Z))) / X - φ x)
          * (μS * (1 - x) - ν * x + δ * z - x * f)
        + (1 - Y / y + (q * (x - X + (y - Y)) + m * (z - Z)) / X) * (x * f - (γ + μI) * y)
        + (m * (x - X + (y - Y)) + n * (z - Z)) / X * (γ * y + ν * x - (δ + μR) * z)
        - ((X - x * Y / y) * f + (γ + μI) * Y * (Real.log (x / X) - y / Y + 1))
        = T / X + ((γ + μI) * Y * hfun (x / X) - x * f * ((x / X - 1) ^ 2 / (x / X))
          - E * X * (x / X - 1) ^ 2 - φ x * (μS * (1 - x) - ν * x + δ * z - x * f)) := by
      have e2 : T / X = ((x - X + (q * (x - X + (y - Y)) + m * (z - Z)))
            * (μS * (1 - x) - ν * x + δ * z - x * f)
          + (q * (x - X + (y - Y)) + m * (z - Z)) * (x * f - (γ + μI) * y)
          + (m * (x - X + (y - Y)) + n * (z - Z)) * (γ * y + ν * x - (δ + μR) * z)
          + E * (x - X) ^ 2 + (x * f - (γ + μI) * Y) * (x - X)) / X := by rw [key]; ring
      rw [e2]
      unfold hfun
      field_simp
      ring
    have h3 : T / X ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (h1.trans (neg_nonpos.2 (by positivity))) hX.le
    refine ⟨by linarith, fun hne => ?_⟩
    have h4 : 0 < (x - X) ^ 2 + (x - X + (y - Y)) ^ 2 + (z - Z) ^ 2 := by
      by_contra! h0
      have a1 := sq_nonneg (x - X)
      have a2 := sq_nonneg (x - X + (y - Y))
      have a3 := sq_nonneg (z - Z)
      have b1 : x - X = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have b2 : x - X + (y - Y) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have b3 : z - Z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      exact hne (by rw [sub_eq_zero.1 b1, sub_eq_zero.1 b3, show y = Y by linarith])
    have h5 : T / X < 0 := div_neg_of_neg_of_pos (h1.trans_lt (neg_lt_zero.2 (mul_pos hk h4))) hX
    linarith

/-- The function is large where the state is large. -/
theorem le_quadQ (hq : ∀ N Z : ℝ, k * (N ^ 2 + Z ^ 2) ≤ q * N ^ 2 + 2 * m * N * Z + n * Z ^ 2)
    (X N Z : ℝ) : min 1 k / 2 * (X ^ 2 + N ^ 2 + Z ^ 2) ≤ quadQ q m n X N Z := by
  have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 k) (sq_nonneg X)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 k) (by positivity : 0 ≤ N ^ 2 + Z ^ 2)
  have h3 := hq N Z
  unfold quadQ
  linarith

/-- **Near the equilibrium**, for all positive death rates. -/
theorem exists_cityV_local (h : OpenCity γ δ ν μS μI μR X Y Z) {F : ℝ} (hF : X * F = (γ + μI) * Y) :
    ∃ Dom Fs v vx vy vz, CityV γ δ ν μS μI μR X Y Z Dom Fs v vx vy vz ∧ Fs ∈ 𝓝 F ∧
      Dom ∈ 𝓝 (X, Y, Z) ∧ ∀ p ∈ Dom, p ≠ (X, Y, Z) → v (X, Y, Z) < v p := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  obtain ⟨hL, hM, ha, hr, he⟩ := open_rates h.γ_pos h.δ_pos h.ν_nonneg h.μS_pos h.μI_pos h.μR_pos
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  obtain ⟨q, m, n, k, hk, h1, h2⟩ := exists_storage (E := 0) (ν := ν) hr he hγ hδ hL ha
    (by rw [zero_mul]; positivity) (by rw [zero_mul]; positivity)
  have hF0 : 0 < F := pos_of_mul_pos_right (hF ▸ mul_pos hr hY) hX.le
  obtain ⟨vx, vy, vz, hv⟩ := cityV_quadratic (U := fun _ => 0) (φ := fun _ => 0) h hk h1
    continuousOn_const (fun x _ => by simpa using hasDerivAt_const x (0 : ℝ))
    (Dom := {p | 5 / 6 * X < p.1 ∧ p.1 < 2 * X ∧ 0 < p.2.1}) (Fs := Ioi (4 / 5 * F))
    (fun p hp => ⟨by linarith [hp.1], hp.2.2⟩) fun x y z f hp hf => by
      obtain ⟨x1, x2, y0⟩ := hp
      simp only at x1 x2 y0
      have hf : 4 / 5 * F < f := hf
      rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero]
      have x0 : 0 < x := by linarith
      have hp0 : 0 < x / X := div_pos x0 hX
      have hp2 : x / X < 2 := by rwa [div_lt_iff₀ hX]
      have hJ : 2 / 3 * ((γ + μI) * Y) ≤ x * f := by
        rw [← hF]
        have a1 := mul_le_mul x1.le hf.le (by positivity) x0.le
        linarith
      obtain ⟨p, hp⟩ : ∃ p, p = x / X := ⟨_, rfl⟩
      rw [← hp] at hp0 hp2 ⊢
      have hJ0 : 0 < (γ + μI) * Y := mul_pos hr hY
      have h3 : hfun p ≤ 2 / 3 * ((p - 1) ^ 2 / p) := by
        rcases le_total 1 p with h4 | h4
        · refine (hfun_le_of_ge h4).trans ?_
          rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hp0]
          have := mul_le_mul_of_nonneg_left (by linarith : p ≤ 2 / 3 * (1 + p)) (sq_nonneg (p - 1))
          linarith
        · refine (hfun_le_of_le hp0 h4).trans ?_
          have h5 : (p - 1) ^ 2 / (2 * p) = 1 / 2 * ((p - 1) ^ 2 / p) := by field_simp
          rw [h5]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 hJ0.le
      have h5 := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (p - 1) ^ 2 / p)
      linarith
  refine ⟨_, _, _, vx, vy, vz, hv, Ioi_mem_nhds (by linarith), ?_, fun p hp hne => ?_⟩
  · refine IsOpen.mem_nhds ?_ ⟨by simp only; linarith, by simp only; linarith, hY⟩
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)))
  · have h3 : quadV q m n X Y Z (fun _ => 0) (X, Y, Z) = 0 := by
      simp [quadV, quadQ, div_self hY.ne']
    have h4 := goh_nonneg hY hp.2.2
    have h5 : 0 < quadQ q m n (p.1 - X) (p.1 - X + (p.2.1 - Y)) (p.2.2 - Z) := by
      refine lt_of_lt_of_le (mul_pos (by positivity) ?_) (le_quadQ h2 _ _ _)
      by_contra! h0
      have a1 := sq_nonneg (p.1 - X)
      have a2 := sq_nonneg (p.1 - X + (p.2.1 - Y))
      have a3 := sq_nonneg (p.2.2 - Z)
      have b1 : p.1 - X = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have b2 : p.1 - X + (p.2.1 - Y) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have b3 : p.2.2 - Z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      exact hne (Prod.ext (by simp only; linarith) (Prod.ext (by simp only; linarith)
        (by simp only; linarith)))
    rw [h3]
    unfold quadV
    have := div_pos h5 hX
    linarith

/-- The function `U` for the cut-off `θ`. -/
theorem exists_U {X P P' : ℝ} (hX : 0 < X) (h0 : 0 < P') (h1 : P' < P) :
    ∃ θ U : ℝ → ℝ, Continuous θ ∧ (∀ p, 0 ≤ θ p ∧ θ p ≤ 1) ∧ (∀ p, p ≤ P' → θ p = 1) ∧
      (∀ p, P ≤ p → θ p = 0) ∧
      (∀ x, 0 < x → HasDerivAt U (-(θ (x / X) * ((x / X - 1) ^ 2 / (x / X)))) x) ∧
      (∀ x, 0 < x → 0 ≤ U x) ∧ ∀ b, ∃ a, 0 < a ∧ ∀ x, 0 < x → U x ≤ b → a ≤ x := by
  have hP : 0 < P := h0.trans h1
  have hPX : 0 < P * X := mul_pos hP hX
  let θ : ℝ → ℝ := fun p => max 0 (min 1 ((P - p) / (P - P')))
  have hθ : Continuous θ := by fun_prop
  have hθ01 : ∀ p, 0 ≤ θ p ∧ θ p ≤ 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hθ1 : ∀ p, p ≤ P' → θ p = 1 := fun p hp => by
    have : 1 ≤ (P - p) / (P - P') := by rw [one_le_div (by linarith)]; linarith
    simp only [θ, min_eq_left this, max_eq_right zero_le_one]
  have hθ0 : ∀ p, P ≤ p → θ p = 0 := fun p hp => by
    have : (P - p) / (P - P') ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact max_eq_left ((min_le_right _ _).trans this)
  let φ : ℝ → ℝ := fun x => θ (x / X) * ((x / X - 1) ^ 2 / (x / X))
  have hφ : ContinuousOn φ (Ioi 0) := by
    refine (hθ.comp (by fun_prop : Continuous fun x : ℝ => x / X)).continuousOn.mul
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (div_pos hx hX).ne')
  have hφ0 : ∀ x, 0 < x → 0 ≤ φ x := fun x hx =>
    mul_nonneg (hθ01 _).1 (div_nonneg (sq_nonneg _) (div_pos hx hX).le)
  let U : ℝ → ℝ := fun x => ∫ s in x..(P * X), φ s
  have hint : ∀ x, 0 < x → ∀ y, 0 < y → IntervalIntegrable φ MeasureTheory.volume x y :=
    fun x hx y hy => (hφ.mono fun s (hs : s ∈ uIcc x y) =>
      show 0 < s from (lt_min hx hy).trans_le hs.1).intervalIntegrable
  have hU : ∀ x, 0 < x → HasDerivAt U (-φ x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_left (hint x hx _ hPX)
      (hφ.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hφ.continuousAt (Ioi_mem_nhds hx))
  have hU0 : ∀ x, 0 < x → 0 ≤ U x := fun x hx => by
    rcases le_total x (P * X) with h | h
    · exact intervalIntegral.integral_nonneg h fun s hs => hφ0 s (hx.trans_le hs.1)
    · have : U x = 0 := by
        change ∫ s in x..(P * X), φ s = 0
        rw [intervalIntegral.integral_symm, neg_eq_zero]
        refine (intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_).trans (by simp)
        rw [uIcc_of_le h] at hs
        have : P ≤ s / X := (le_div_iff₀ hX).2 hs.1
        simp only [φ, hθ0 _ this, zero_mul]
      exact this.ge
  refine ⟨θ, U, hθ, hθ01, hθ1, hθ0, hU, hU0, fun b => ?_⟩
  -- `U x + X / 4 * log x` does not increase for small `x`
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = min P' (1 / 2) * X := ⟨_, rfl⟩
  have hx₁0 : 0 < x₁ := by rw [hx₁]; positivity
  have hanti : AntitoneOn (fun x => U x + X / 4 * Real.log x) (Ioc 0 x₁) := by
    have hd : ∀ x, 0 < x → HasDerivAt (fun x => U x + X / 4 * Real.log x)
        (-φ x + X / 4 * x⁻¹) x := fun x hx =>
      (hU x hx).add ((Real.hasDerivAt_log hx.ne').const_mul _)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 x₁)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt) fun x hx => ?_
    obtain ⟨x0, hx1⟩ := interior_subset hx
    have hp : x / X ≤ min P' (1 / 2) := by rw [div_le_iff₀ hX, ← hx₁]; exact hx1
    have hp0 := div_pos x0 hX
    have h2 : φ x = (x / X - 1) ^ 2 / (x / X) := by
      simp only [φ, hθ1 _ (hp.trans (min_le_left _ _)), one_mul]
    have h3 : X / 4 * x⁻¹ = 1 / 4 / (x / X) := by field_simp
    have h4 : 1 / 4 / (x / X) ≤ (x / X - 1) ^ 2 / (x / X) := by
      refine div_le_div_of_nonneg_right ?_ hp0.le
      have h5 := hp.trans (min_le_right _ _)
      nlinarith
    rw [h2, h3]
    linarith
  refine ⟨min x₁ (x₁ * Real.exp (-(4 * |b| / X))), by positivity, fun x hx hb => ?_⟩
  rcases le_total x₁ x with h | h
  · exact (min_le_left _ _).trans h
  · refine (min_le_right _ _).trans ?_
    have h2 := hanti ⟨hx, h⟩ ⟨hx₁0, le_rfl⟩ h
    simp only at h2
    have h3 := hU0 x₁ hx₁0
    have h4 : Real.log x₁ - 4 * |b| / X ≤ Real.log x := by
      have h5 : X / 4 * (Real.log x₁ - Real.log x) ≤ |b| := by linarith [le_abs_self b]
      have h6 : Real.log x₁ - Real.log x ≤ 4 * |b| / X := by
        rw [le_div_iff₀ hX]; linarith
      linarith
    rw [← Real.exp_log hx, ← Real.exp_log hx₁0, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

/-- **Condition (B)** gives a function on all states with `x, y > 0`, `z ≥ 0`. -/
theorem exists_cityV_of_boundB (h : OpenCity γ δ ν μS μI μR X Y Z) {F : ℝ}
    (hF : X * F = (γ + μI) * Y)
    (hB : BoundB (margin (μS + ν) (γ + μI) (δ + μR) γ δ ν) (μS + ν) (μS / ((μS + ν) * X)) F) :
    ∃ Dom v vx vy vz, CityV γ δ ν μS μI μR X Y Z Dom (Ici 0) v vx vy vz ∧
      (∀ x y z, 0 < x → 0 < y → 0 < z → (μS = 0 → x + y + z = 1) → (x, y, z) ∈ Dom) ∧
      (∀ p ∈ Dom, 0 ≤ v p) ∧ ∀ b, ∃ K ⊆ Dom, IsCompact K ∧ ∀ p ∈ Dom, v p ≤ b → p ∈ K := by
  have hX := h.X_pos
  have hY := h.Y_pos
  have hS := h.μS_pos
  obtain ⟨hL, hM, ha, hr, he⟩ := open_rates h.γ_pos h.δ_pos h.ν_nonneg h.μS_pos h.μI_pos h.μR_pos
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  have hF0 : 0 < F := pos_of_mul_pos_right (hF ▸ mul_pos hr hY) hX.le
  have hε : 0 < margin (μS + ν) (γ + μI) (δ + μR) γ δ ν := by unfold margin; positivity
  obtain ⟨E, hE0, hE, hBE⟩ := hB.exists_lt hε
  have hEa : E < μS + ν := hE.trans_le (min_le_left _ _)
  have hE1 : E < (γ + μI) * ((μS + ν) * (δ + μR) - δ * ν) / ((γ + μI) * (δ + μR) - γ * δ) :=
    hE.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hE2 := hE.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [lt_div_iff₀ hL] at hE1
  rw [lt_div_iff₀ (by positivity)] at hE2
  obtain ⟨q, m, n, k, hk, h1, h2⟩ := exists_storage hr he hγ hδ hL hEa hE1 hE2
  have hP : 0 < μS / ((μS + ν) * X) := by positivity
  obtain ⟨P', hP0, hPP, hcut⟩ := hBE.exists_cut hE0 hEa.le hP hF0
  obtain ⟨θ, U, hθ, hθ01, hθ1, hθ0, hU, hU0, hUb⟩ := exists_U hX hP0 hPP
  obtain ⟨vx, vy, vz, hv⟩ := cityV_quadratic (Dom := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2})
    (Fs := Ici 0) h hk h1 (U := U)
    (φ := fun x => θ (x / X) * ((x / X - 1) ^ 2 / (x / X)))
    ((hθ.comp (by fun_prop : Continuous fun x : ℝ => x / X)).continuousOn.mul
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (div_pos hx hX).ne')) hU
    (fun p hp => ⟨hp.1, hp.2.1⟩) fun x y z f hp hf => by
      obtain ⟨x0, y0, z0⟩ := hp
      simp only at x0 y0 z0
      have hf : 0 ≤ f := hf
      obtain ⟨p, hp⟩ : ∃ p, p = x / X := ⟨_, rfl⟩
      have hp0 : 0 < p := hp ▸ div_pos x0 hX
      have hx : x = p * X := by rw [hp]; field_simp
      simp only [← hp]
      have h3 := hcut p (θ p) hp0 (hθ01 p).1 (hθ1 p) (hθ0 p)
      have h4 := mul_le_mul_of_nonneg_left h3 hX.le
      obtain ⟨w, hw⟩ : ∃ w, w = (p - 1) ^ 2 / p := ⟨_, rfl⟩
      have hw0 : 0 ≤ w := by rw [hw]; positivity
      rw [← hw] at h4 ⊢
      have h5 : X * (θ p * w * ((μS + ν) * (μS / ((μS + ν) * X) - p)))
          = θ p * w * (μS - (μS + ν) * x) := by rw [hx]; field_simp
      have h6 : 0 ≤ θ p * w * (δ * z) :=
        mul_nonneg (mul_nonneg (hθ01 p).1 hw0) (mul_nonneg hδ.le z0)
      have h7 : 0 ≤ (1 - θ p) * (x * f * w) :=
        mul_nonneg (sub_nonneg.2 (hθ01 p).2) (mul_nonneg (mul_nonneg x0.le hf) hw0)
      rw [← hF]
      linarith
  refine ⟨_, _, vx, vy, vz, hv, fun x y z x0 y0 z0 _ => ⟨x0, y0, z0.le⟩, fun p hp => ?_, fun b => ?_⟩
  · have a1 := goh_nonneg hY hp.2.1
    have a2 := (by positivity : 0 ≤ min 1 k / 2 * ((p.1 - X) ^ 2 + (p.1 - X + (p.2.1 - Y)) ^ 2
      + (p.2.2 - Z) ^ 2)).trans (le_quadQ h2 _ _ _)
    have a3 := hU0 _ hp.1
    have := div_nonneg a2 hX.le
    unfold quadV
    linarith
  · obtain ⟨a, ha0, hUa⟩ := hUb b
    obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ R ^ 2 = |b| * X / (min 1 k / 2) :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
    refine ⟨Icc a (X + R) ×ˢ Icc (Y * Real.exp (-(b / Y + 1))) (Y + 2 * R) ×ˢ Icc 0 (Z + R),
      fun p hp => ⟨ha0.trans_le hp.1.1, (by positivity : 0 < Y * Real.exp (-(b / Y + 1))).trans_le
        hp.2.1.1, hp.2.2.1⟩, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), fun p hp hb => ?_⟩
    have a1 := goh_nonneg hY hp.2.1
    have a2 := le_quadQ h2 (p.1 - X) (p.1 - X + (p.2.1 - Y)) (p.2.2 - Z)
    have a3 := hU0 _ hp.1
    have a4 : 0 ≤ quadQ q m n (p.1 - X) (p.1 - X + (p.2.1 - Y)) (p.2.2 - Z) :=
      le_trans (by positivity) a2
    have a5 := div_nonneg a4 hX.le
    unfold quadV at hb
    have a6 : quadQ q m n (p.1 - X) (p.1 - X + (p.2.1 - Y)) (p.2.2 - Z) ≤ |b| * X := by
      rw [← div_le_iff₀ hX]
      linarith [le_abs_self b]
    have a7 : (p.1 - X) ^ 2 + (p.1 - X + (p.2.1 - Y)) ^ 2 + (p.2.2 - Z) ^ 2 ≤ R ^ 2 := by
      rw [hR, le_div_iff₀ (by positivity)]
      linarith
    have c1 := sq_nonneg (p.1 - X)
    have c2 := sq_nonneg (p.1 - X + (p.2.1 - Y))
    have c3 := sq_nonneg (p.2.2 - Z)
    have b1 := abs_le_of_sq_le_sq' (by linarith : (p.1 - X) ^ 2 ≤ R ^ 2) hR0
    have b2 := abs_le_of_sq_le_sq' (by linarith : (p.1 - X + (p.2.1 - Y)) ^ 2 ≤ R ^ 2) hR0
    have b3 := abs_le_of_sq_le_sq' (by linarith : (p.2.2 - Z) ^ 2 ≤ R ^ 2) hR0
    exact ⟨⟨hUa _ hp.1 (by linarith), by linarith [b1.2]⟩, ⟨goh_lower hY hp.2.1 (by linarith),
      by linarith [b1.1, b2.2]⟩, hp.2.2, by linarith [b3.2]⟩

end SIRS.Unified.Unordered
