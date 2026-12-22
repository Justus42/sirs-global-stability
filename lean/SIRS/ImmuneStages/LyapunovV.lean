module

public import SIRS.ImmuneStages.Dynamics
public import SIRS.ImmuneStages.OneCity
public import SIRS.Demography.LyapunovV

@[expose] public section

/-!
# Two stages of immunity: the function `V`

With `G r = r - r* - r* * log (r / r*)` and `M i = z₁* i + z₂* i`,

  `V = ∑ i, c i * [ M i / (y* i + M i) * G (x i) + G (y i) + y* i * z₁* i / M i * G (z₁ i)`
      `+ z₁* i * G (z₂ i) ]`,

where `c i > 0` is chosen such that the matrix `c i * x* i * W i j * y* j` has equal row and column
sums. `Vdot_eq` writes the derivative of `V` as minus a sum of nonnegative terms, without any
condition on the rates. `Vdot_neg`: it is negative at every state with positive fractions except the
equilibrium.
-/

open Set Filter Topology

namespace SIRS.ImmuneStages

variable {ι : Type*} [Fintype ι]

/-- The weights of the fractions `x i`, `y i`, `z₁ i`, `z₂ i` in `V`. -/
noncomputable def weight (c : ι → ℝ) (e : State ι) (k : ι × Fin 4) : ℝ :=
  ![c k.1 * ((e.z₁ k.1 + e.z₂ k.1) / (e.y k.1 + e.z₁ k.1 + e.z₂ k.1)), c k.1,
    c k.1 * (e.y k.1 * e.z₁ k.1 / (e.z₁ k.1 + e.z₂ k.1)), c k.1 * e.z₁ k.1] k.2

theorem weight_pos {c : ι → ℝ} (hc : ∀ i, 0 < c i) {e : State ι}
    (he : e ∈ (fractions ι).inner) (k : ι × Fin 4) : 0 < weight c e k := by
  obtain ⟨i, l⟩ := k
  obtain ⟨-, y0, z₁0, z₂0⟩ := mem_inner.1 he i
  have := hc i
  fin_cases l
  · change 0 < c i * ((e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i))
    positivity
  · exact this
  · change 0 < c i * (e.y i * e.z₁ i / (e.z₁ i + e.z₂ i))
    positivity
  · change 0 < c i * e.z₁ i
    positivity

/-- The function `V` written out. -/
theorem V_eq (c : ι → ℝ) (e s : State ι) :
    (fractions ι).V (weight c e) e s
      = ∑ i, c i * ((e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i)
            * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
          + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
          + e.y i * e.z₁ i / (e.z₁ i + e.z₂ i)
            * (s.z₁ i - e.z₁ i - e.z₁ i * Real.log (s.z₁ i / e.z₁ i))
          + e.z₁ i * (s.z₂ i - e.z₂ i - e.z₂ i * Real.log (s.z₂ i / e.z₂ i))) := by
  rw [Fractions.V, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  change c i * ((e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i))
        * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
      + c i * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
      + c i * (e.y i * e.z₁ i / (e.z₁ i + e.z₂ i))
        * (s.z₁ i - e.z₁ i - e.z₁ i * Real.log (s.z₁ i / e.z₁ i))
      + c i * e.z₁ i * (s.z₂ i - e.z₂ i - e.z₂ i * Real.log (s.z₂ i / e.z₂ i)) = _
  ring

/-- The number `1 + (x / x* - 1) * (1 - y / (1 - x*))`. -/
noncomputable def logArg (e s : State ι) (i : ι) : ℝ :=
  1 + (s.x i / e.x i - 1) * (1 - s.y i / (e.y i + e.z₁ i + e.z₂ i))

/-- The part of the loss that involves only one city. -/
noncomputable def lossAt (e s : State ι) (i : ι) : ℝ :=
  cityLoss (e.y i) (e.z₁ i) (e.z₂ i) (s.x i / e.x i) (s.y i / e.y i) (s.z₁ i / e.z₁ i)
    (s.z₂ i / e.z₂ i)

omit [Fintype ι] in
theorem logArg_eq {e s : State ι} {i : ι} (hy : e.y i ≠ 0) : logArg e s i
    = 1 + (s.x i / e.x i - 1) * (1 - e.y i * (s.y i / e.y i) / (e.y i + e.z₁ i + e.z₂ i)) := by
  rw [mul_div_cancel₀ _ hy, logArg]

/-- `city_pos` for the states of the model. -/
theorem lossAt_pos {e s : State ι} (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner)
    (i : ι) : 0 < logArg e s i ∧ (¬(s.x i / e.x i = 1 ∧ s.y i / e.y i = 1 ∧ s.z₁ i / e.z₁ i = 1 ∧
      s.z₂ i / e.z₂ i = 1) → 0 < lossAt e s i) := by
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  obtain ⟨x0, y0, z₁0, z₂0⟩ := mem_inner.1 hs i
  rw [logArg_eq Y0.ne']
  refine city_pos X0 Y0 Z₁0 Z₂0 (div_pos x0 X0) (div_pos y0 Y0) (div_pos z₁0 Z₁0) (div_pos z₂0 Z₂0)
    (e.sum_eq_one i) ?_
  rw [mul_div_cancel₀ _ X0.ne', mul_div_cancel₀ _ Y0.ne', mul_div_cancel₀ _ Z₁0.ne',
    mul_div_cancel₀ _ Z₂0.ne']
  exact s.sum_eq_one i

theorem lossAt_nonneg {e s : State ι} (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) (i : ι) : 0 ≤ lossAt e s i := by
  by_cases h : s.x i / e.x i = 1 ∧ s.y i / e.y i = 1 ∧ s.z₁ i / e.z₁ i = 1 ∧ s.z₂ i / e.z₂ i = 1
  · rw [lossAt, h.1, h.2.1, h.2.2.1, h.2.2.2, cityLoss_one]
  · exact ((lossAt_pos he hs i).2 h).le

/-- The contribution of one city to `V'`. -/
theorem Vdot_city {P : Params ι} {e s : State ι} (hF : P.field e = 0)
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (i : ι) :
    (e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i)
          * ((1 - e.x i / s.x i) * -(P.dy s i + P.dz₁ s i + P.dz₂ s i))
        + (1 - e.y i / s.y i) * P.dy s i
        + e.y i * e.z₁ i / (e.z₁ i + e.z₂ i) * ((1 - e.z₁ i / s.z₁ i) * P.dz₁ s i)
        + e.z₁ i * ((1 - e.z₂ i / s.z₂ i) * P.dz₂ s i)
      = ∑ j, e.x i * P.W i j * e.y j
            * (((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
              - hfun (s.y j / e.y j / (s.y i / e.y i) * logArg e s i))
        - P.γ i * e.y i * lossAt e s i := by
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  obtain ⟨x0, y0, z₁0, z₂0⟩ := mem_inner.1 hs i
  obtain ⟨k1, k2, k3⟩ := Params.field_eq_zero_iff.1 hF i
  have hc0 := (lossAt_pos he hs i).1
  -- the infection term
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j, e.x i * P.W i j * e.y j * (s.y j / e.y j) := ⟨_, rfl⟩
  have hB : ∑ j, e.x i * P.W i j * e.y j = P.γ i * e.y i := by
    rw [← k1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hf : s.x i * ∑ j, P.W i j * s.y j = s.x i / e.x i * T := by
    rw [hT, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (mem_inner.1 he j).2.1.ne'
    have := X0.ne'
    field_simp
  have hsum : ∑ j, e.x i * P.W i j * e.y j
            * (((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
              - hfun (s.y j / e.y j / (s.y i / e.y i) * logArg e s i))
      = T * (1 - logArg e s i / (s.y i / e.y i))
        + P.γ i * e.y i * (1 - s.y i / e.y i + Real.log (logArg e s i)) := by
    rw [hT, ← hB, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := div_pos (mem_inner.1 hs j).2.1 (mem_inner.1 he j).2.1
    have hi := div_pos y0 Y0
    unfold hfun
    rw [Real.log_mul (div_pos hj hi).ne' hc0.ne', Real.log_div hj.ne' hi.ne']
    ring
  rw [hsum, Params.dx_eq]
  simp only [Params.dy, Params.dz₁, Params.dz₂]
  rw [hf, lossAt, cityLoss, ← logArg_eq Y0.ne']
  -- everything in terms of the ratios
  have hs' := div_pos x0 X0
  have hv := div_pos y0 Y0
  have hu₁ := div_pos z₁0 Z₁0
  have hu := div_pos z₂0 Z₂0
  have e1 : e.x i / s.x i = 1 / (s.x i / e.x i) := (one_div_div _ _).symm
  have e2 : e.y i / s.y i = 1 / (s.y i / e.y i) := (one_div_div _ _).symm
  have e3 : e.z₁ i / s.z₁ i = 1 / (s.z₁ i / e.z₁ i) := (one_div_div _ _).symm
  have e4 : e.z₂ i / s.z₂ i = 1 / (s.z₂ i / e.z₂ i) := (one_div_div _ _).symm
  have g2 : P.γ i * s.y i = P.γ i * e.y i * (s.y i / e.y i) := by field_simp
  have g3 : P.δ₁ i * s.z₁ i = P.γ i * e.y i * (s.z₁ i / e.z₁ i) := by rw [k2]; field_simp
  have g4 : P.δ₂ i * s.z₂ i = P.γ i * e.y i * (s.z₂ i / e.z₂ i) := by rw [k2, k3]; field_simp
  have hL : logArg e s i = 1 + (s.x i / e.x i - 1)
      * (1 - e.y i / (e.y i + e.z₁ i + e.z₂ i) * (s.y i / e.y i)) := by
    rw [logArg_eq Y0.ne']; ring
  have hl : (e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i)
      = 1 - e.y i / (e.y i + e.z₁ i + e.z₂ i) := by
    have : e.y i + e.z₁ i + e.z₂ i ≠ 0 := by positivity
    field_simp
    ring
  rw [e1, e2, e3, e4, g2, g3, g4]
  generalize Real.log (logArg e s i) = L
  rw [hL, hl]
  generalize s.x i / e.x i = σ at hs' ⊢
  generalize s.y i / e.y i = v at hv ⊢
  generalize s.z₁ i / e.z₁ i = u₁ at hu₁ ⊢
  generalize s.z₂ i / e.z₂ i = u at hu ⊢
  generalize e.y i / (e.y i + e.z₁ i + e.z₂ i) = θ
  generalize e.y i * e.z₁ i / (e.z₁ i + e.z₂ i) = w
  field_simp
  ring

/-- **The derivative of `V`.** -/
theorem Vdot_eq {P : Params ι} {c : ι → ℝ} {e s : State ι} (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) :
    (fractions ι).Vdot P.field (weight c e) e s
      = -∑ i, c i * (∑ j, e.x i * P.W i j * e.y j
            * hfun (s.y j / e.y j / (s.y i / e.y i) * logArg e s i)
          + P.γ i * e.y i * lossAt e s i) := by
  have h0 := sum_balanced hc fun j => s.y j / e.y j - Real.log (s.y j / e.y j)
  rw [← add_zero (-_), ← h0, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Fractions.Vdot,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (c i * ·) (Vdot_city hF he hs i)
  have h2 : ∑ j, e.x i * P.W i j * e.y j
            * (((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
              - hfun (s.y j / e.y j / (s.y i / e.y i) * logArg e s i))
      = ∑ j, e.x i * P.W i j * e.y j * ((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
        - ∑ j, e.x i * P.W i j * e.y j
            * hfun (s.y j / e.y j / (s.y i / e.y i) * logArg e s i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j, c i * (e.x i * P.W i j * e.y j) * ((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
      = c i * ∑ j, e.x i * P.W i j * e.y j * ((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h2] at h1
  rw [Fin.sum_univ_four, h3]
  change c i * ((e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i))
        * ((1 - e.x i / s.x i) * -(P.dy s i + P.dz₁ s i + P.dz₂ s i))
      + c i * ((1 - e.y i / s.y i) * P.dy s i)
      + c i * (e.y i * e.z₁ i / (e.z₁ i + e.z₂ i)) * ((1 - e.z₁ i / s.z₁ i) * P.dz₁ s i)
      + c i * e.z₁ i * ((1 - e.z₂ i / s.z₂ i) * P.dz₂ s i) = _
  linear_combination h1

/-- **`V` strictly decreases** at every state with positive fractions except the equilibrium. -/
theorem Vdot_neg {P : Params ι} (hP : P.Valid) {c : ι → ℝ} (hc0 : ∀ i, 0 < c i) {e s : State ι}
    (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (hne : s ≠ e) :
    (fractions ι).Vdot P.field (weight c e) e s < 0 := by
  have he' := mem_inner.1 he
  have hs' := mem_inner.1 hs
  have hinf : ∀ i, 0 ≤ ∑ j, e.x i * P.W i j * e.y j
      * hfun (s.y j / e.y j / (s.y i / e.y i) * logArg e s i) := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (mul_nonneg (he' i).1.le (hP.W_nonneg i j)) (he' j).2.1.le)
      (hfun_nonneg (mul_pos (div_pos (div_pos (hs' j).2.1 (he' j).2.1)
        (div_pos (hs' i).2.1 (he' i).2.1)) (lossAt_pos he hs i).1))
  have hγ : ∀ i, 0 < P.γ i * e.y i := fun i => mul_pos (hP.γ_pos i) (he' i).2.1
  obtain ⟨i, hi⟩ : ∃ i, ¬(s.x i / e.x i = 1 ∧ s.y i / e.y i = 1 ∧ s.z₁ i / e.z₁ i = 1 ∧
      s.z₂ i / e.z₂ i = 1) := by
    by_contra! hall
    exact hne (Prod.ext
      (funext fun i => (div_eq_one_iff_eq (he' i).2.1.ne').1 (hall i).2.1) (Prod.ext
      (funext fun i => (div_eq_one_iff_eq (he' i).2.2.1.ne').1 (hall i).2.2.1)
      (funext fun i => (div_eq_one_iff_eq (he' i).2.2.2.ne').1 (hall i).2.2.2)))
  rw [Vdot_eq hF hc he hs]
  exact neg_neg_of_pos (Finset.sum_pos' (fun i _ => mul_nonneg (hc0 i).le
      (add_nonneg (hinf i) (mul_nonneg (hγ i).le (lossAt_nonneg he hs i))))
    ⟨i, Finset.mem_univ i, mul_pos (hc0 i)
      (add_pos_of_nonneg_of_pos (hinf i) (mul_pos (hγ i) ((lossAt_pos he hs i).2 hi)))⟩)

end SIRS.ImmuneStages
