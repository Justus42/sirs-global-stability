module

public import SIRS.Demography.Dynamics

@[expose] public section

/-!
# Births and deaths: the function `V`

  `V = ∑ i, c i * [ G (x i) + G (y i) ] + c i * δ i * y* i / (δ i + μ i) * G (z i)`,
  `G r = r - r* - r* * log (r / r*)`

where `c i > 0` is chosen such that the matrix `c i * x* i * W i j * y* j` has equal row and column
sums. `Vdot_eq` writes the derivative of `V` as minus a sum of nonnegative terms, without any
condition on the rates. `Vdot_neg`: it is negative at every state with `x, y, z > 0` except the
equilibrium. -/

open Set Filter Topology

namespace SIRS

theorem hfun_pos {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) : 0 < hfun a := by
  have := Real.log_lt_sub_one_of_pos ha h1
  unfold hfun; linarith

theorem hfun_one : hfun 1 = 0 := by simp [hfun]

/-- One infection term: `s = x i / x* i`, `v' = y j / y* j`, `v = y i / y* i`, and `ε` is the ratio
for the group that the newly infected enter. The first bracket cancels when all cities are added. -/
theorem transmission_term {s v' ε v : ℝ} (hs : 0 < s) (hv' : 0 < v') (hε : 0 < ε) (hv : 0 < v) :
    v' * (1 - s / ε) = ((v' - Real.log v') - (v - Real.log v)) - hfun (s * v' / ε) - hfun (ε / v)
      + (v - 2 + ε / v - Real.log s) := by
  unfold hfun
  rw [Real.log_div (mul_pos hs hv').ne' hε.ne', Real.log_mul hs.ne' hv'.ne',
    Real.log_div hε.ne' hv.ne']
  ring

/-- If the row and column sums of `B` agree, differences `φ j - φ i` cancel. -/
theorem sum_balanced {ι : Type*} [Fintype ι] {B : ι → ι → ℝ} (hB : ∀ i, ∑ j, B i j = ∑ j, B j i)
    (φ : ι → ℝ) : ∑ i, ∑ j, B i j * (φ j - φ i) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hB i]

namespace Demography

/-- Births and deaths in one city; `X` is `x*`, `s = x / x*`. -/
theorem demography_identity (X : ℝ) {s : ℝ} (hs : 0 < s) :
    -(1 - X) * Real.log s + (1 - 1 / s) * (1 - X * s) = -(hfun (1 / s) + X * hfun s) := by
  unfold hfun
  rw [one_div, Real.log_inv]
  field_simp
  ring

/-- Loss of immunity in one city; `X`, `Y` are `x*`, `y*`, and `s, v, u` are the ratios for
`x, y, z`. The hypothesis says that the fractions sum to `1`, also at the equilibrium. -/
theorem waning_identity {X Y s v u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hsum : Y * v = 1 - X * s - (1 - X - Y) * u) :
    -Real.log s + u * (1 - 1 / s) + Y * ((1 - 1 / u) * (v - u))
      = -((1 - X * s) * (hfun (u / s) + hfun (1 / u)) + X * s * hfun (1 / s)) := by
  have h1 : Y * ((1 - 1 / u) * (v - u)) = (1 - 1 / u) * (1 - X * s - (1 - X) * u) := by
    linear_combination (1 - 1 / u) * hsum
  rw [h1]
  unfold hfun
  rw [Real.log_div hu.ne' hs.ne', one_div, one_div, Real.log_inv, Real.log_inv]
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- The weights of the fractions `x i`, `y i`, `z i` in `V`. -/
noncomputable def weight (P : Params ι) (c : ι → ℝ) (e : State ι) (k : ι × Fin 3) : ℝ :=
  ![c k.1, c k.1, c k.1 * P.δ k.1 * e.y k.1 / (P.δ k.1 + P.μ k.1)] k.2

theorem weight_pos {P : Params ι} (hP : P.Valid) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {e : State ι}
    (he : e ∈ (fractions ι).inner) (k : ι × Fin 3) : 0 < weight P c e k := by
  obtain ⟨i, l⟩ := k
  fin_cases l
  · exact hc i
  · exact hc i
  · exact div_pos (mul_pos (mul_pos (hc i) (hP.rates.δ_pos i)) (mem_inner.1 he i).2.1) (hP.δμ_pos i)

/-- `V` written out. -/
theorem V_eq (P : Params ι) (c : ι → ℝ) (e s : State ι) :
    (fractions ι).V (weight P c e) e s
      = ∑ i, (c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
          + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i)))
        + c i * P.δ i * e.y i / (P.δ i + P.μ i)
          * (s.z i - e.z i - e.z i * Real.log (s.z i / e.z i))) := by
  rw [Fractions.V, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [fractions, weight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The contribution of one city to `V'`. -/
theorem Vdot_city {P : Params ι} (hP : P.Valid) {e s : State ι} (hF : P.field e = 0)
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (i : ι) :
    (1 - e.x i / s.x i) * -(P.dy s i + P.dz s i) + (1 - e.y i / s.y i) * P.dy s i
        + P.δ i * e.y i / (P.δ i + P.μ i) * ((1 - e.z i / s.z i) * P.dz s i)
      = ∑ j, e.x i * P.W i j * e.y j
            * (((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
              - hfun (s.x i / e.x i * (s.y j / e.y j) / (s.y i / e.y i)))
        - P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i))
        - P.δ i * e.z i * ((1 - s.x i) * (hfun (s.z i / e.z i / (s.x i / e.x i))
            + hfun (e.z i / s.z i)) + s.x i * hfun (e.x i / s.x i)) := by
  obtain ⟨X0, Y0, Z0⟩ := mem_inner.1 he i
  obtain ⟨x0, y0, z0⟩ := mem_inner.1 hs i
  have hdz : P.γ i * e.y i = (P.δ i + P.μ i) * e.z i :=
    sub_eq_zero.1 (congrFun (congrArg Prod.snd hF) i)
  have hdx : P.μ i * (1 - e.x i) + P.δ i * e.z i = e.x i * ∑ j, P.W i j * e.y j := by
    have h1 := P.dx_eq e i
    have h2 : P.dy e i = 0 := congrFun (congrArg Prod.fst hF) i
    have h3 : P.dz e i = 0 := congrFun (congrArg Prod.snd hF) i
    rw [h2, h3] at h1
    linarith
  have hdy : e.x i * ∑ j, P.W i j * e.y j = (P.γ i + P.μ i) * e.y i :=
    sub_eq_zero.1 (congrFun (congrArg Prod.fst hF) i)
  have hδμ := hP.δμ_pos i
  -- the ratios
  obtain ⟨a, ha⟩ : ∃ a, a = s.x i / e.x i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.y i / e.y i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s.z i / e.z i := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ div_pos x0 X0
  have v0 : 0 < v := hv ▸ div_pos y0 Y0
  have w0 : 0 < w := hw ▸ div_pos z0 Z0
  have hx : s.x i = e.x i * a := by rw [ha, mul_div_cancel₀ _ X0.ne']
  have hy : s.y i = e.y i * v := by rw [hv, mul_div_cancel₀ _ Y0.ne']
  have hz : s.z i = e.z i * w := by rw [hw, mul_div_cancel₀ _ Z0.ne']
  have hxi : e.x i / s.x i = 1 / a := by rw [hx]; field_simp
  have hyi : e.y i / s.y i = 1 / v := by rw [hy]; field_simp
  have hzi : e.z i / s.z i = 1 / w := by rw [hz]; field_simp
  rw [← ha, ← hv, ← hw, hxi, hyi, hzi]
  -- infection
  have hsum : ∑ j, e.x i * P.W i j * e.y j * (((s.y j / e.y j - Real.log (s.y j / e.y j))
        - (v - Real.log v)) - hfun (a * (s.y j / e.y j) / v))
      = e.x i * (∑ j, P.W i j * s.y j) * (1 - a / v)
        - (e.x i * ∑ j, P.W i j * e.y j) * (v - 1 - Real.log a) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have Yj := (mem_inner.1 he j).2.1
    have h1 := transmission_term a0 (div_pos (mem_inner.1 hs j).2.1 Yj) v0 v0
    rw [div_self v0.ne', hfun_one] at h1
    have h2 : e.x i * (P.W i j * s.y j) = e.x i * P.W i j * e.y j * (s.y j / e.y j) := by
      field_simp
    rw [h2]
    linear_combination (-(e.x i * P.W i j * e.y j)) * h1
  have h1 := demography_identity (e.x i) a0
  have h2 := waning_identity (X := e.x i) (Y := e.y i) (v := v) a0 w0 (by
    have := s.x_add_y_add_z i
    have := e.x_add_y_add_z i
    rw [← hx, ← hy]
    have h3 : 1 - e.x i - e.y i = e.z i := by linarith
    rw [h3, ← hz]
    linarith)
  rw [← hx] at h1 h2
  -- the equation for `z`
  have h3 : P.δ i * e.y i / (P.δ i + P.μ i) * ((1 - 1 / w) * P.dz s i)
      = P.δ i * e.z i * (e.y i * ((1 - 1 / w) * (v - w))) := by
    have : P.dz s i = (P.δ i + P.μ i) * e.z i * (v - w) := by
      simp only [Params.dz]
      rw [hy, hz]
      linear_combination v * hdz
    rw [this]
    field_simp
  rw [hsum, h3, P.dx_eq]
  have h4 : (1 - 1 / v) * P.dy s i = e.x i * a * (∑ j, P.W i j * s.y j) * (1 - 1 / v)
      - (e.x i * ∑ j, P.W i j * e.y j) * (v - 1) := by
    simp only [Params.dy]
    rw [hdy, hx, hy]
    field_simp
  rw [h4, ← hdx]
  have h5 : e.x i * (∑ j, P.W i j * s.y j) * (1 - a / v)
      = (1 - 1 / a) * -(s.x i * ∑ j, P.W i j * s.y j)
        + e.x i * a * (∑ j, P.W i j * s.y j) * (1 - 1 / v) := by
    rw [hx]; field_simp; ring
  rw [h5]
  have h6 : P.δ i * s.z i = P.δ i * e.z i * w := by rw [hz]; ring
  rw [h6]
  linear_combination P.μ i * h1 + P.δ i * e.z i * h2

/-- **The derivative of `V` as minus a sum of nonnegative terms.** No condition on the rates. -/
theorem Vdot_eq {P : Params ι} (hP : P.Valid) {c : ι → ℝ} {e s : State ι} (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) :
    (fractions ι).Vdot P.field (weight P c e) e s
      = -(∑ i, ∑ j, c i * (e.x i * P.W i j * e.y j)
            * hfun (s.x i / e.x i * (s.y j / e.y j) / (s.y i / e.y i)))
        - ∑ i, c i * P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i))
        - ∑ i, c i * (P.δ i * e.z i) * ((1 - s.x i) * (hfun (s.z i / e.z i / (s.x i / e.x i))
            + hfun (e.z i / s.z i)) + s.x i * hfun (e.x i / s.x i)) := by
  have h0 := sum_balanced hc fun j => s.y j / e.y j - Real.log (s.y j / e.y j)
  rw [← add_zero (_ - _ - _), ← h0, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fractions.Vdot, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (c i * ·) (Vdot_city hP hF he hs i)
  simp only [mul_sub, Finset.sum_sub_distrib] at h1
  rw [Fin.sum_univ_three]
  change c i * ((1 - e.x i / s.x i) * -(P.dy s i + P.dz s i))
    + c i * ((1 - e.y i / s.y i) * P.dy s i)
    + c i * P.δ i * e.y i / (P.δ i + P.μ i) * ((1 - e.z i / s.z i) * P.dz s i) = _
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc] at h1 ⊢
  linear_combination h1

/-- **`V` strictly decreases** at every state with `x, y, z > 0` except the equilibrium. -/
theorem Vdot_neg {P : Params ι} (hP : P.Valid) {c : ι → ℝ} (hc0 : ∀ i, 0 < c i) {e s : State ι}
    (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (hne : s ≠ e) :
    (fractions ι).Vdot P.field (weight P c e) e s < 0 := by
  have he' := mem_inner.1 he
  have hs' := mem_inner.1 hs
  have hr : ∀ i, 0 < s.x i / e.x i ∧ 0 < s.y i / e.y i ∧ 0 < s.z i / e.z i := fun i =>
    ⟨div_pos (hs' i).1 (he' i).1, div_pos (hs' i).2.1 (he' i).2.1, div_pos (hs' i).2.2 (he' i).2.2⟩
  have hx1 : ∀ i, 0 < 1 - s.x i := fun i => by
    linarith [s.x_add_y_add_z i, (hs' i).2.1, (hs' i).2.2]
  have hD : ∀ i, 0 < c i * (P.δ i * e.z i) := fun i =>
    mul_pos (hc0 i) (mul_pos (hP.rates.δ_pos i) (he' i).2.2)
  have t1 : ∀ i, 0 ≤ hfun (s.z i / e.z i / (s.x i / e.x i)) := fun i =>
    hfun_nonneg (div_pos (hr i).2.2 (hr i).1)
  have t2 : ∀ i, 0 ≤ hfun (e.z i / s.z i) := fun i => hfun_nonneg (div_pos (he' i).2.2 (hs' i).2.2)
  have t3 : ∀ i, 0 ≤ hfun (e.x i / s.x i) := fun i => hfun_nonneg (div_pos (he' i).1 (hs' i).1)
  have hinf : 0 ≤ ∑ i, ∑ j, c i * (e.x i * P.W i j * e.y j)
      * hfun (s.x i / e.x i * (s.y j / e.y j) / (s.y i / e.y i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hc0 i).le (mul_nonneg (mul_nonneg (he' i).1.le
        (hP.rates.irreducible.nonneg i j)) (he' j).2.1.le))
        (hfun_nonneg (div_pos (mul_pos (hr i).1 (hr j).2.1) (hr i).2.1))
  have hdem : 0 ≤ ∑ i, c i * P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hc0 i).le (hP.μ_nonneg i))
      (add_nonneg (t3 i) (mul_nonneg (he' i).1.le (hfun_nonneg (hr i).1)))
  obtain ⟨i, hi⟩ : ∃ i, s.x i ≠ e.x i ∨ s.z i ≠ e.z i := by
    by_contra! hall
    refine hne (Prod.ext (funext fun i => ?_) (funext fun i => (hall i).2))
    have := s.x_add_y_add_z i
    have := e.x_add_y_add_z i
    have := hall i
    change s.y i = e.y i
    linarith
  have hwan : 0 < ∑ i, c i * (P.δ i * e.z i)
      * ((1 - s.x i) * (hfun (s.z i / e.z i / (s.x i / e.x i))
            + hfun (e.z i / s.z i)) + s.x i * hfun (e.x i / s.x i)) := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hD i).le (add_nonneg
      (mul_nonneg (hx1 i).le (add_nonneg (t1 i) (t2 i))) (mul_nonneg (hs' i).1.le (t3 i))))
      ⟨i, Finset.mem_univ i, mul_pos (hD i) ?_⟩
    rcases hi with h | h
    · have h1 := hfun_pos (div_pos (he' i).1 (hs' i).1)
        fun h' => h ((div_eq_one_iff_eq (hs' i).1.ne').1 h').symm
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hx1 i).le (add_nonneg (t1 i) (t2 i)))
        (mul_pos (hs' i).1 h1)
    · have h1 := hfun_pos (div_pos (he' i).2.2 (hs' i).2.2)
        fun h' => h ((div_eq_one_iff_eq (hs' i).2.2.ne').1 h').symm
      exact add_pos_of_pos_of_nonneg (mul_pos (hx1 i) (add_pos_of_nonneg_of_pos (t1 i) h1))
        (mul_nonneg (hs' i).1.le (t3 i))
  rw [Vdot_eq hP hF hc he hs]
  linarith

end Demography

end SIRS
