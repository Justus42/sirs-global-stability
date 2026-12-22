module

public import SIRS.Lyapunov

@[expose] public section

/-!
# Two cities: explicit weights and an explicit condition under which `V` decreases

The function `V` is the classical one from `SIRS/Lyapunov.lean`. With `j` the other city, the weights are

  `c i = W j i * y* i * (1 - z* j)`,  `a i = c i / x* i`,  `b i = c i * δ i / (x* i * γ i)`

and the condition `ClassicalCondition` is `Q 0 + Q 1 / 4 ≤ 1` and `Q 1 + Q 0 / 4 ≤ 1` with

  `Q i = x* i * z* i * W i j * y* j / ((γ i + δ i) * (1 - z* i) * y* i)`.

It holds for every `W` if `3 / 4 * γ i ≤ δ i` in both cities.

The proof rests on `cityTerm_eq`, an identity for any number of cities.
-/

namespace SIRS

section AnyNumber

variable {ι : Type*} [Fintype ι]

/-- Weights `a = c / x*`, `b = c δ / (x* γ)` for a given `c`. -/
noncomputable def classicalWeights (P : Params ι) (e : State ι) (c : ι → ℝ) : Weights ι where
  a i := c i / e.x i
  b i := c i * P.δ i / (e.x i * P.γ i)
  c := c

theorem classicalWeights_pos {P : Params ι} (hP : P.Valid) {e : State ι} (he : P.IsEndemic e)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) : (classicalWeights P e c).Pos where
  a_pos i := div_pos (hc i) (he.x_pos hP i)
  b_pos i := div_pos (mul_pos (hc i) (hP.δ_pos i)) (mul_pos (he.x_pos hP i) (hP.γ_pos i))
  c_pos := hc

/-- The part of `V'` that belongs to city `i`, for any number of cities. With `v = y / y*` and
`u i = (z i - z* i) / (1 - z* i)` it is
`c i (1 - z* i) ∑ j, W i j y* j ((1 - u i) (1 - v j / v i) + v j - v i)` minus two squares.
The terms `v j - v i` cancel in the sum over `i` if `c i (1 - z* i) W i j y* j` has equal row and
column sums. -/
theorem cityTerm_eq {P : Params ι} (hP : P.Valid) {e : State ι} (he : P.IsEndemic e)
    (c : ι → ℝ) {s : State ι} (i : ι) (hs : 0 < s.y i) :
    (classicalWeights P e c).a i * (s.x i - e.x i) * (-(P.dy s i + P.dz s i))
      + (classicalWeights P e c).b i * (s.z i - e.z i) * P.dz s i
      + (classicalWeights P e c).c i * (1 - e.y i / s.y i) * P.dy s i =
    c i * (1 - e.z i) * ∑ j, P.W i j * e.y j *
        ((1 - s.z i) / (1 - e.z i) * (1 - s.y j / e.y j / (s.y i / e.y i))
          + s.y j / e.y j - s.y i / e.y i)
      - c i / e.x i * (s.x i - e.x i) ^ 2 * ∑ j, P.W i j * s.y j
      - c i * P.δ i * (P.γ i + P.δ i) / (e.x i * P.γ i) * (s.z i - e.z i) ^ 2 := by
  have hx := (he.x_pos hP i).ne'
  have hy := (he.y_pos hP i).ne'
  have hγ := (hP.γ_pos i).ne'
  have hs' := hs.ne'
  have h1z : 1 - e.z i ≠ 0 := by
    have := e.x_add_y_add_z i
    have := he.x_pos hP i
    have := he.y_pos hP i
    intro h; linarith
  have h1 := he.dy_eq_zero i
  have h2 := he.dz_eq_zero i
  simp only [Params.dy, Params.dz] at h1 h2
  have hsum : ∑ j, P.W i j * e.y j *
        ((1 - s.z i) / (1 - e.z i) * (1 - s.y j / e.y j / (s.y i / e.y i))
          + s.y j / e.y j - s.y i / e.y i) =
      ((1 - s.z i) / (1 - e.z i) - s.y i / e.y i) * ∑ j, P.W i j * e.y j
        + (1 - (1 - s.z i) / (1 - e.z i) * (e.y i / s.y i)) * ∑ j, P.W i j * s.y j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (he.y_pos hP j).ne'
    field_simp
    ring
  rw [hsum]
  simp only [classicalWeights, Params.dy, Params.dz]
  generalize ∑ j, P.W i j * s.y j = F
  generalize ∑ j, P.W i j * e.y j = G at h1 ⊢
  have hG : G = P.γ i * e.y i / e.x i := by rw [eq_div_iff hx]; linarith
  have hγe : P.γ i = P.δ i * e.z i / e.y i := by rw [eq_div_iff hy]; linarith
  have hδ := (hP.δ_pos i).ne'
  have hz := (he.z_pos hP i).ne'
  have hsx : s.x i = 1 - s.y i - s.z i := rfl
  have hex : e.x i = 1 - e.y i - e.z i := rfl
  rw [hG, hγe, hsx]
  rw [hex] at hx ⊢
  field_simp
  ring

end AnyNumber

/-! ### Two inequalities for real numbers -/

/-- The worst ratio `t` of the infection levels. -/
theorem ratio_le {p q t : ℝ} (ht : 0 < t) :
    p ^ 2 * (1 - t) + q ^ 2 * (1 - 1 / t) ≤ (p - q) ^ 2 := by
  have h : (p - q) ^ 2 - (p ^ 2 * (1 - t) + q ^ 2 * (1 - 1 / t)) = (p * t - q) ^ 2 / t := by
    field_simp
    ring
  have := div_nonneg (sq_nonneg (p * t - q)) ht.le
  linarith

/-- The step that uses the condition on the rates, with `A = 1 / Q`. -/
theorem sq_sub_lt {A B p q : ℝ} (hA : 1 < A) (hB : 1 < B) (h1 : A + 4 * B ≤ 4 * A * B)
    (h2 : 4 * A + B ≤ 4 * A * B) (hp : 0 ≤ p) (hq : 0 ≤ q) (hne : ¬(p = 1 ∧ q = 1)) :
    (p - q) ^ 2 < A * (1 - p ^ 2) ^ 2 + B * (1 - q ^ 2) ^ 2 := by
  -- the case of opposite sides, `p ≤ 1 ≤ q`
  have opp : ∀ {A B p q : ℝ}, 1 < A → 1 < B → A + 4 * B ≤ 4 * A * B → 0 ≤ p → p ≤ 1 → 1 < q →
      (p - q) ^ 2 < A * (1 - p ^ 2) ^ 2 + B * (1 - q ^ 2) ^ 2 := by
    intro A B p q hA hB h hp hp1 hq1
    have e1 : A * (1 - p) ^ 2 ≤ A * (1 - p ^ 2) ^ 2 := by
      have : (1 - p) ^ 2 * 1 ≤ (1 - p) ^ 2 * (1 + p) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ A)
      linarith [this, (by ring : A * ((1 - p) ^ 2 * (1 + p) ^ 2) = A * (1 - p ^ 2) ^ 2)]
    have e2 : 4 * B * (q - 1) ^ 2 < B * (1 - q ^ 2) ^ 2 := by
      have h0 : 0 < (q - 1) ^ 2 := by have := sub_pos.2 hq1; positivity
      have : (q - 1) ^ 2 * 4 < (q - 1) ^ 2 * (1 + q) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith) h0
      have := mul_lt_mul_of_pos_left this (by linarith : (0 : ℝ) < B)
      linarith [this, (by ring : B * ((q - 1) ^ 2 * (1 + q) ^ 2) = B * (1 - q ^ 2) ^ 2)]
    have e3 : (p - q) ^ 2 ≤ A * (1 - p) ^ 2 + 4 * B * (q - 1) ^ 2 := by
      -- `(A - 1) h² - 2 h m + (4 B - 1) m²` has discriminant at most zero
      have hA' : 0 < A - 1 := by linarith
      have key : 0 ≤ (A - 1) * (A * (1 - p) ^ 2 + 4 * B * (q - 1) ^ 2 - (p - q) ^ 2) := by
        have h5 : 0 ≤ (4 * A * B - A - 4 * B) * (q - 1) ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        have h6 := sq_nonneg ((A - 1) * (1 - p) - (q - 1))
        linarith [h5, h6, (by ring :
          (A - 1) * (A * (1 - p) ^ 2 + 4 * B * (q - 1) ^ 2 - (p - q) ^ 2) =
            ((A - 1) * (1 - p) - (q - 1)) ^ 2 + (4 * A * B - A - 4 * B) * (q - 1) ^ 2)]
      linarith [nonneg_of_mul_nonneg_right key hA']
    linarith
  -- a bound for one city alone
  have one : ∀ {A p : ℝ}, 1 < A → 0 ≤ p → (1 - p) ^ 2 ≤ A * (1 - p ^ 2) ^ 2 ∧
      (p ≠ 1 → (1 - p) ^ 2 < A * (1 - p ^ 2) ^ 2) := by
    intro A p hA hp
    have e1 : (1 - p) ^ 2 ≤ (1 - p ^ 2) ^ 2 := by
      have : (1 - p) ^ 2 * 1 ≤ (1 - p) ^ 2 * (1 + p) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      linarith [this, (by ring : (1 - p) ^ 2 * (1 + p) ^ 2 = (1 - p ^ 2) ^ 2)]
    have e2 := mul_nonneg (by linarith : (0 : ℝ) ≤ A - 1) (sq_nonneg (1 - p ^ 2))
    refine ⟨by linarith, fun hne => ?_⟩
    have h0 : 0 < (1 - p) ^ 2 := by have := sub_ne_zero.2 (Ne.symm hne); positivity
    have := mul_pos (by linarith : (0 : ℝ) < A - 1) (h0.trans_le e1)
    linarith
  obtain ⟨oA, oA'⟩ := one hA hp
  obtain ⟨oB, oB'⟩ := one hB hq
  have hsum : (1 - p) ^ 2 + (1 - q) ^ 2 < A * (1 - p ^ 2) ^ 2 + B * (1 - q ^ 2) ^ 2 := by
    rcases eq_or_ne p 1 with h | h
    · have := oB' fun h' => hne ⟨h, h'⟩
      linarith
    · have := oA' h
      linarith
  rcases le_or_gt p 1 with hp1 | hp1 <;> rcases le_or_gt q 1 with hq1 | hq1
  · nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hq1)]
  · exact opp hA hB h1 hp hp1 hq1
  · have := opp hB hA (by linarith) hq hq1 hp1
    linarith [(by ring : (q - p) ^ 2 = (p - q) ^ 2)]
  · nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hq1)]

/-! ### Two cities -/

/-- The other city. -/
def other : Fin 2 → Fin 2 := ![1, 0]

/-- `Q i = x* i z* i W i j y* j / ((γ i + δ i) (1 - z* i) y* i)` with `j` the other city. -/
noncomputable def couplingRatio (P : Params (Fin 2)) (e : State (Fin 2)) (i : Fin 2) : ℝ :=
  e.x i * e.z i * P.W i (other i) * e.y (other i) /
    ((P.γ i + P.δ i) * (1 - e.z i) * e.y i)

/-- **Condition B** for two cities. -/
def ClassicalCondition (P : Params (Fin 2)) (e : State (Fin 2)) : Prop :=
  ∀ i, couplingRatio P e i + couplingRatio P e (other i) / 4 ≤ 1

/-- The explicit weights: `c i = W j i * y* i * (1 - z* j)`, `a = c / x*`, `b = c δ / (x* γ)`. -/
noncomputable def twoCityWeights (P : Params (Fin 2)) (e : State (Fin 2)) : Weights (Fin 2) :=
  classicalWeights P e fun i => P.W (other i) i * e.y i * (1 - e.z (other i))

section TwoCities

variable {P : Params (Fin 2)} {e : State (Fin 2)}

/-- With two cities, irreducibility means that both infect each other. -/
theorem W_other_pos (hP : P.Valid) (i : Fin 2) : 0 < P.W i (other i) := by
  refine (hP.irreducible.nonneg _ _).lt_of_ne' fun h => ?_
  let _ := Matrix.toQuiver P.W
  obtain ⟨p, -⟩ := hP.irreducible.connected i (other i)
  have stay : ∀ k, Quiver.Path i k → k = i := by
    intro k p
    induction p with
    | nil => rfl
    | @cons j k _ a ih =>
      subst ih
      by_contra hk
      have hk' : k = other j := by
        revert hk; fin_cases j <;> fin_cases k <;> simp [other]
      have := a.down
      rw [hk', h] at this
      exact lt_irrefl _ this
  have := stay _ p
  revert this
  fin_cases i <;> simp [other]

theorem one_sub_z_pos (hP : P.Valid) (he : P.IsEndemic e) (i : Fin 2) : 0 < 1 - e.z i := by
  have := e.x_add_y_add_z i
  have := he.x_pos hP i
  have := he.y_pos hP i
  linarith

theorem twoCityWeights_pos (hP : P.Valid) (he : P.IsEndemic e) : (twoCityWeights P e).Pos := by
  refine classicalWeights_pos hP he fun i => ?_
  have hW : 0 < P.W (other i) i := by
    have := W_other_pos hP (other i)
    have h : other (other i) = i := by fin_cases i <;> rfl
    rwa [h] at this
  exact mul_pos (mul_pos hW (he.y_pos hP i)) (one_sub_z_pos hP he _)

theorem couplingRatio_pos (hP : P.Valid) (he : P.IsEndemic e) (i : Fin 2) :
    0 < couplingRatio P e i := by
  have := he.x_pos hP i
  have := he.z_pos hP i
  have := he.y_pos hP i
  have := he.y_pos hP (other i)
  have := W_other_pos hP i
  have := one_sub_z_pos hP he i
  have := hP.γ_pos i
  have := hP.δ_pos i
  unfold couplingRatio
  positivity

/-- **Formula for `V'`** with the explicit weights, `t` being the ratio of `y 1 / y* 1` and
`y 0 / y* 0`, and `g i = (1 - z i) / (1 - z* i)`. -/
theorem twoCity_Vdot (hP : P.Valid) (he : P.IsEndemic e) {s : State (Fin 2)}
    (hs : ∀ i, 0 < s.y i) :
    Vdot P (twoCityWeights P e) e s =
      P.W 0 1 * P.W 1 0 * e.y 0 * e.y 1 * (1 - e.z 0) * (1 - e.z 1) *
        ((1 - s.z 0) / (1 - e.z 0) * (1 - s.y 1 / e.y 1 / (s.y 0 / e.y 0))
          + (1 - s.z 1) / (1 - e.z 1) * (1 - 1 / (s.y 1 / e.y 1 / (s.y 0 / e.y 0)))
          - 1 / couplingRatio P e 0 * (1 - (1 - s.z 0) / (1 - e.z 0)) ^ 2
          - 1 / couplingRatio P e 1 * (1 - (1 - s.z 1) / (1 - e.z 1)) ^ 2)
      - (P.W 1 0 * e.y 0 * (1 - e.z 1) / e.x 0 * (s.x 0 - e.x 0) ^ 2 * ∑ j, P.W 0 j * s.y j
        + P.W 0 1 * e.y 1 * (1 - e.z 0) / e.x 1 * (s.x 1 - e.x 1) ^ 2 *
          ∑ j, P.W 1 j * s.y j) := by
  have hq : ∀ i, (P.W (other i) i * e.y i * (1 - e.z (other i))) * P.δ i * (P.γ i + P.δ i)
        / (e.x i * P.γ i) * (s.z i - e.z i) ^ 2 =
      P.W i (other i) * P.W (other i) i * e.y i * e.y (other i) * (1 - e.z i)
        * (1 - e.z (other i)) * (1 / couplingRatio P e i * (1 - (1 - s.z i) / (1 - e.z i)) ^ 2) := by
    intro i
    have hx := (he.x_pos hP i).ne'
    have hy := (he.y_pos hP i).ne'
    have hyj := (he.y_pos hP (other i)).ne'
    have hz := (he.z_pos hP i).ne'
    have h1z := (one_sub_z_pos hP he i).ne'
    have hδ := (hP.δ_pos i).ne'
    have hγδ : P.γ i + P.δ i ≠ 0 := (add_pos (hP.γ_pos i) (hP.δ_pos i)).ne'
    have hγ := (hP.γ_pos i).ne'
    have hW := (W_other_pos hP i).ne'
    have h2 := he.dz_eq_zero i
    simp only [Params.dz] at h2
    have hδe : P.δ i = P.γ i * e.y i / e.z i := by rw [eq_div_iff hz]; linarith
    have hu : 1 - (1 - s.z i) / (1 - e.z i) = (s.z i - e.z i) / (1 - e.z i) := by
      field_simp
      ring
    rw [hu]
    unfold couplingRatio
    generalize P.γ i + P.δ i = D at hγδ ⊢
    rw [hδe]
    field_simp
  have h0 := hq 0
  have h1 := hq 1
  have t0 := cityTerm_eq hP he (fun i => P.W (other i) i * e.y i * (1 - e.z (other i))) 0 (hs 0)
  have t1 := cityTerm_eq hP he (fun i => P.W (other i) i * e.y i * (1 - e.z (other i))) 1 (hs 1)
  rw [Vdot, Fin.sum_univ_two]
  unfold twoCityWeights
  rw [t0, t1]
  simp only [other, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
  rw [h0, h1, Fin.sum_univ_two (fun j => P.W 0 j * e.y j * _),
    Fin.sum_univ_two (fun j => P.W 1 j * e.y j * _)]
  have hv0 : s.y 0 / e.y 0 ≠ 0 := (div_pos (hs 0) (he.y_pos hP 0)).ne'
  have hv1 : s.y 1 / e.y 1 ≠ 0 := (div_pos (hs 1) (he.y_pos hP 1)).ne'
  rw [div_self hv0, div_self hv1, one_div_div]
  ring

/-- **Two cities:** under `ClassicalCondition` the function `V` with the explicit weights strictly
decreases at every admissible state with infection in both cities, except at the equilibrium. -/
theorem twoCity_strictlyDecreasing (hP : P.Valid) (he : P.IsEndemic e)
    (hB : ClassicalCondition P e) : VStrictlyDecreasing P (twoCityWeights P e) e := by
  intro s hs hy hne
  rw [twoCity_Vdot hP he hy]
  have hF : ∀ i, 0 < ∑ j, P.W i j * s.y j := fun i =>
    Finset.sum_pos' (fun j _ => mul_nonneg (hP.irreducible.nonneg i j) (hy j).le)
      ⟨other i, Finset.mem_univ _, mul_pos (W_other_pos hP i) (hy _)⟩
  have hF0 := hF 0
  have hF1 := hF 1
  have hW0 : 0 < P.W 0 1 := W_other_pos hP 0
  have hW1 : 0 < P.W 1 0 := W_other_pos hP 1
  have hy0 := he.y_pos hP 0
  have hy1 := he.y_pos hP 1
  have hx0 := he.x_pos hP 0
  have hx1 := he.x_pos hP 1
  have hz0 := one_sub_z_pos hP he 0
  have hz1 := one_sub_z_pos hP he 1
  have hQ0 := couplingRatio_pos hP he 0
  have hQ1 := couplingRatio_pos hP he 1
  have hB0 : couplingRatio P e 0 + couplingRatio P e 1 / 4 ≤ 1 := hB 0
  have hB1 : couplingRatio P e 1 + couplingRatio P e 0 / 4 ≤ 1 := hB 1
  generalize couplingRatio P e 0 = Q0 at *
  generalize couplingRatio P e 1 = Q1 at *
  have ht : 0 < s.y 1 / e.y 1 / (s.y 0 / e.y 0) :=
    div_pos (div_pos (hy 1) hy1) (div_pos (hy 0) hy0)
  generalize s.y 1 / e.y 1 / (s.y 0 / e.y 0) = t at *
  have hg : ∀ i, 0 ≤ (1 - s.z i) / (1 - e.z i) := fun i => by
    have h1 := s.x_add_y_add_z i
    have h2 := hs.x_nonneg i
    have h3 := hs.y_nonneg i
    exact div_nonneg (by linarith) (one_sub_z_pos hP he i).le
  have hK : 0 < P.W 0 1 * P.W 1 0 * e.y 0 * e.y 1 * (1 - e.z 0) * (1 - e.z 1) := by positivity
  have hS0 : 0 ≤ P.W 1 0 * e.y 0 * (1 - e.z 1) / e.x 0 * (s.x 0 - e.x 0) ^ 2 *
      ∑ j, P.W 0 j * s.y j := by positivity
  have hS1 : 0 ≤ P.W 0 1 * e.y 1 * (1 - e.z 0) / e.x 1 * (s.x 1 - e.x 1) ^ 2 *
      ∑ j, P.W 1 j * s.y j := by positivity
  by_cases hz : s.z 0 = e.z 0 ∧ s.z 1 = e.z 1
  · -- `z = z*`: some `x i` differs from `x* i`
    rw [hz.1, hz.2, div_self hz0.ne', div_self hz1.ne']
    have hr := ratio_le (p := 1) (q := 1) ht
    have hR := mul_nonneg hK.le (by linarith : (0 : ℝ) ≤ -(1 * (1 - t) + 1 * (1 - 1 / t)))
    have hor : s.x 0 ≠ e.x 0 ∨ s.x 1 ≠ e.x 1 := by
      by_contra! hall
      refine hne (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · have h1 := s.x_add_y_add_z i
        have h2 := e.x_add_y_add_z i
        change s.y i = e.y i
        fin_cases i
        · have := hall.1; have := hz.1; simp only [Fin.zero_eta] at *; linarith
        · have := hall.2; have := hz.2; simp only [Fin.mk_one] at *; linarith
      · fin_cases i
        exacts [hz.1, hz.2]
    rcases hor with h | h
    · have : 0 < P.W 1 0 * e.y 0 * (1 - e.z 1) / e.x 0 * (s.x 0 - e.x 0) ^ 2 *
          ∑ j, P.W 0 j * s.y j := by
        have := sub_ne_zero.2 h
        positivity
      linarith
    · have : 0 < P.W 0 1 * e.y 1 * (1 - e.z 0) / e.x 1 * (s.x 1 - e.x 1) ^ 2 *
          ∑ j, P.W 1 j * s.y j := by
        have := sub_ne_zero.2 h
        positivity
      linarith
  · -- otherwise the first bracket is negative
    have hroot : ¬(√((1 - s.z 0) / (1 - e.z 0)) = 1 ∧ √((1 - s.z 1) / (1 - e.z 1)) = 1) := by
      rintro ⟨h0, h1⟩
      rw [Real.sqrt_eq_one, div_eq_one_iff_eq hz0.ne'] at h0
      rw [Real.sqrt_eq_one, div_eq_one_iff_eq hz1.ne'] at h1
      exact hz ⟨by linarith, by linarith⟩
    have hA0 : 1 < 1 / Q0 := by rw [lt_div_iff₀ hQ0]; linarith
    have hA1 : 1 < 1 / Q1 := by rw [lt_div_iff₀ hQ1]; linarith
    have hAB : 1 / Q0 + 4 * (1 / Q1) ≤ 4 * (1 / Q0) * (1 / Q1) := by
      have h : 4 * (1 / Q0) * (1 / Q1) - (1 / Q0 + 4 * (1 / Q1)) =
          4 * (1 - (Q0 + Q1 / 4)) / (Q0 * Q1) := by field_simp; ring
      have := div_nonneg (by linarith : 0 ≤ 4 * (1 - (Q0 + Q1 / 4))) (mul_pos hQ0 hQ1).le
      linarith
    have hBA : 4 * (1 / Q0) + 1 / Q1 ≤ 4 * (1 / Q0) * (1 / Q1) := by
      have h : 4 * (1 / Q0) * (1 / Q1) - (4 * (1 / Q0) + 1 / Q1) =
          4 * (1 - (Q1 + Q0 / 4)) / (Q0 * Q1) := by field_simp
      have := div_nonneg (by linarith : 0 ≤ 4 * (1 - (Q1 + Q0 / 4))) (mul_pos hQ0 hQ1).le
      linarith
    have h1 := sq_sub_lt hA0 hA1 hAB hBA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hroot
    have h2 := ratio_le (p := √((1 - s.z 0) / (1 - e.z 0))) (q := √((1 - s.z 1) / (1 - e.z 1))) ht
    rw [Real.sq_sqrt (hg 0), Real.sq_sqrt (hg 1)] at h1 h2
    have := mul_pos hK (sub_pos.2 (h2.trans_lt h1))
    linarith

/-- **Two cities:** under `ClassicalCondition`, `V' ≤ 0`. -/
theorem twoCity_nonincreasing (hP : P.Valid) (he : P.IsEndemic e)
    (hB : ClassicalCondition P e) : VNonincreasing P (twoCityWeights P e) e := by
  intro s hs hy
  rcases eq_or_ne s e with rfl | hne
  · have h0 : ∀ i, P.dy s i = 0 := he.dy_eq_zero
    have h1 : ∀ i, P.dz s i = 0 := he.dz_eq_zero
    simp [Vdot, h0, h1]
  · exact (twoCity_strictlyDecreasing hP he hB s hs hy hne).le

/-- `Q i` is at most `γ i ^ 2 / (δ i (γ i + δ i))`, whatever `W` is. -/
theorem couplingRatio_le (hP : P.Valid) (he : P.IsEndemic e) (i : Fin 2) :
    couplingRatio P e i ≤ P.γ i ^ 2 / (P.δ i * (P.γ i + P.δ i)) := by
  have hx := he.x_pos hP i
  have hy := he.y_pos hP i
  have hz := he.z_pos hP i
  have h1z := one_sub_z_pos hP he i
  have hγ := hP.γ_pos i
  have hδ := hP.δ_pos i
  have h1 := he.dy_eq_zero i
  have h2 := he.dz_eq_zero i
  simp only [Params.dy, Params.dz] at h1 h2
  -- infections from the other city are at most all infections, `γ i * y* i`
  have hle : P.W i (other i) * e.y (other i) ≤ ∑ j, P.W i j * e.y j :=
    Finset.single_le_sum (f := fun j => P.W i j * e.y j)
      (fun j _ => mul_nonneg (hP.irreducible.nonneg i j) (he.y_pos hP j).le) (Finset.mem_univ _)
  have hin : e.x i * (P.W i (other i) * e.y (other i)) ≤ P.γ i * e.y i := by
    have := mul_le_mul_of_nonneg_left hle hx.le
    linarith
  have hyz : e.y i ≤ 1 - e.z i := by linarith [e.x_add_y_add_z i]
  unfold couplingRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc e.x i * e.z i * P.W i (other i) * e.y (other i) * (P.δ i * (P.γ i + P.δ i))
      = e.x i * (P.W i (other i) * e.y (other i)) * (P.δ i * e.z i) * (P.γ i + P.δ i) := by ring
    _ ≤ P.γ i * e.y i * (P.δ i * e.z i) * (P.γ i + P.δ i) := by gcongr
    _ = P.γ i ^ 2 * (P.γ i + P.δ i) * e.y i * e.y i := by
        rw [show P.δ i * e.z i = P.γ i * e.y i by linarith]; ring
    _ ≤ P.γ i ^ 2 * (P.γ i + P.δ i) * e.y i * (1 - e.z i) := by gcongr
    _ = P.γ i ^ 2 * ((P.γ i + P.δ i) * (1 - e.z i) * e.y i) := by ring

/-- `ClassicalCondition` holds for every `W` if immunity is lost at least `3/4` as fast as people
recover. -/
theorem classicalCondition_of_rates (hP : P.Valid) (he : P.IsEndemic e)
    (h : ∀ i, 3 / 4 * P.γ i ≤ P.δ i) : ClassicalCondition P e := by
  have hq : ∀ i, couplingRatio P e i ≤ 4 / 5 := fun i => by
    have hγ := hP.γ_pos i
    have hδ := hP.δ_pos i
    refine (couplingRatio_le hP he i).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [h i, mul_nonneg (sub_nonneg.2 (h i)) hγ.le, sq_nonneg (P.δ i - 3 / 4 * P.γ i)]
  intro i
  linarith [hq i, hq (other i)]

/-- **Two cities, condition on the rates only:** if `3 / 4 * γ i ≤ δ i` in both cities, then for
every irreducible `W` the classical form of `V` works, with strict decrease and explicit weights. -/
theorem twoCity_strictlyDecreasing_of_rates (hP : P.Valid) (h : ∀ i, 3 / 4 * P.γ i ≤ P.δ i)
    (he : P.IsEndemic e) :
    (twoCityWeights P e).Pos ∧ VStrictlyDecreasing P (twoCityWeights P e) e :=
  ⟨twoCityWeights_pos hP he,
    twoCity_strictlyDecreasing hP he (classicalCondition_of_rates hP he h)⟩

/-- **Two cities:** a weaker consequence, as a statement about the parameters alone. It only gives
`V' ≤ 0`, not `V' < 0` away from the equilibrium. -/
theorem twoCity_hasLyapunovWeights (hP : P.Valid) (h : ∀ i, 3 / 4 * P.γ i ≤ P.δ i) :
    HasLyapunovWeights P := fun _ he =>
  ⟨_, twoCityWeights_pos hP he,
    twoCity_nonincreasing hP he (classicalCondition_of_rates hP he h)⟩

end TwoCities

end SIRS
