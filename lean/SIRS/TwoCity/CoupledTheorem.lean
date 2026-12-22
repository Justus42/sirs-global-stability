module

public import SIRS.TwoCity.Coupled
public import SIRS.TwoCity.CoupledCore

@[expose] public section

/-!
# Two cities: the coupled function decreases beyond rank one

The statements in plain words are in `stufe1/gekoppelt/SATZ.md` (German); the names below follow it.
Cities 1 and 2 of the text are `0` and `1` here.

* `strictlyDecreasing_of_condB0`: an explicit neighbourhood of the case "rank one, equal `γ`"
* `strictlyDecreasing_of_condB`: a larger condition, twelve numbers to be checked
* `strictlyDecreasing_of_rankOne`: the case of Gatti and Como (**known**, arXiv:2604.21065, Prop. 2)
-/

namespace SIRS.TwoCity

variable (P : Params (Fin 2)) (e : State (Fin 2)) (μ : Fin 2 → ℝ)

/-! ### Quantities computed from the rates and the equilibrium -/

/-- Normalisation of `p`. -/
def N : ℝ := e.x 1 * P.W 1 0 * e.y 0 ^ 2 + e.x 0 * P.W 0 1 * e.y 1 ^ 2

/-- The left eigenvector of `diag(x*) W - diag(γ)`, normalised to `p 0 * y* 0 + p 1 * y* 1 = 1`. -/
noncomputable def p : Fin 2 → ℝ :=
  ![e.x 1 * P.W 1 0 * e.y 0 / N P e, e.x 0 * P.W 0 1 * e.y 1 / N P e]

/-- Force of infection at the equilibrium. -/
def I (i : Fin 2) : ℝ := P.W i 0 * e.y 0 + P.W i 1 * e.y 1

/-- Rescaled infection rates. -/
noncomputable def b (i j : Fin 2) : ℝ := P.W i j / p P e j

/-- Deviation from the case "rank one, equal `γ`". -/
noncomputable def m (i : Fin 2) : ℝ := b P e i 0 - b P e i 1

/-- `p i * x* i`. -/
noncomputable def Px (i : Fin 2) : ℝ := p P e i * e.x i

/-- `δ i * (γ i + δ i) / γ i`. -/
noncomputable def k (i : Fin 2) : ℝ := P.δ i * (P.γ i + P.δ i) / P.γ i

/-- Share of city 1 in `h` at the equilibrium. -/
noncomputable def θ : ℝ := p P e 0 * e.y 0

/-- Factor of the quadratic terms of `a i`. -/
noncomputable def A (i : Fin 2) : ℝ := (1 - μ i) / Px P e i

/-- Factor of the quadratic terms of `c i`. -/
noncomputable def K (i : Fin 2) : ℝ := A P e μ i * k P i

/-- The weights of `V`: those of Gatti and Como are the case `μ = 0`. -/
noncomputable def weights : CoupledWeights (Fin 2) where
  p := p P e
  α i := (1 - μ i) * p P e i / e.x i
  β i := (1 - μ i) * p P e i / e.x i * (P.δ i / P.γ i)

/-! ### The conditions -/

/-- The quadratic form `F_j` of condition (B1). -/
noncomputable def F (η : ℝ) (j : Fin 2) (a c : Fin 2 → ℝ) : ℝ :=
  ∑ i, (η * A P e μ i * b P e i j * a i ^ 2 + K P e μ i * c i ^ 2
    + (a 0 + a 1 + c 0 + c 1) * (b P e i j - (1 - μ i) * I P e i) * a i
    + (θ P e * (a 0 + a 1 + c 0 + c 1) - a 0 - c 0) * (1 - μ i) * m P e i * a i)

/-- `w_1 = 1 - θ` and `w_2 = -θ`: the ends of the range of `p 0 * y 0 / h - θ`. -/
noncomputable def w : Fin 2 → ℝ := ![1 - θ P e, -θ P e]

/-- The numbers `L_i` of condition (B2). -/
noncomputable def L (η : ℝ) (j l i : Fin 2) : ℝ :=
  b P e i j - (1 - μ i) * I P e i + η / (1 - η) * (1 - μ i) * (b P e i l - I P e i)

/-- The numbers `r_i` of condition (B2). -/
noncomputable def r (η : ℝ) (l : Fin 2) : Fin 2 → ℝ :=
  ![θ P e - η / (1 - η) * w P e l, 1 - θ P e + η / (1 - η) * w P e l]

/-- **Condition B.** `μ` and `η` can be chosen freely. `form_pos` says that two explicit quadratic
forms in four variables are positive definite; `corner` consists of four inequalities. -/
structure CondB (η : ℝ) : Prop where
  μ_lt : ∀ i, μ i < 1
  η_pos : 0 < η
  η_lt : η < 1
  form_pos : ∀ j, ∀ a c : Fin 2 → ℝ, ¬(a = 0 ∧ c = 0) → 0 < F P e μ η j a c
  corner : ∀ j l, max 0 ((1 - μ 1) * m P e 1 - (1 - μ 0) * m P e 0) * (η / (1 - η) * w P e l) ^ 2 <
    ∑ i, (L P e μ η j l i * r P e η l i - L P e μ η j l i ^ 2 / (4 * K P e μ i))

/-- `κ = min over i of { I_i / 2, k_i / (4 P_i) }`. -/
noncomputable def κ : ℝ :=
  min (min (I P e 0 / 2) (I P e 1 / 2)) (min (k P 0 / (4 * Px P e 0)) (k P 1 / (4 * Px P e 1)))

/-- **Condition B0**, an explicit neighbourhood of the case "rank one, equal `γ`" (`m = 0`). -/
structure CondB0 : Prop where
  small : ∀ l, 18 * |m P e l| < κ P e
  small' : ∀ i j l, 24 * |m P e l| * Px P e i < b P e i j

/-! ### Basic facts -/

variable {P e μ}

/-- In an irreducible network of two cities each city infects the other. -/
theorem W_pos_of_ne (hP : P.Valid) {i j : Fin 2} (hij : i ≠ j) : 0 < P.W i j := by
  refine (hP.irreducible.nonneg i j).lt_of_ne' fun h0 => ?_
  let _ := Matrix.toQuiver P.W
  obtain ⟨q, -⟩ := hP.irreducible.connected i j
  have : ∀ l, Quiver.Path i l → l = i := by
    intro l q
    induction q with
    | nil => rfl
    | @cons a c _ f ih =>
      subst ih
      by_contra hc
      have : c = j := by omega
      subst this
      have hf : 0 < P.W a c := f.down
      exact hf.ne' h0
  exact hij (this j q).symm

section
variable (hP : P.Valid) (he : P.IsEndemic e)
include hP he

theorem N_pos : 0 < N P e := by
  have h1 := W_pos_of_ne hP (show (1 : Fin 2) ≠ 0 by decide)
  have h2 := W_pos_of_ne hP (show (0 : Fin 2) ≠ 1 by decide)
  have := he.x_pos hP 0; have := he.x_pos hP 1
  have := he.y_pos hP 0; have := he.y_pos hP 1
  unfold N; positivity

theorem p_pos (i : Fin 2) : 0 < p P e i := by
  have h0 := N_pos hP he
  have h1 := W_pos_of_ne hP (show (1 : Fin 2) ≠ 0 by decide)
  have h2 := W_pos_of_ne hP (show (0 : Fin 2) ≠ 1 by decide)
  have := he.x_pos hP 0; have := he.x_pos hP 1
  have := he.y_pos hP 0; have := he.y_pos hP 1
  fin_cases i <;> simp only [p, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] <;> positivity

theorem p_dot_y : p P e 0 * e.y 0 + p P e 1 * e.y 1 = 1 := by
  have h0 := (N_pos hP he).ne'
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  unfold N; ring

theorem h_eq_one : (weights P e μ).h e = 1 := by
  simp only [CoupledWeights.h, weights, Fin.sum_univ_two]
  exact p_dot_y hP he

omit hP in
theorem eq_infection (i : Fin 2) : e.x i * (P.W i 0 * e.y 0 + P.W i 1 * e.y 1) = P.γ i * e.y i := by
  have := he.dy_eq_zero i
  simp only [Params.dy, Fin.sum_univ_two] at this
  linarith

/-- `p` is a left eigenvector. -/
theorem p_left (j : Fin 2) :
    p P e 0 * e.x 0 * P.W 0 j + p P e 1 * e.x 1 * P.W 1 j = P.γ j * p P e j := by
  have h0 := (N_pos hP he).ne'
  have e0 := eq_infection he 0
  have e1 := eq_infection he 1
  fin_cases j <;> simp only [p, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] <;> field_simp
  · linear_combination e.x 1 * P.W 1 0 * e0
  · linear_combination e.x 0 * P.W 0 1 * e1

theorem I_pos (i : Fin 2) : 0 < I P e i := by
  have h := eq_infection he i
  have := mul_pos (hP.γ_pos i) (he.y_pos hP i)
  rw [← h] at this
  exact pos_of_mul_pos_right this (he.x_pos hP i).le

theorem Px_pos (i : Fin 2) : 0 < Px P e i := mul_pos (p_pos hP he i) (he.x_pos hP i)

omit he in
theorem k_pos (i : Fin 2) : 0 < k P i := by
  have := hP.γ_pos i; have := hP.δ_pos i
  unfold k; positivity

theorem b_nonneg (i j : Fin 2) : 0 ≤ b P e i j :=
  div_nonneg (hP.irreducible.nonneg i j) (p_pos hP he j).le

theorem b_mul_p (i j : Fin 2) : b P e i j * p P e j = P.W i j :=
  div_mul_cancel₀ _ (p_pos hP he j).ne'

theorem one_sub_θ : 1 - θ P e = p P e 1 * e.y 1 := by
  have := p_dot_y hP he
  unfold θ; linarith

theorem I_eq (i : Fin 2) : I P e i = θ P e * b P e i 0 + (1 - θ P e) * b P e i 1 := by
  rw [one_sub_θ hP he, I, θ, ← b_mul_p hP he i 0, ← b_mul_p hP he i 1]; ring

theorem θ_mem : 0 < θ P e ∧ θ P e < 1 := by
  have h0 := mul_pos (p_pos hP he 0) (he.y_pos hP 0)
  have h1 := mul_pos (p_pos hP he 1) (he.y_pos hP 1)
  have := one_sub_θ hP he
  exact ⟨h0, by linarith⟩

/-- `m` measures both deviations: `P_1 m_1 + P_2 m_2 = γ_1 - γ_2`. -/
theorem m_eq_γ : Px P e 0 * m P e 0 + Px P e 1 * m P e 1 = P.γ 0 - P.γ 1 := by
  have h0 := p_left hP he 0
  have h1 := p_left hP he 1
  have q0 := (p_pos hP he 0).ne'
  have q1 := (p_pos hP he 1).ne'
  have e0 : Px P e 0 * b P e 0 0 + Px P e 1 * b P e 1 0 = P.γ 0 := by
    unfold b Px; field_simp; linarith
  have e1 : Px P e 0 * b P e 0 1 + Px P e 1 * b P e 1 1 = P.γ 1 := by
    unfold b Px; field_simp; linarith
  unfold m; linarith

theorem weights_pos (hμ : ∀ i, μ i < 1) : (weights P e μ).Pos := by
  have hα : ∀ i, 0 < (1 - μ i) * p P e i / e.x i := fun i =>
    div_pos (mul_pos (sub_pos.2 (hμ i)) (p_pos hP he i)) (he.x_pos hP i)
  exact ⟨p_pos hP he, hα, fun i => mul_pos (hα i) (div_pos (hP.δ_pos i) (hP.γ_pos i))⟩

/-! ### The identity for `V'` -/

omit hP he in
/-- Contribution of one city, before the cities are put together. `J` is the force of infection. -/
theorem city_identity {x x₀ z z₀ J I₀ γ δ q l y y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hγ : γ ≠ 0) (hq : q ≠ 0)
    (hxyz : x + y + z = 1) (hxyz₀ : x₀ + y₀ + z₀ = 1) (e1 : x₀ * I₀ = γ * y₀)
    (e2 : γ * y₀ = δ * z₀) :
    l * q / x₀ * (x - x₀) * (-(x * J - γ * y + (γ * y - δ * z)))
      + l * q / x₀ * (δ / γ) * (z - z₀) * (γ * y - δ * z) =
    -(l / (q * x₀) * J * (q * (x - x₀)) ^ 2
      + l / (q * x₀) * (δ * (γ + δ) / γ) * (q * (z - z₀)) ^ 2)
      - l * (J - I₀) * (q * (x - x₀)) := by
  have h1 : y - y₀ = -(x - x₀) - (z - z₀) := by linarith
  have h2 : -(x * J - γ * y + (γ * y - δ * z)) = -(x - x₀) * J - x₀ * (J - I₀) + δ * (z - z₀) := by
    linear_combination -e1 - e2
  have h3 : γ * y - δ * z = -γ * (x - x₀) - (γ + δ) * (z - z₀) := by
    linear_combination γ * h1 + e2
  rw [h2, h3]
  field_simp
  ring

/-- **The identity (1)**: `V'` is minus the form `Q`. -/
theorem coupledVdot_eq {s : State (Fin 2)} (hs : 0 < (weights P e μ).h s) :
    coupledVdot P (weights P e μ) e s =
      -Core.Q (θ P e) (A P e μ 0) (A P e μ 1) (K P e μ 0) (K P e μ 1) (1 - μ 0) (1 - μ 1)
        (b P e 0 0) (b P e 0 1) (b P e 1 0) (b P e 1 1) (I P e 0) (I P e 1)
        ((weights P e μ).h s) (p P e 0 * s.y 0 / (weights P e μ).h s)
        (p P e 0 * (s.x 0 - e.x 0)) (p P e 1 * (s.x 1 - e.x 1))
        (p P e 0 * (s.z 0 - e.z 0)) (p P e 1 * (s.z 1 - e.z 1)) := by
  have hc : ∀ i, (weights P e μ).α i * (s.x i - e.x i) * (-(P.dy s i + P.dz s i))
      + (weights P e μ).β i * (s.z i - e.z i) * P.dz s i =
      -(A P e μ i * (P.W i 0 * s.y 0 + P.W i 1 * s.y 1) * (p P e i * (s.x i - e.x i)) ^ 2
        + K P e μ i * (p P e i * (s.z i - e.z i)) ^ 2)
      - (1 - μ i) * (P.W i 0 * s.y 0 + P.W i 1 * s.y 1 - I P e i)
        * (p P e i * (s.x i - e.x i)) := fun i => by
    have e2 := he.dz_eq_zero i
    simp only [Params.dz] at e2
    have := city_identity (J := P.W i 0 * s.y 0 + P.W i 1 * s.y 1) (l := 1 - μ i)
      (he.x_pos hP i).ne' (hP.γ_pos i).ne' (p_pos hP he i).ne' (s.x_add_y_add_z i)
      (e.x_add_y_add_z i) (eq_infection he i) (by linarith : P.γ i * e.y i = P.δ i * e.z i)
    simp only [weights, Params.dy, Params.dz, Fin.sum_univ_two, A, K, k, Px, I]
    exact this
  have hh : ∑ i, (weights P e μ).p i * P.dy s i =
      (P.W 0 0 * s.y 0 + P.W 0 1 * s.y 1) * (p P e 0 * (s.x 0 - e.x 0))
        + (P.W 1 0 * s.y 0 + P.W 1 1 * s.y 1) * (p P e 1 * (s.x 1 - e.x 1)) := by
    simp only [weights, Params.dy, Fin.sum_univ_two]
    linear_combination s.y 0 * p_left hP he 0 + s.y 1 * p_left hP he 1
  unfold coupledVdot
  rw [hh, h_eq_one hP he, Fin.sum_univ_two, hc 0, hc 1]
  have hdef : (weights P e μ).h s = p P e 0 * s.y 0 + p P e 1 * s.y 1 := by
    simp only [CoupledWeights.h, weights, Fin.sum_univ_two]
  obtain ⟨h, hh'⟩ : ∃ h, h = (weights P e μ).h s := ⟨_, rfl⟩
  rw [← hh'] at hs hdef ⊢
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = p P e 0 * s.y 0 / h := ⟨_, rfl⟩
  rw [← hσ]
  have h1 : p P e 0 * s.y 0 = h * σ := by rw [hσ]; field_simp
  have h2 : p P e 1 * s.y 1 = h * (1 - σ) := by linarith
  have hJ : ∀ i, P.W i 0 * s.y 0 + P.W i 1 * s.y 1 =
      h * (σ * b P e i 0 + (1 - σ) * b P e i 1) := fun i => by
    rw [← b_mul_p hP he i 0, ← b_mul_p hP he i 1]
    linear_combination b P e i 0 * h1 + b P e i 1 * h2
  rw [hJ 0, hJ 1]
  have h3 : (1 - 1 / h) * h = h - 1 := by field_simp
  unfold Core.Q
  rw [I_eq hP he 0, I_eq hP he 1]
  linear_combination ((σ * b P e 0 0 + (1 - σ) * b P e 0 1) * (p P e 0 * (s.x 0 - e.x 0))
    + (σ * b P e 1 0 + (1 - σ) * b P e 1 1) * (p P e 1 * (s.x 1 - e.x 1))) * h3

/-- Positivity of `Q` for all states gives strict decrease of `V`. -/
theorem strictlyDecreasing_of_Q
    (H : ∀ h s a₁ a₂ c₁ c₂ : ℝ, 0 < h → 0 ≤ s → s ≤ 1 → 1 - h = a₁ + a₂ + c₁ + c₂ →
      h * (s - θ P e) = θ P e * (1 - h) - a₁ - c₁ → ¬(a₁ = 0 ∧ a₂ = 0 ∧ c₁ = 0 ∧ c₂ = 0) →
      0 < Core.Q (θ P e) (A P e μ 0) (A P e μ 1) (K P e μ 0) (K P e μ 1) (1 - μ 0) (1 - μ 1)
        (b P e 0 0) (b P e 0 1) (b P e 1 0) (b P e 1 1) (I P e 0) (I P e 1) h s a₁ a₂ c₁ c₂) :
    CoupledStrictlyDecreasing P (weights P e μ) e := by
  intro s hy hne hse
  have hp0 := p_pos hP he 0
  have hp1 := p_pos hP he 1
  have hh : 0 < (weights P e μ).h s := CoupledWeights.h_pos (p_pos hP he) hy hne
  have hdef : (weights P e μ).h s = p P e 0 * s.y 0 + p P e 1 * s.y 1 := by
    simp only [CoupledWeights.h, weights, Fin.sum_univ_two]
  rw [coupledVdot_eq hP he hh, neg_lt_zero]
  have n0 := mul_nonneg hp0.le (hy 0)
  have n1 := mul_nonneg hp1.le (hy 1)
  have hpy := p_dot_y hP he
  have s0 : s.y 0 - e.y 0 = -(s.x 0 - e.x 0) - (s.z 0 - e.z 0) := by
    linarith [s.x_add_y_add_z 0, e.x_add_y_add_z 0]
  have s1 : s.y 1 - e.y 1 = -(s.x 1 - e.x 1) - (s.z 1 - e.z 1) := by
    linarith [s.x_add_y_add_z 1, e.x_add_y_add_z 1]
  refine H _ _ _ _ _ _ hh (div_nonneg n0 hh.le) ((div_le_one hh).2 (by linarith)) ?_ ?_ ?_
  · rw [hdef]
    linear_combination -hpy - p P e 0 * s0 - p P e 1 * s1
  · rw [mul_sub, mul_div_cancel₀ _ hh.ne']
    unfold θ
    linear_combination p P e 0 * s0
  · rintro ⟨h1, h2, h3, h4⟩
    have x0 := (mul_eq_zero.1 h1).resolve_left hp0.ne'
    have x1 := (mul_eq_zero.1 h2).resolve_left hp1.ne'
    have z0 := (mul_eq_zero.1 h3).resolve_left hp0.ne'
    have z1 := (mul_eq_zero.1 h4).resolve_left hp1.ne'
    refine hse (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · change s.y i = e.y i
      fin_cases i
      · change s.y 0 = e.y 0; linarith
      · change s.y 1 = e.y 1; linarith
    · change s.z i = e.z i
      fin_cases i
      · change s.z 0 = e.z 0; linarith
      · change s.z 1 = e.z 1; linarith

/-! ### The theorems -/

/-- **Satz 2.** Under condition B, `V' < 0` at every state with `y ≥ 0`, `y ≠ 0` except `e`. -/
theorem strictlyDecreasing_of_condB {η : ℝ} (hB : CondB P e μ η) :
    CoupledStrictlyDecreasing P (weights P e μ) e := by
  have hA : ∀ i, 0 < A P e μ i := fun i => div_pos (sub_pos.2 (hB.μ_lt i)) (Px_pos hP he i)
  have hK : ∀ i, 0 < K P e μ i := fun i => mul_pos (hA i) (k_pos hP i)
  obtain ⟨ht0, ht1⟩ := θ_mem hP he
  have hb := b_nonneg hP he
  refine strictlyDecreasing_of_Q hP he fun h s a₁ a₂ c₁ c₂ hh hs0 hs1 hG hv hne => ?_
  rcases le_or_gt η h with hη | hη
  · have hF : ∀ j, 0 < F P e μ η j ![a₁, a₂] ![c₁, c₂] := fun j => hB.form_pos j _ _ fun hz => hne
      ⟨congrFun hz.1 0, congrFun hz.1 1, congrFun hz.2 0, congrFun hz.2 1⟩
    simp only [F, m, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hF
    exact Core.Q_pos_of_ge (hA 0).le (hA 1).le (hb 0 0) (hb 0 1) (hb 1 0) (hb 1 1) hs0 hs1 hη hG hv
      (hF 0) (hF 1)
  · have hI := I_eq hP he
    have hc : ∀ j l, max 0 ((1 - μ 1) * (b P e 1 0 - b P e 1 1) - (1 - μ 0) *
        (b P e 0 0 - b P e 0 1)) * (η / (1 - η) * w P e l) ^ 2 <
        Core.f (θ P e) (K P e μ 0) (K P e μ 1) (1 - μ 0) (1 - μ 1) (b P e 0 0 - b P e 0 1)
          (b P e 1 0 - b P e 1 1) (b P e 0 j) (b P e 1 j) (I P e 0) (I P e 1)
          (η / (1 - η) * w P e l) := fun j l => by
      refine (hB.corner j l).trans_eq ?_
      have hw : ∀ i, b P e i l - I P e i = w P e l * (b P e i 0 - b P e i 1) := fun i => by
        rw [hI i]
        fin_cases l <;> simp only [w, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
      simp only [L, r, Core.f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hw]
      ring
    exact Core.Q_pos_of_lt (hA 0).le (hA 1).le (hK 0) (hK 1) (hb 0 0) (hb 0 1) (hb 1 0) (hb 1 1)
      ht0.le ht1.le hs0 hs1 hh hη hB.η_lt (le_max_right _ _) (le_max_left _ _) hG hv
      (hc 0 0) (hc 0 1) (hc 1 0) (hc 1 1)

theorem κ_pos : 0 < κ P e := by
  have h0 := I_pos hP he 0
  have h1 := I_pos hP he 1
  have h2 := div_pos (k_pos hP 0) (mul_pos four_pos (Px_pos hP he 0))
  have h3 := div_pos (k_pos hP 1) (mul_pos four_pos (Px_pos hP he 1))
  exact lt_min (lt_min (half_pos h0) (half_pos h1)) (lt_min h2 h3)

omit hP he in
theorem κ_le (i : Fin 2) : κ P e ≤ I P e i / 2 ∧ κ P e ≤ k P i / (4 * Px P e i) := by
  fin_cases i
  · exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

theorem κ_div_I_le (i : Fin 2) : 0 < κ P e / I P e i ∧ κ P e / I P e i ≤ 1 / 2 := by
  refine ⟨div_pos (κ_pos hP he) (I_pos hP he i), ?_⟩
  rw [div_le_iff₀ (I_pos hP he i)]
  linarith [(κ_le (P := P) (e := e) i).1]

/-- **Satz 1.** Under condition B0, `V' < 0` at every state with `y ≥ 0`, `y ≠ 0` except `e`. -/
theorem strictlyDecreasing_of_condB0 (hB : CondB0 P e) :
    CoupledStrictlyDecreasing P (weights P e fun i => κ P e / I P e i) e := by
  obtain ⟨ht0, ht1⟩ := θ_mem hP he
  have hκ := κ_pos hP he
  have hμ := κ_div_I_le hP he
  have hP0 := Px_pos hP he
  have hμI : ∀ i, (1 - (1 - κ P e / I P e i)) * I P e i = κ P e := fun i => by
    rw [sub_sub_cancel, div_mul_cancel₀ _ (I_pos hP he i).ne']
  have hAge : ∀ i, 1 / (2 * Px P e i) ≤ A P e (fun i => κ P e / I P e i) i := fun i => by
    have := (hμ i).2
    have h1 := hP0 i
    simp only [A]
    rw [div_le_div_iff₀ (by positivity) h1]
    nlinarith
  have hKge : ∀ i, 2 * κ P e ≤ K P e (fun i => κ P e / I P e i) i := fun i => by
    have h1 := hP0 i
    have h2 := (κ_le (P := P) (e := e) i).2
    have h3 := mul_le_mul_of_nonneg_right (hAge i) (k_pos hP i).le
    refine le_trans ?_ h3
    rw [le_div_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = max |m P e 0| |m P e 1| := ⟨_, rfl⟩
  have hM0 : |b P e 0 0 - b P e 0 1| ≤ M := hM ▸ le_max_left _ _
  have hM1 : |b P e 1 0 - b P e 1 1| ≤ M := hM ▸ le_max_right _ _
  have hMlt : ∀ q r : ℝ, (∀ l, q * |m P e l| < r) → q * M < r := fun q r h => by
    rcases max_choice |m P e 0| |m P e 1| with h' | h' <;> rw [hM, h']
    exacts [h 0, h 1]
  have hbig : ∀ i, 12 * M < min (b P e i 0) (b P e i 1) / (2 * Px P e i) := fun i => by
    have h1 := hP0 i
    rw [lt_div_iff₀ (by positivity)]
    have := lt_min (hMlt (24 * Px P e i) (b P e i 0) fun l => by linarith [hB.small' i 0 l])
      (hMlt (24 * Px P e i) (b P e i 1) fun l => by linarith [hB.small' i 1 l])
    linarith
  have hAb : ∀ i j, min (b P e i 0) (b P e i 1) / (2 * Px P e i) ≤
      A P e (fun i => κ P e / I P e i) i * b P e i j := fun i j => by
    have h1 := mul_le_mul_of_nonneg_right (hAge i) (b_nonneg hP he i j)
    refine le_trans ?_ h1
    rw [div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by have := hP0 i; positivity)
    fin_cases j
    exacts [min_le_left _ _, min_le_right _ _]
  refine strictlyDecreasing_of_Q hP he fun h s a₁ a₂ c₁ c₂ hh hs0 hs1 hG hv hne => ?_
  have l0 := hμ 0
  have l1 := hμ 1
  exact Core.Q_pos_of_small ((abs_nonneg _).trans hM0) (hMlt 18 _ hB.small) hs0 hs1 ht0.le ht1.le hh
    (by linarith) (by linarith) (by linarith) (by linarith) (I_eq hP he 0) (I_eq hP he 1)
    (hμI 0) (hμI 1) hM0 hM1 (hKge 0) (hKge 1) (hbig 0) (hbig 1) (hAb 0 0) (hAb 0 1) (hAb 1 0)
    (hAb 1 1) hG hv hne

/-- Every case with `W` of rank one, positive entries and equal recovery rates satisfies B0. -/
theorem condB0_of_rankOne {u v : Fin 2 → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hW : ∀ i j, P.W i j = u i * v j) (hγ : P.γ 0 = P.γ 1) : CondB0 P e := by
  have hm : ∀ i, m P e i = u i * (v 0 / p P e 0 - v 1 / p P e 1) := fun i => by
    simp only [m, b, hW]; ring
  have hsum := m_eq_γ hP he
  rw [hm 0, hm 1, hγ, sub_self] at hsum
  have h0 : v 0 / p P e 0 - v 1 / p P e 1 = 0 := by
    have h1 : (Px P e 0 * u 0 + Px P e 1 * u 1) * (v 0 / p P e 0 - v 1 / p P e 1) = 0 := by
      linarith
    exact (mul_eq_zero.1 h1).resolve_left
      (add_pos (mul_pos (Px_pos hP he 0) (hu 0)) (mul_pos (Px_pos hP he 1) (hu 1))).ne'
  have hm0 : ∀ i, m P e i = 0 := fun i => by rw [hm i, h0, mul_zero]
  constructor
  · intro l
    rw [hm0 l, abs_zero, mul_zero]
    exact κ_pos hP he
  · intro i j l
    rw [hm0 l, abs_zero, mul_zero, zero_mul]
    exact div_pos (hW i j ▸ mul_pos (hu i) (hv j)) (p_pos hP he j)

/-- **Known case** (Gatti and Como, arXiv:2604.21065, Prop. 2, for two cities), here with slightly
smaller weights: rank one and equal recovery rates. -/
theorem strictlyDecreasing_of_rankOne {u v : Fin 2 → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hW : ∀ i j, P.W i j = u i * v j) (hγ : P.γ 0 = P.γ 1) :
    CoupledStrictlyDecreasing P (weights P e fun i => κ P e / I P e i) e :=
  strictlyDecreasing_of_condB0 hP he (condB0_of_rankOne hP he hu hv hW hγ)

/-- The weights of Satz 1 are positive, so `V` has a strict minimum at `e` (`coupledV_pos`). -/
theorem weights_pos_of_κ : (weights P e fun i => κ P e / I P e i).Pos :=
  weights_pos hP he fun i => by linarith [(κ_div_I_le hP he i).2]

end

end SIRS.TwoCity
