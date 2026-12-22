module

public import SIRS.TwoStage.Dynamics
public import SIRS.TwoStage.OneCity

@[expose] public section

/-!
# Two infectious stages: the function `V`

With `G r = r - r* - r* * log (r / r*)`, `D i = δ i * z* i` and `M i = a* i + y* i`,

  `V = ∑ i, [ c i * (G (x i) + G (a i)) + w i * G (y i) + c i * δ i * M i / (δ i + μ i) * G (z i)
              + c i * a* i / (1 - θ i) * mixLog i ]`,
  `mixLog i = log ((1 - θ i) * y i / y* i + θ i * a i / a* i)
              - (1 - θ i) * log (y i / y* i) - θ i * log (a i / a* i)`.

* `θ i` depends only on the rates; `0 ≤ θ i < 1`, and `θ i = 0` exactly if `κ i = γ i`.
* `mixLog i ≥ 0`, since the logarithm is concave.
* `w i = (∑ j, c j * x* j * WI j i * y* i + c i * D i * (θ i * M i + extra i)) / (α i * a* i)`.
* `extra i` is `0`, except if `κ i = γ i` and the second stage of city `i` infects nobody; then it
  is `a* i * M i / 64`. Without it `y i` would not occur in `V` in this case.

The numbers `c i > 0` are chosen such that the matrix
`c i * x* i * (WA i j * a* j + WI i j * y* j)` has equal row and column sums. `Vdot_eq` is a formula
for the derivative of `V`; `Vdot_neg`: `V` strictly decreases.
-/

open Set Filter Topology

namespace SIRS.TwoStage

open Latency (admissible fractions adm_eq mem_inner)

/-! ### The number `θ` -/

namespace Params

variable {ι : Type*} {P : Params ι}

/-- The number `θ i` of the function `V`. -/
noncomputable def θ (P : Params ι) (i : ι) : ℝ :=
  P.α i * (P.γ i - P.κ i) * (P.γ i + P.μ i)
    / ((P.α i + (P.γ i + P.μ i)) * (P.κ i * (P.γ i + P.μ i) + P.γ i * P.α i))

theorem Valid.θ_den_pos (hP : P.Valid) (i : ι) :
    0 < (P.α i + (P.γ i + P.μ i)) * (P.κ i * (P.γ i + P.μ i) + P.γ i * P.α i) :=
  mul_pos (add_pos (hP.α_pos i) (hP.γμ_pos i)) (add_pos_of_nonneg_of_pos
    (mul_nonneg (hP.κ_nonneg i) (hP.γμ_pos i).le) (mul_pos (hP.γ_pos i) (hP.α_pos i)))

theorem Valid.θ_nonneg (hP : P.Valid) (i : ι) : 0 ≤ P.θ i :=
  div_nonneg (mul_nonneg (mul_nonneg (hP.α_pos i).le (sub_nonneg.2 (hP.κ_le_γ i)))
    (hP.γμ_pos i).le) (hP.θ_den_pos i).le

theorem Valid.θ_pos (hP : P.Valid) {i : ι} (h : P.κ i < P.γ i) : 0 < P.θ i :=
  div_pos (mul_pos (mul_pos (hP.α_pos i) (sub_pos.2 h)) (hP.γμ_pos i)) (hP.θ_den_pos i)

/-- `θ ≤ (γ + μ) / (α + γ + μ)`. -/
theorem Valid.θ_mul_le (hP : P.Valid) (i : ι) :
    P.θ i * (P.α i + (P.γ i + P.μ i)) ≤ P.γ i + P.μ i := by
  have h1 := hP.γμ_pos i
  have h2 := add_pos (hP.α_pos i) h1
  have h3 : 0 < P.κ i * (P.γ i + P.μ i) + P.γ i * P.α i := add_pos_of_nonneg_of_pos
    (mul_nonneg (hP.κ_nonneg i) h1.le) (mul_pos (hP.γ_pos i) (hP.α_pos i))
  have h4 : P.θ i * (P.α i + (P.γ i + P.μ i)) = P.α i * (P.γ i - P.κ i)
      / (P.κ i * (P.γ i + P.μ i) + P.γ i * P.α i) * (P.γ i + P.μ i) := by
    have := h2.ne'
    have := h3.ne'
    unfold θ
    field_simp
  rw [h4]
  refine mul_le_of_le_one_left h1.le ((div_le_one h3).2 ?_)
  have h5 := mul_nonneg (hP.κ_nonneg i) h1.le
  have h6 := mul_nonneg (hP.α_pos i).le (hP.κ_nonneg i)
  linarith

theorem Valid.θ_lt_one (hP : P.Valid) (i : ι) : P.θ i < 1 := by
  by_contra! h
  have h1 := hP.θ_mul_le i
  have h2 := mul_le_mul_of_nonneg_right h (add_pos (hP.α_pos i) (hP.γμ_pos i)).le
  linarith [hP.α_pos i]

/-- Here the condition `κ ≤ γ` enters a second time. -/
theorem Valid.θ_mul_r_le (hP : P.Valid) (i : ι) :
    P.θ i * (P.α i + P.κ i + P.μ i) ≤ P.γ i + P.μ i := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (hP.θ_nonneg i)) (hP.θ_mul_le i)
  linarith [hP.κ_le_γ i]

variable [Fintype ι]

/-- `θ` at the equilibrium: `θ * (a* + y*) = a* - (a* + y*) * κ * a* / ((δ + μ) * z*)`. -/
theorem Valid.θ_eq (hP : P.Valid) {e : State ι} (hF : P.field e = 0) (i : ι) :
    (e.a i + e.y i) * (P.κ i * e.a i)
      = (e.a i - P.θ i * (e.a i + e.y i)) * ((P.δ i + P.μ i) * e.z i) := by
  obtain ⟨-, -, h3⟩ := field_eq_zero_iff.1 hF i
  have h4 := (hP.y_eq_and_z_eq hF i).1
  have h1 := (hP.γμ_pos i).ne'
  have h2 := (add_pos (hP.α_pos i) (hP.γμ_pos i)).ne'
  have h5 : P.κ i * (P.γ i + P.μ i) + P.γ i * P.α i ≠ 0 := (add_pos_of_nonneg_of_pos
    (mul_nonneg (hP.κ_nonneg i) (hP.γμ_pos i).le) (mul_pos (hP.γ_pos i) (hP.α_pos i))).ne'
  rw [← h3, h4, θ]
  generalize P.γ i + P.μ i = g at h1 h2 h5 ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = P.κ i * g + P.γ i * P.α i := ⟨_, rfl⟩
  rw [← hK] at h5 ⊢
  have h6 : P.κ i * e.a i + P.γ i * (P.α i / g * e.a i) = K / g * e.a i := by
    rw [hK]; field_simp
  have h7 : P.α i * (P.γ i - P.κ i) * g / ((P.α i + g) * K) * (e.a i + P.α i / g * e.a i)
      = P.α i * (P.γ i - P.κ i) / K * e.a i := by
    field_simp
    ring
  rw [h6, h7]
  field_simp
  rw [hK]
  ring

theorem Valid.θ_mul_le_a (hP : P.Valid) {e : State ι} (hF : P.field e = 0)
    (he : e ∈ (fractions ι).inner) (i : ι) : P.θ i * (e.a i + e.y i) ≤ e.a i := by
  obtain ⟨-, a0, y0, z0⟩ := mem_inner.1 he i
  have h1 := hP.θ_eq hF i
  have h2 := mul_nonneg (add_pos a0 y0).le (mul_nonneg (hP.κ_nonneg i) a0.le)
  rw [h1] at h2
  linarith [nonneg_of_mul_nonneg_left h2 (mul_pos (hP.δμ_pos i) z0)]

end Params

/-! ### Two identities for one city -/

/-- The derivative of `mixLog`, up to the factor `1 - θ`; `p = a' / a*`, `q = y' / y*`. -/
theorem mixLog_deriv_eq {θ ε v p q : ℝ} (hε : ε ≠ 0) (hv : v ≠ 0)
    (hm : (1 - θ) * v + θ * ε ≠ 0) :
    ((1 - θ) * q + θ * p) / ((1 - θ) * v + θ * ε) - (1 - θ) * (q / v) - θ * (p / ε)
      = (1 - θ) * ((1 - 1 / (1 + θ * (ε / v - 1))) * (p / ε - q / v)) := by
  have h1 : 1 + θ * (ε / v - 1) = ((1 - θ) * v + θ * ε) / v := by field_simp; ring
  rw [h1]
  field_simp
  ring

/-- Return from immunity in one city. -/
theorem waning_identity {X A Y k η s ε v u : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hu : 0 < u) (hAY : A + Y ≠ 0) (hsum : A * ε + Y * v = 1 - X * s - (1 - X - A - Y) * u) :
    -Real.log s + u * (1 - 1 / s) + (k + η) * ((1 - 1 / v) * (ε - v))
        + (1 - 1 / u) * (A * ε + Y * v - k * (ε - v) - (A + Y) * u)
      = -(immuneLoss (X * s) s u - k * ((ε / v - 1) * (v / u - 1))
          - η * ((1 - 1 / v) * (ε - v))) := by
  have h1 := Demography.waning_identity (X := X) (Y := A + Y) (s := s)
    (v := (A * ε + Y * v) / (A + Y)) (u := u) hs hu
  have h2 := h1 (by field_simp; linear_combination hsum)
  have h3 : (A + Y) * ((1 - 1 / u) * ((A * ε + Y * v) / (A + Y) - u))
      = (1 - 1 / u) * (A * ε + Y * v - (A + Y) * u) := by field_simp
  rw [h3] at h2
  have h4 : k * ((1 - 1 / v) * (ε - v)) - (1 - 1 / u) * (k * (ε - v))
      = k * ((ε / v - 1) * (v / u - 1)) := by
    field_simp
    ring
  unfold immuneLoss
  linear_combination h2 + h4

/-- One infection term; `v'` is the ratio for the infecting stage, `ε` the one for the stage that
the newly infected enter. -/
theorem infection_term {s v' ε m : ℝ} (hs : 0 < s) (hv' : 0 < v') (hε : 0 < ε) :
    v' - Real.log v' - kernel m (s * v' / ε)
      = v' * (1 - s / ε) + (1 + Real.log s - Real.log ε)
        + (1 - 1 / m) * (s * v' / ε - 1) := by
  unfold kernel hfun
  rw [Real.log_div (mul_pos hs hv').ne' hε.ne', Real.log_mul hs.ne' hv'.ne']
  ring

/-! ### The function `V` and its derivative -/

variable {ι : Type*} [Fintype ι]

/-- The logarithmic term of `V` in city `i`. -/
noncomputable def mixLog (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  Real.log ((1 - P.θ i) * (s.y i / e.y i) + P.θ i * (s.a i / e.a i))
    - (1 - P.θ i) * Real.log (s.y i / e.y i) - P.θ i * Real.log (s.a i / e.a i)

/-- The derivative of `mixLog` along the model. -/
noncomputable def mixLogDot (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  ((1 - P.θ i) * (P.dy s i / e.y i) + P.θ i * (P.da s i / e.a i))
      / ((1 - P.θ i) * (s.y i / e.y i) + P.θ i * (s.a i / e.a i))
    - (1 - P.θ i) * (P.dy s i / e.y i / (s.y i / e.y i))
    - P.θ i * (P.da s i / e.a i / (s.a i / e.a i))

open Classical in
/-- A small additional weight. It is only used for cities with `κ i = γ i` whose second stage
infects nobody. -/
noncomputable def extra (P : Params ι) (e : State ι) (i : ι) : ℝ :=
  if P.κ i = P.γ i ∧ ∀ k, P.WI k i = 0 then e.a i * (e.a i + e.y i) / 64 else 0

/-- What the second stage of city `i` contributes to the column sum of the balanced matrix. -/
noncomputable def secondStage (P : Params ι) (c : ι → ℝ) (e : State ι) (i : ι) : ℝ :=
  ∑ j, c j * (e.x j * P.WI j i * e.y i)

/-- The weights of the fractions `x i`, `a i`, `y i`, `z i` in `V`. -/
noncomputable def weight (P : Params ι) (c : ι → ℝ) (e : State ι) (k : ι × Fin 4) : ℝ :=
  ![c k.1, c k.1, (secondStage P c e k.1
      + c k.1 * (P.δ k.1 * e.z k.1) * (P.θ k.1 * (e.a k.1 + e.y k.1) + extra P e k.1))
        / (P.α k.1 * e.a k.1),
    c k.1 * P.δ k.1 * (e.a k.1 + e.y k.1) / (P.δ k.1 + P.μ k.1)] k.2

/-- The function `V`. -/
noncomputable def V (P : Params ι) (c : ι → ℝ) (e s : State ι) : ℝ :=
  (fractions ι).V (weight P c e) e s + ∑ i, c i * e.a i / (1 - P.θ i) * mixLog P e s i

/-- The derivative of `V` along the model. -/
noncomputable def Vdot (P : Params ι) (c : ι → ℝ) (e s : State ι) : ℝ :=
  (fractions ι).Vdot P.field (weight P c e) e s
    + ∑ i, c i * e.a i / (1 - P.θ i) * mixLogDot P e s i

/-- `V` written out. -/
theorem V_eq (P : Params ι) (c : ι → ℝ) (e s : State ι) :
    V P c e s = ∑ i, (c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
          + (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)))
        + (∑ j, c j * (e.x j * P.WI j i * e.y i)
            + c i * (P.δ i * e.z i) * (P.θ i * (e.a i + e.y i) + extra P e i)) / (P.α i * e.a i)
          * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
        + c i * P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i)
          * (s.z i - e.z i - e.z i * Real.log (s.z i / e.z i))
        + c i * e.a i / (1 - P.θ i)
          * (Real.log ((1 - P.θ i) * (s.y i / e.y i) + P.θ i * (s.a i / e.a i))
            - (1 - P.θ i) * Real.log (s.y i / e.y i) - P.θ i * Real.log (s.a i / e.a i))) := by
  rw [V, Fractions.V, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  simp only [fractions, weight, secondStage, mixLog, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

section Weights

variable {P : Params ι} {c : ι → ℝ} {e s : State ι}

theorem extra_nonneg (he : e ∈ (fractions ι).inner) (i : ι) : 0 ≤ extra P e i := by
  obtain ⟨-, a0, y0, -⟩ := mem_inner.1 he i
  unfold extra
  split_ifs
  · positivity
  · exact le_rfl

theorem secondStage_nonneg (hP : P.Valid) (hc : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner)
    (i : ι) : 0 ≤ secondStage P c e i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (mul_nonneg (mul_nonneg
    (mem_inner.1 he j).1.le (hP.WI_nonneg j i)) (mem_inner.1 he i).2.2.1.le)

theorem secondStage_pos (hP : P.Valid) (hc : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner)
    {i k : ι} (h : 0 < P.WI k i) : 0 < secondStage P c e i :=
  Finset.sum_pos' (fun j _ => mul_nonneg (hc j).le (mul_nonneg (mul_nonneg
    (mem_inner.1 he j).1.le (hP.WI_nonneg j i)) (mem_inner.1 he i).2.2.1.le))
    ⟨k, Finset.mem_univ k, mul_pos (hc k) (mul_pos (mul_pos (mem_inner.1 he k).1 h)
      (mem_inner.1 he i).2.2.1)⟩

/-- In every city `θ > 0`, or the second stage infects somebody, or `extra` is positive. -/
theorem city_cases (hP : P.Valid) (hc : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner) (i : ι) :
    (0 < P.θ i ∧ extra P e i = 0) ∨
    (P.θ i = 0 ∧ 0 < secondStage P c e i ∧ extra P e i = 0) ∨
    (P.θ i = 0 ∧ extra P e i = e.a i * (e.a i + e.y i) / 64) := by
  rcases (hP.κ_le_γ i).lt_or_eq with h | h
  · exact Or.inl ⟨hP.θ_pos h, ite_eq_right fun h' => h.ne h'.1⟩
  · have h0 : P.θ i = 0 := by simp [Params.θ, h]
    by_cases hW : ∀ k, P.WI k i = 0
    · exact Or.inr (Or.inr ⟨h0, ite_eq_left ⟨h, hW⟩⟩)
    · obtain ⟨k, hk⟩ := not_forall.1 hW
      exact Or.inr (Or.inl ⟨h0, secondStage_pos hP hc he ((hP.WI_nonneg k i).lt_of_ne' hk),
        ite_eq_right fun h' => hk (h'.2 k)⟩)

theorem weight_pos (hP : P.Valid) (hc : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner)
    (k : ι × Fin 4) : 0 < weight P c e k := by
  obtain ⟨i, l⟩ := k
  obtain ⟨-, ha, hy, hz⟩ := mem_inner.1 he i
  have hM := add_pos ha hy
  have hD := mul_pos (hc i) (mul_pos (hP.δ_pos i) hz)
  fin_cases l
  · exact hc i
  · exact hc i
  · refine div_pos ?_ (mul_pos (hP.α_pos i) ha)
    have h1 := secondStage_nonneg hP hc he i
    have h2 := mul_nonneg hD.le (add_nonneg (mul_nonneg (hP.θ_nonneg i) hM.le)
      (extra_nonneg (P := P) he i))
    change 0 < secondStage P c e i
      + c i * (P.δ i * e.z i) * (P.θ i * (e.a i + e.y i) + extra P e i)
    rcases city_cases hP hc he i with ⟨h, h'⟩ | ⟨-, h, -⟩ | ⟨h, h'⟩
    · rw [h', add_zero]
      exact add_pos_of_nonneg_of_pos h1 (mul_pos hD (mul_pos h hM))
    · exact add_pos_of_pos_of_nonneg h h2
    · rw [h', h, zero_mul, zero_add]
      exact add_pos_of_nonneg_of_pos h1 (by positivity)
  · exact div_pos (mul_pos (mul_pos (hc i) (hP.δ_pos i)) hM) (hP.δμ_pos i)

end Weights

/-- What the infection terms contribute to `-V'` in city `i`. -/
noncomputable def infectionLoss (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  ∑ j, (e.x i * P.WA i j * e.a j * kernel (1 + P.θ i * (s.a i / e.a i / (s.y i / e.y i) - 1))
        (s.x i / e.x i * (s.a j / e.a j) / (s.a i / e.a i))
      + e.x i * P.WI i j * e.y j * kernel (1 + P.θ i * (s.a i / e.a i / (s.y i / e.y i) - 1))
        (s.x i / e.x i * (s.y j / e.y j) / (s.a i / e.a i)))

/-- What the logarithmic term contributes to `-V'` in city `i`. -/
noncomputable def mixLoss (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  (P.γ i + P.μ i) * e.a i
    * ((1 - 1 / (1 + P.θ i * (s.a i / e.a i / (s.y i / e.y i) - 1)))
      * (s.a i / e.a i / (s.y i / e.y i) - 1))

/-- What births and deaths contribute to `-V'` in city `i`. -/
noncomputable def birthLoss (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i))

/-- What the return from immunity contributes to `-V'` in city `i`. -/
noncomputable def waningLoss (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  P.δ i * e.z i * (immuneLoss (s.x i) (s.x i / e.x i) (s.z i / e.z i)
    - P.θ i * (e.a i + e.y i) * ((s.a i / e.a i / (s.y i / e.y i) - 1)
        * (s.y i / e.y i / (s.z i / e.z i) - 1))
    - extra P e i * ((1 - e.y i / s.y i) * (s.a i / e.a i - s.y i / e.y i)))

/-- The contribution of one city to `V'`; `q` is an arbitrary number. -/
theorem Vdot_city {P : Params ι} (hP : P.Valid) {e s : State ι} (hF : P.field e = 0)
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (i : ι) (q : ℝ) :
    (1 - e.x i / s.x i) * -(P.da s i + P.dy s i + P.dz s i) + (1 - e.a i / s.a i) * P.da s i
        + (q + P.δ i * e.z i * (P.θ i * (e.a i + e.y i) + extra P e i)) / (P.α i * e.a i)
          * ((1 - e.y i / s.y i) * P.dy s i)
        + P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i) * ((1 - e.z i / s.z i) * P.dz s i)
        + e.a i / (1 - P.θ i) * mixLogDot P e s i
      = ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j)))
        - e.x i * P.force e i * (s.a i / e.a i - Real.log (s.a i / e.a i))
        + q * ((s.a i / e.a i - Real.log (s.a i / e.a i))
          - (s.y i / e.y i - Real.log (s.y i / e.y i)))
        - (infectionLoss P e s i + mixLoss P e s i + birthLoss P e s i
          + q * hfun (s.a i / e.a i / (s.y i / e.y i)) + waningLoss P e s i) := by
  obtain ⟨X0, A0, Y0, Z0⟩ := mem_inner.1 he i
  obtain ⟨x0, a0, y0, z0⟩ := mem_inner.1 hs i
  obtain ⟨hda, hdy, hdz⟩ := Params.field_eq_zero_iff.1 hF i
  have hdx : P.μ i * (1 - e.x i) + P.δ i * e.z i = e.x i * P.force e i := by
    have h1 := P.dx_eq e i
    simp only [Params.da, Params.dy, Params.dz] at h1
    linarith
  have hθe := hP.θ_eq hF i
  have hθ1 := hP.θ_lt_one i
  have hθ0 := hP.θ_nonneg i
  have hα := hP.α_pos i
  have hδμ := hP.δμ_pos i
  unfold infectionLoss mixLoss birthLoss waningLoss mixLogDot
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = P.θ i := ⟨_, rfl⟩
  rw [← hθdef] at hθe hθ1 hθ0 ⊢
  -- the ratios
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s.x i / e.x i := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = s.a i / e.a i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.y i / e.y i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s.z i / e.z i := ⟨_, rfl⟩
  have σ0 : 0 < σ := hσ ▸ div_pos x0 X0
  have ε0 : 0 < ε := hε ▸ div_pos a0 A0
  have v0 : 0 < v := hv ▸ div_pos y0 Y0
  have w0 : 0 < w := hw ▸ div_pos z0 Z0
  have hx : s.x i = e.x i * σ := by rw [hσ, mul_div_cancel₀ _ X0.ne']
  have ha : s.a i = e.a i * ε := by rw [hε, mul_div_cancel₀ _ A0.ne']
  have hy : s.y i = e.y i * v := by rw [hv, mul_div_cancel₀ _ Y0.ne']
  have hz : s.z i = e.z i * w := by rw [hw, mul_div_cancel₀ _ Z0.ne']
  have hxi : e.x i / s.x i = 1 / σ := by rw [hx]; field_simp
  have hai : e.a i / s.a i = 1 / ε := by rw [ha]; field_simp
  have hyi : e.y i / s.y i = 1 / v := by rw [hy]; field_simp
  have hzi : e.z i / s.z i = 1 / w := by rw [hz]; field_simp
  rw [← hσ, ← hε, ← hv, ← hw, hxi, hai, hyi, hzi]
  obtain ⟨B, hB⟩ : ∃ B, B = e.x i * P.force e i := ⟨_, rfl⟩
  rw [← hB] at hda hdx ⊢
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + θ * (ε / v - 1) := ⟨_, rfl⟩
  rw [← hm]
  have hmix : 0 < (1 - θ) * v + θ * ε :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hθ1) v0) (mul_nonneg hθ0 ε0.le)
  -- infection
  have hsum : ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j)))
        - ∑ j, (e.x i * P.WA i j * e.a j * kernel m (σ * (s.a j / e.a j) / ε)
            + e.x i * P.WI i j * e.y j * kernel m (σ * (s.y j / e.y j) / ε))
      = e.x i * P.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
        + (1 - 1 / m) * (e.x i * P.force s i * (σ / ε) - B) := by
    have h0 : e.x i * P.force s i * (1 - σ / ε) + B * (1 + Real.log σ - Real.log ε)
        + (1 - 1 / m) * (e.x i * P.force s i * (σ / ε) - B)
        = P.force s i * (e.x i * ((1 - σ / ε) + (1 - 1 / m) * (σ / ε)))
          + P.force e i * (e.x i * ((1 + Real.log σ - Real.log ε) - (1 - 1 / m))) := by
      rw [hB]; ring
    rw [h0, Params.force, Params.force, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨-, Aj, Yj, -⟩ := mem_inner.1 he j
    obtain ⟨-, aj, yj, -⟩ := mem_inner.1 hs j
    have h1 := infection_term (m := m) σ0 (div_pos aj Aj) ε0
    have h2 := infection_term (m := m) σ0 (div_pos yj Yj) ε0
    have h3 : s.a j = e.a j * (s.a j / e.a j) := (mul_div_cancel₀ _ Aj.ne').symm
    have h4 : s.y j = e.y j * (s.y j / e.y j) := (mul_div_cancel₀ _ Yj.ne').symm
    generalize s.a j / e.a j = ra at h1 h3 ⊢
    generalize s.y j / e.y j = ry at h2 h4 ⊢
    rw [h3, h4]
    linear_combination e.x i * P.WA i j * e.a j * h1 + e.x i * P.WI i j * e.y j * h2
  have h1 := Demography.demography_identity (e.x i) σ0
  have h2 := waning_identity (X := e.x i) (A := e.a i) (Y := e.y i) (ε := ε)
      (k := θ * (e.a i + e.y i)) (η := extra P e i) σ0 v0 w0 (add_pos A0 Y0).ne' (by
    have := s.sum_eq_one i
    have := e.sum_eq_one i
    rw [← hx, ← ha, ← hy]
    have h3 : 1 - e.x i - e.a i - e.y i = e.z i := by linarith
    rw [h3, ← hz]
    linarith)
  rw [← hx] at h1 h2
  -- the equations for `y` and `z`
  have hdys : P.dy s i = P.α i * e.a i * (ε - v) := by
    simp only [Params.dy]
    rw [ha, hy]
    linear_combination v * hdy
  have h3 : (q + P.δ i * e.z i * (θ * (e.a i + e.y i) + extra P e i)) / (P.α i * e.a i)
        * ((1 - 1 / v) * P.dy s i)
      = (q + P.δ i * e.z i * (θ * (e.a i + e.y i) + extra P e i)) * ((1 - 1 / v) * (ε - v)) := by
    rw [hdys]
    field_simp
  have h4 : P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i) * ((1 - 1 / w) * P.dz s i)
      = P.δ i * e.z i * ((1 - 1 / w) * (e.a i * ε + e.y i * v - θ * (e.a i + e.y i) * (ε - v)
          - (e.a i + e.y i) * w)) := by
    have h : (e.a i + e.y i) * P.dz s i = (P.δ i + P.μ i) * (e.z i * (e.a i * ε + e.y i * v
        - θ * (e.a i + e.y i) * (ε - v) - (e.a i + e.y i) * w)) := by
      simp only [Params.dz]
      rw [ha, hy, hz]
      linear_combination (ε - v) * hθe + (e.a i + e.y i) * v * hdz
    calc _ = P.δ i * (1 - 1 / w) / (P.δ i + P.μ i) * ((e.a i + e.y i) * P.dz s i) := by ring
      _ = _ := by rw [h]; field_simp
  have h5 : (1 - 1 / ε) * P.da s i
      = s.x i * P.force s i * (1 - 1 / ε) - B * (ε - 1) := by
    simp only [Params.da]
    rw [hda, ha]
    field_simp
  have h6 : e.x i * P.force s i * (1 - σ / ε)
      = (1 - 1 / σ) * -(s.x i * P.force s i) + s.x i * P.force s i * (1 - 1 / ε) := by
    rw [hx]; field_simp; ring
  have h7 : P.δ i * s.z i = P.δ i * e.z i * w := by rw [hz]; ring
  -- the logarithmic term
  have h9 : e.a i / (1 - θ) * (((1 - θ) * (P.dy s i / e.y i) + θ * (P.da s i / e.a i))
        / ((1 - θ) * v + θ * ε) - (1 - θ) * (P.dy s i / e.y i / v) - θ * (P.da s i / e.a i / ε))
      = (1 - 1 / m) * (e.x i * P.force s i * (σ / ε) - B)
        - (P.γ i + P.μ i) * e.a i * ((1 - 1 / m) * (ε / v - 1)) := by
    have hθ' := (sub_pos.2 hθ1).ne'
    rw [mixLog_deriv_eq ε0.ne' v0.ne' hmix.ne', ← hm]
    have h10 : e.a i * (P.da s i / e.a i / ε) = e.x i * P.force s i * (σ / ε) - B := by
      simp only [Params.da]
      rw [hda, hx, ha]
      field_simp
    have h11 : P.dy s i / e.y i / v = (P.γ i + P.μ i) * (ε / v - 1) := by
      rw [hdys, hdy]
      field_simp
    calc _ = (1 - 1 / m) * (e.a i * (P.da s i / e.a i / ε) - e.a i * (P.dy s i / e.y i / v)) := by
          field_simp
      _ = _ := by rw [h10, h11]; ring
  have h8 : q * ((1 - 1 / v) * (ε - v))
      = q * ((ε - Real.log ε) - (v - Real.log v)) - q * hfun (ε / v) := by
    unfold hfun
    rw [Real.log_div ε0.ne' v0.ne']
    field_simp
    ring
  rw [h3, h4, h5, h9, P.dx_eq, h7]
  linear_combination P.μ i * h1 + P.δ i * e.z i * h2 + h8 - hsum - h6 + Real.log σ * hdx

/-- **The derivative of `V`.** -/
theorem Vdot_eq {P : Params ι} (hP : P.Valid) {c : ι → ℝ} (hc0 : ∀ i, 0 < c i) {e s : State ι}
    (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
      = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) :
    Vdot P c e s = -∑ i, (c i * infectionLoss P e s i + c i * mixLoss P e s i
      + c i * birthLoss P e s i + secondStage P c e i * hfun (s.a i / e.a i / (s.y i / e.y i))
      + c i * waningLoss P e s i) := by
  -- the terms that cancel when all cities are added
  have h0 : ∑ i, (c i * ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j)))
        - c i * (e.x i * P.force e i * (s.a i / e.a i - Real.log (s.a i / e.a i)))
        + secondStage P c e i * ((s.a i / e.a i - Real.log (s.a i / e.a i))
          - (s.y i / e.y i - Real.log (s.y i / e.y i)))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : c i * (e.x i * P.force e i)
        = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)) := by
      rw [← hc i, Params.force, Finset.mul_sum, Finset.mul_sum]
    have h2 : c i * (e.x i * P.force e i * (s.a i / e.a i - Real.log (s.a i / e.a i)))
        = c i * (e.x i * P.force e i) * (s.a i / e.a i - Real.log (s.a i / e.a i)) := by ring
    rw [h2, h1, secondStage, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    ring
  rw [← add_zero (-_), ← h0, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Vdot,
    Fractions.Vdot, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (c i * ·) (Vdot_city hP hF he hs i (secondStage P c e i / c i))
  have h2 : c i * (secondStage P c e i / c i) = secondStage P c e i :=
    mul_div_cancel₀ _ (hc0 i).ne'
  generalize secondStage P c e i / c i = q at h1 h2
  rw [Fin.sum_univ_four]
  change c i * ((1 - e.x i / s.x i) * -(P.da s i + P.dy s i + P.dz s i))
    + c i * ((1 - e.a i / s.a i) * P.da s i)
    + (secondStage P c e i + c i * (P.δ i * e.z i) * (P.θ i * (e.a i + e.y i) + extra P e i))
      / (P.α i * e.a i) * ((1 - e.y i / s.y i) * P.dy s i)
    + c i * P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i) * ((1 - e.z i / s.z i) * P.dz s i)
    + c i * e.a i / (1 - P.θ i) * mixLogDot P e s i = _
  rw [← h2]
  linear_combination h1

/-- The infection terms and the logarithmic term together. -/
theorem infectionLoss_add_mixLoss_ge {P : Params ι} (hP : P.Valid) {e s : State ι}
    (hF : P.field e = 0) (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (i : ι) :
    P.δ i * e.z i * hfun (1 + P.θ i * (s.a i / e.a i / (s.y i / e.y i) - 1))
      ≤ infectionLoss P e s i + mixLoss P e s i := by
  obtain ⟨X0, A0, Y0, Z0⟩ := mem_inner.1 he i
  obtain ⟨x0, a0, y0, z0⟩ := mem_inner.1 hs i
  have hθ1 := hP.θ_lt_one i
  have hθ0 := hP.θ_nonneg i
  have hρ : 0 < s.a i / e.a i / (s.y i / e.y i) := div_pos (div_pos a0 A0) (div_pos y0 Y0)
  unfold infectionLoss mixLoss
  generalize s.a i / e.a i / (s.y i / e.y i) = ρ at hρ ⊢
  have hm : 0 < 1 + P.θ i * (ρ - 1) := by
    have := mul_nonneg hθ0 hρ.le
    linarith
  obtain ⟨m, hmdef⟩ : ∃ m, m = 1 + P.θ i * (ρ - 1) := ⟨_, rfl⟩
  rw [← hmdef] at hm ⊢
  have hda := (Params.field_eq_zero_iff.1 hF i).1
  obtain ⟨B, hB⟩ : ∃ B, B = e.x i * P.force e i := ⟨_, rfl⟩
  rw [← hB] at hda
  -- the infection terms
  have h1 : B * (1 - 1 / m - Real.log m) ≤ ∑ j, (e.x i * P.WA i j * e.a j
        * kernel m (s.x i / e.x i * (s.a j / e.a j) / (s.a i / e.a i))
      + e.x i * P.WI i j * e.y j
        * kernel m (s.x i / e.x i * (s.y j / e.y j) / (s.a i / e.a i))) := by
    rw [hB, Params.force, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨-, Aj, Yj, -⟩ := mem_inner.1 he j
    obtain ⟨-, aj, yj, -⟩ := mem_inner.1 hs j
    have h2 := mul_le_mul_of_nonneg_left (kernel_ge hm (div_pos (mul_pos (div_pos x0 X0)
      (div_pos aj Aj)) (div_pos a0 A0)))
      (mul_nonneg (mul_nonneg X0.le (hP.WA_nonneg i j)) Aj.le)
    have h3 := mul_le_mul_of_nonneg_left (kernel_ge hm (div_pos (mul_pos (div_pos x0 X0)
      (div_pos yj Yj)) (div_pos a0 A0)))
      (mul_nonneg (mul_nonneg X0.le (hP.WI_nonneg i j)) Yj.le)
    refine le_trans (le_of_eq ?_) (add_le_add h2 h3)
    ring
  -- the logarithmic term
  have h4 : (1 - 1 / m) * (ρ - 1) = P.θ i * (ρ - 1) ^ 2 / m := by
    field_simp
    rw [hmdef]
    ring
  have h5 : B * ((m - 1) ^ 2 / m) ≤ (P.γ i + P.μ i) * e.a i * ((1 - 1 / m) * (ρ - 1)) := by
    have h6 := mul_le_mul_of_nonneg_right (hP.θ_mul_r_le i)
      (mul_nonneg A0.le (div_nonneg (mul_nonneg hθ0 (sq_nonneg (ρ - 1))) hm.le))
    have h7 : m - 1 = P.θ i * (ρ - 1) := by rw [hmdef]; ring
    rw [h4, h7, hda]
    refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq ?_)) <;> ring
  have h8 : B * (1 - 1 / m - Real.log m) + B * ((m - 1) ^ 2 / m) = B * hfun m := by
    unfold hfun
    field_simp
    ring
  -- `δ * z* ≤ B`
  have h9 : P.δ i * e.z i ≤ B := by
    have h10 := P.dx_eq e i
    obtain ⟨k1, k2, k3⟩ := Params.field_eq_zero_iff.1 hF i
    simp only [Params.da, Params.dy, Params.dz] at h10
    have h11 := mul_nonneg (hP.μ_nonneg i)
      (by linarith [e.sum_eq_one i] : 0 ≤ 1 - e.x i)
    linarith
  have h12 := mul_le_mul_of_nonneg_right h9 (hfun_nonneg hm)
  linarith

/-- **`V` strictly decreases** at every state with positive fractions except the equilibrium. -/
theorem Vdot_neg {P : Params ι} (hP : P.Valid) {c : ι → ℝ} (hc0 : ∀ i, 0 < c i) {e s : State ι}
    (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
      = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (hne : s ≠ e) :
    Vdot P c e s < 0 := by
  have he' := mem_inner.1 he
  have hs' := mem_inner.1 hs
  -- one city
  have hcity : ∀ i, ¬(s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧
      s.z i / e.z i = 1) → 0 < c i * infectionLoss P e s i + c i * mixLoss P e s i
      + c i * birthLoss P e s i + secondStage P c e i * hfun (s.a i / e.a i / (s.y i / e.y i))
      + c i * waningLoss P e s i := fun i hi => by
    obtain ⟨X0, A0, Y0, Z0⟩ := he' i
    obtain ⟨x0, a0, y0, z0⟩ := hs' i
    have rx := div_pos x0 X0
    have ra := div_pos a0 A0
    have ry := div_pos y0 Y0
    have rz := div_pos z0 Z0
    have hsum : e.x i * (s.x i / e.x i) + e.a i * (s.a i / e.a i) + e.y i * (s.y i / e.y i)
        + e.z i * (s.z i / e.z i) = 1 := by
      rw [mul_div_cancel₀ _ X0.ne', mul_div_cancel₀ _ A0.ne', mul_div_cancel₀ _ Y0.ne',
        mul_div_cancel₀ _ Z0.ne']
      exact s.sum_eq_one i
    have hxs : e.x i * (s.x i / e.x i) = s.x i := mul_div_cancel₀ _ X0.ne'
    have hyi : e.y i / s.y i = 1 / (s.y i / e.y i) := (one_div_div _ _).symm
    have hD := mul_pos (hP.δ_pos i) Z0
    have h1 := infectionLoss_add_mixLoss_ge hP hF he hs i
    have h2 : 0 ≤ birthLoss P e s i := mul_nonneg (hP.μ_nonneg i)
      (add_nonneg (hfun_nonneg (div_pos X0 x0)) (mul_nonneg X0.le (hfun_nonneg rx)))
    have h3 := mul_nonneg (secondStage_nonneg hP hc0 he i) (hfun_nonneg (div_pos ra ry))
    have h4 := mul_le_mul_of_nonneg_left h1 (hc0 i).le
    have h5 := mul_nonneg (hc0 i).le h2
    rcases city_cases hP hc0 he i with ⟨hθ, hη⟩ | ⟨hθ, hq, hη⟩ | ⟨hθ, hη⟩
    · have h6 := cityLoss_pos X0 A0 Y0 Z0 rx ra ry rz (e.sum_eq_one i) hsum hθ (hP.θ_lt_one i)
        (hP.θ_mul_le_a hF he i) hi
      rw [hxs] at h6
      have h7 := mul_pos (mul_pos (hc0 i) hD) h6
      rw [waningLoss, hη]
      linarith
    · have h6 := cityLoss_pos' X0 A0 Y0 Z0 rx ra ry rz (e.sum_eq_one i) hsum hq
        (mul_pos (hc0 i) hD) hi
      rw [hxs] at h6
      rw [hθ, zero_mul, add_zero, hfun_one, mul_zero, mul_zero] at h4
      rw [waningLoss, hη, hθ]
      linarith
    · have h6 := slack_pos X0 A0 Y0 Z0 rx ra ry rz (e.sum_eq_one i) hsum hi
      rw [hxs, ← hη, ← hyi] at h6
      have h7 := mul_pos (mul_pos (hc0 i) hD) h6
      rw [hθ, zero_mul, add_zero, hfun_one, mul_zero, mul_zero] at h4
      rw [waningLoss, hθ]
      linarith
  have hcity0 : ∀ i, 0 ≤ c i * infectionLoss P e s i + c i * mixLoss P e s i
      + c i * birthLoss P e s i + secondStage P c e i * hfun (s.a i / e.a i / (s.y i / e.y i))
      + c i * waningLoss P e s i := fun i => by
    by_cases hi : s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧ s.z i / e.z i = 1
    · obtain ⟨X0, A0, Y0, Z0⟩ := he' i
      obtain ⟨x0, a0, y0, z0⟩ := hs' i
      have h1 := infectionLoss_add_mixLoss_ge hP hF he hs i
      have h2 : 0 ≤ birthLoss P e s i := mul_nonneg (hP.μ_nonneg i)
        (add_nonneg (hfun_nonneg (div_pos X0 x0)) (mul_nonneg X0.le (hfun_nonneg (div_pos x0 X0))))
      have h3 : waningLoss P e s i = 0 := by
        obtain ⟨k1, k2, k3, k4⟩ := hi
        simp [waningLoss, immuneLoss, k1, k2, k3, k4, hfun_one]
      have h4 : hfun (s.a i / e.a i / (s.y i / e.y i)) = 0 := by
        rw [hi.2.1, hi.2.2.1, div_one, hfun_one]
      rw [hi.2.1, hi.2.2.1, div_one, sub_self, mul_zero, add_zero, hfun_one, mul_zero] at h1
      rw [h3, h4]
      have h5 := mul_nonneg (hc0 i).le h1
      have h6 := mul_nonneg (hc0 i).le h2
      linarith
    · exact (hcity i hi).le
  obtain ⟨i, hi⟩ : ∃ i, ¬(s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧
      s.z i / e.z i = 1) := by
    by_contra! hall
    exact hne (Prod.ext
      (funext fun i => (div_eq_one_iff_eq (he' i).2.1.ne').1 (hall i).2.1) (Prod.ext
      (funext fun i => (div_eq_one_iff_eq (he' i).2.2.1.ne').1 (hall i).2.2.1)
      (funext fun i => (div_eq_one_iff_eq (he' i).2.2.2.ne').1 (hall i).2.2.2)))
  rw [Vdot_eq hP hc0 hF hc he hs]
  exact neg_neg_of_pos (Finset.sum_pos' (fun i _ => hcity0 i) ⟨i, Finset.mem_univ i, hcity i hi⟩)

end SIRS.TwoStage
