module

public import SIRS.Unordered.CityWeights
public import SIRS.Unordered.DoubleReduced

@[expose] public section

/-!
# The function of one city under condition (Z)

`Num` collects the numbers of an open city in which `μS + ν - τ ν = k q₁` with `1 < k ≤ 2`, where `τ > 0`
solves `γ τ ^ 2 - (r - e) τ - δ = 0`, `r = γ + μI`, `e = δ + μR`, `q₁ = r - γ τ` and `q₂ = e + γ τ`.
With `P = x + y + τ z`, `ω = (P - P*) / T`, `M = 1 + ω` and `u = z / Z` the function is

  `V = G x + G y + A * ω ^ 2 + B * (M ^ 2 / (M + max g 0) * h (u / M))`.

`Num.exists_cityV`: it is a function in the sense of `CityV` on the states with
`μS / (k q₁) ≤ P ≤ μS / q₁`.
-/

open Set

namespace SIRS.Unified.Unordered.Double

structure Num (γ δ ν μS μI μR X Y Z τ q₁ q₂ k T g gx κ c : ℝ) : Prop where
  city : OpenCity γ δ ν μS μI μR X Y Z
  τ_pos : 0 < τ
  root : γ * τ ^ 2 = (γ + μI - (δ + μR)) * τ + δ
  eq_q₁ : q₁ = γ + μI - γ * τ
  eq_q₂ : q₂ = δ + μR + γ * τ
  k_gt : 1 < k
  k_le : k ≤ 2
  eq_k : μS + ν - τ * ν = k * q₁
  T_pos : 0 < T
  eq_T : γ * T = q₂ * Z
  eq_gx : gx * T = X
  eq_g : γ * g = (γ - ν) * gx
  eq_κ : κ = (k - 1) * gx
  eq_c : c * ((k - 1) * (1 + g - gx + k * gx)) = k

variable {γ δ ν μS μI μR X Y Z τ q₁ q₂ k T g gx κ c : ℝ}

/-- `q₁ > 0`. -/
theorem q₁_pos (hγ : 0 < γ) (hδ : 0 < δ) (hI : 0 < μI) (hR : 0 < μR) (hτ : 0 < τ)
    (hroot : γ * τ ^ 2 = (γ + μI - (δ + μR)) * τ + δ) : 0 < γ + μI - γ * τ := by
  have h1 : (γ + μI - γ * τ) * (δ + μR + γ * τ) = μR * (γ + μI) + δ * μI := by
    linear_combination -γ * hroot
  have h2 : 0 < δ + μR + γ * τ := by linarith [mul_pos hγ hτ]
  exact pos_of_mul_pos_left (by rw [h1]; positivity) h2.le

/-- The numbers exist. -/
theorem exists_num (h : OpenCity γ δ ν μS μI μR X Y Z) (hτ : 0 < τ)
    (hroot : γ * τ ^ 2 = (γ + μI - (δ + μR)) * τ + δ)
    (h1 : γ + μI - γ * τ < μS + ν - τ * ν) (h2 : μS + ν - τ * ν ≤ 2 * (γ + μI - γ * τ)) :
    ∃ q₁ q₂ k T g gx κ c, Num γ δ ν μS μI μR X Y Z τ q₁ q₂ k T g gx κ c := by
  have hq := q₁_pos h.γ_pos h.δ_pos h.μI_pos h.μR_pos hτ hroot
  have hγ := h.γ_pos
  have hδ := h.δ_pos
  have hR := h.μR_pos
  have hX := h.X_pos
  have hY := h.Y_pos
  have hZ := h.Z_pos
  obtain ⟨q₁, hq₁⟩ : ∃ q₁, q₁ = γ + μI - γ * τ := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂, q₂ = δ + μR + γ * τ := ⟨_, rfl⟩
  have hq2 : 0 < q₂ := by rw [hq₂]; positivity
  rw [← hq₁] at hq h1 h2
  obtain ⟨T, hT⟩ : ∃ T, T = q₂ * Z / γ := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hk : 1 < (μS + ν - τ * ν) / q₁ := (one_lt_div hq).2 h1
  have hy : 0 < 1 + (γ - ν) * (X / T) / γ - X / T := by
    have : 1 + (γ - ν) * (X / T) / γ - X / T = (Y + τ * Z) / T := by
      have e1 : γ * T = q₂ * Z := by rw [hT]; field_simp
      have e2 : γ * T - ν * X = γ * (Y + τ * Z) := by
        rw [e1, hq₂]; linear_combination -h.eq_z
      field_simp
      linear_combination e2
    rw [this]; positivity
  refine ⟨q₁, q₂, (μS + ν - τ * ν) / q₁, T, (γ - ν) * (X / T) / γ, X / T, _,
    (μS + ν - τ * ν) / q₁ / (((μS + ν - τ * ν) / q₁ - 1)
      * (1 + (γ - ν) * (X / T) / γ - X / T + (μS + ν - τ * ν) / q₁ * (X / T))),
    h, hτ, hroot, hq₁, hq₂, hk, (div_le_iff₀ hq).2 h2, by field_simp, hT0, by rw [hT]; field_simp,
    by field_simp, by field_simp, rfl, ?_⟩
  refine div_mul_cancel₀ _ (mul_pos (by linarith) (add_pos hy ?_)).ne'
  exact mul_pos (by linarith) (div_pos hX hT0)

/-- The terms with `z` and the weighted size. -/
noncomputable def psi (G M u : ℝ) : ℝ := M ^ 2 / (M + G) * hfun (u / M)

theorem hasDeriv_psi {G : ℝ} {M u : ℝ → ℝ} {M' u' : ℝ} {S : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' S t) (hu : HasDerivWithinAt u u' S t) (hG : 0 ≤ G) (h0 : 0 < M t)
    (h1 : 0 < u t) :
    HasDerivWithinAt (fun τ => psi G (M τ) (u τ))
      (M t / (M t + G) * (G / (M t + G) * (u t / M t - 1)
          - (1 + G / (M t + G)) * Real.log (u t / M t)) * M'
        + M t / (M t + G) * (1 - M t / u t) * u') S t := by
  have h2 : M t + G ≠ 0 := by linarith
  have h3 := hu.div hM h0.ne'
  have h4 : (u t / M t) ≠ 0 := (div_pos h1 h0).ne'
  refine (((hM.pow 2).div (hM.add_const G) h2).mul ((h3.sub_const 1).sub (h3.log h4))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.div_apply, Pi.sub_apply]
  have := h0.ne'
  have := h1.ne'
  field_simp
  push_cast
  ring

namespace Num

variable (n : Num γ δ ν μS μI μR X Y Z τ q₁ q₂ k T g gx κ c)
include n

theorem q1_pos : 0 < q₁ := by
  rw [n.eq_q₁]
  exact q₁_pos n.city.γ_pos n.city.δ_pos n.city.μI_pos n.city.μR_pos n.τ_pos n.root
theorem q2_pos : 0 < q₂ := by
  rw [n.eq_q₂]; linarith [n.city.δ_pos, n.city.μR_pos, mul_pos n.city.γ_pos n.τ_pos]
theorem gx_pos : 0 < gx := pos_of_mul_pos_left (by rw [n.eq_gx]; exact n.city.X_pos) n.T_pos.le
/-- `P* = T (1 + g)`. -/
theorem size_eq : X + Y + τ * Z = T * (1 + g) := by
  refine mul_left_cancel₀ n.city.γ_pos.ne' ?_
  linear_combination n.city.eq_z - n.eq_T - T * n.eq_g - Z * n.eq_q₂ - (γ - ν) * n.eq_gx
theorem gx_lt : gx < 1 + g := by
  have h1 : 0 < (1 + g - gx) * T := by
    have : (1 + g - gx) * T = Y + τ * Z := by linear_combination -n.size_eq - n.eq_gx
    rw [this]; exact add_pos n.city.Y_pos (mul_pos n.τ_pos n.city.Z_pos)
  linarith [pos_of_mul_pos_left h1 n.T_pos.le]
theorem g_le : g ≤ gx := by
  refine le_of_mul_le_mul_left ?_ n.city.γ_pos
  rw [n.eq_g]; linarith [mul_nonneg n.city.ν_nonneg n.gx_pos.le]
theorem κ_pos : 0 < κ := by rw [n.eq_κ]; exact mul_pos (by linarith [n.k_gt]) n.gx_pos
theorem c_pos : 0 < c := by
  have h1 : 0 < (k - 1) * (1 + g - gx + k * gx) :=
    mul_pos (by linarith [n.k_gt]) (add_pos (by linarith [n.gx_lt])
      (mul_pos (by linarith [n.k_gt]) n.gx_pos))
  exact pos_of_mul_pos_left (by rw [n.eq_c]; linarith [n.k_gt]) h1.le
/-- The equation for the size at the equilibrium. -/
theorem μS_eq : μS = q₁ * T * (1 + g + κ) := by
  rw [n.eq_κ]
  linear_combination n.city.eq_x + τ * n.city.eq_z + X * n.eq_k + q₁ * n.size_eq
    + (k - 1) * q₁ * -n.eq_gx - (Y + τ * Z) * n.eq_q₁ + Z * n.root
theorem ε_lt : q₁ < q₂ := by
  have h1 : τ * (q₂ - q₁) = γ * τ ^ 2 + δ := by
    rw [n.eq_q₁, n.eq_q₂]; linear_combination n.root
  have h2 : 0 < τ * (q₂ - q₁) := by
    rw [h1]; exact add_pos (mul_pos n.city.γ_pos (pow_pos n.τ_pos 2)) n.city.δ_pos
  linarith [pos_of_mul_pos_right h2 n.τ_pos.le]
theorem θ_ge : 4 * (q₁ / q₂) ≤ q₁ * q₂ / (γ * δ) * (1 - q₁ / q₂) ^ 2 := by
  have hγ := n.city.γ_pos
  have hδ := n.city.δ_pos
  have h1 := n.q1_pos
  have h2 := n.q2_pos
  have h3 : 4 * (γ * δ) ≤ (q₂ - q₁) ^ 2 := by
    have : (q₂ - q₁) ^ 2 = (γ + μI - (δ + μR)) ^ 2 + 4 * (γ * δ) := by
      rw [n.eq_q₁, n.eq_q₂]; linear_combination 4 * γ * n.root
    rw [this]; linarith [sq_nonneg (γ + μI - (δ + μR))]
  have h4 : q₁ * q₂ / (γ * δ) * (1 - q₁ / q₂) ^ 2 = q₁ / q₂ * ((q₂ - q₁) ^ 2 / (γ * δ)) := by
    field_simp
  rw [h4, mul_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos h1 h2).le
  rw [le_div_iff₀ (mul_pos hγ hδ)]; exact h3

/-- The equation for the weighted size. -/
theorem size_deriv (x y z : ℝ) : μS * (1 - x) - ν * x + δ * z - (γ + μI) * y
      + τ * (γ * y + ν * x - (δ + μR) * z)
    = -(T * (q₁ * ((x + y + τ * z - (X + Y + τ * Z)) / T + κ * (x / X - 1)))) := by
  have hT := n.T_pos.ne'
  have hX := n.city.X_pos.ne'
  have h1 : T * (q₁ * ((x + y + τ * z - (X + Y + τ * Z)) / T + κ * (x / X - 1)))
      = q₁ * (x + y + τ * z - (X + Y + τ * Z)) + (k - 1) * q₁ * (x - X) := by
    have : T * κ = (k - 1) * X := by rw [n.eq_κ]; linear_combination (k - 1) * n.eq_gx
    have h2 : (x / X - 1) = (x - X) / X := by field_simp
    calc _ = q₁ * (x + y + τ * z - (X + Y + τ * Z)) + q₁ * (T * κ) * (x / X - 1) := by
          field_simp
      _ = _ := by rw [this, h2]; field_simp
  rw [h1]
  linear_combination n.city.eq_x + τ * n.city.eq_z + (X - x) * n.eq_k
    + (y + τ * z - (Y + τ * Z)) * n.eq_q₁ + (Z - z) * n.root

/-- The equation for `z`. -/
theorem z_deriv (x y z : ℝ) : γ * y + ν * x - (δ + μR) * z
    = -(Z * (q₂ * (z / Z - (1 + g + (x + y + τ * z - (X + Y + τ * Z)) / T - g * (x / X))))) := by
  have hT := n.T_pos.ne'
  have hX := n.city.X_pos.ne'
  have hZ := n.city.Z_pos.ne'
  have h1 : 1 + g + (x + y + τ * z - (X + Y + τ * Z)) / T - g * (x / X)
      = (x + y + τ * z - g * T * (x / X)) / T := by
    rw [n.size_eq]; field_simp; ring
  have h2 : g * T * (x / X) = (γ - ν) * x / γ := by
    have hγ := n.city.γ_pos.ne'
    have : γ * (g * T) = (γ - ν) * X := by linear_combination T * n.eq_g + (γ - ν) * n.eq_gx
    field_simp
    linear_combination x * this
  have h3 : Z * q₂ / T = γ := by rw [div_eq_iff hT]; linear_combination -n.eq_T
  have h4 : Z * (q₂ * (z / Z - (x + y + τ * z - (γ - ν) * x / γ) / T))
      = q₂ * z - Z * q₂ / T * (x + y + τ * z - (γ - ν) * x / γ) := by field_simp
  have hγ := n.city.γ_pos.ne'
  have h5 : γ * (x + y + τ * z - (γ - ν) * x / γ) = γ * (x + y + τ * z) - (γ - ν) * x := by
    field_simp
  rw [h1, h2, h4, h3, h5, n.eq_q₂]
  ring

/-- `(μS + ν) x*` in terms of the numbers of `redE`. -/
theorem aX_eq : (μS + ν) * X = δ * Z * (gx - g + k * (q₁ * q₂ / (γ * δ)) * gx)
    + ν * τ * (γ + μI) * X / q₂ := by
  have hγ := n.city.γ_pos.ne'
  have hδ := n.city.δ_pos.ne'
  have h2 := n.q2_pos.ne'
  have hZ : Z = γ * T / q₂ := by rw [eq_div_iff h2]; linear_combination -n.eq_T
  have hg : g = (γ - ν) * gx / γ := by rw [eq_div_iff hγ]; linear_combination n.eq_g
  have h3 : τ * q₂ = τ * (γ + μI) + δ := by rw [n.eq_q₂]; linear_combination n.root
  have h4 : μS + ν = k * q₁ + τ * ν := by linear_combination n.eq_k
  rw [h4, hZ, hg, ← n.eq_gx]
  field_simp
  linear_combination ν * gx * T * h3

theorem θμ_eq : δ * Z * (q₁ * q₂ / (γ * δ) * (1 + g + κ)) = μS := by
  have hγ := n.city.γ_pos.ne'
  have hδ := n.city.δ_pos.ne'
  rw [n.μS_eq]
  field_simp
  linear_combination -(1 + g + κ) * q₁ * n.eq_T

end Num

/-! ### The function -/

/-- `ω = (P - P*) / T`. -/
noncomputable def om (X Y Z τ T : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 + p.2.1 + τ * p.2.2 - (X + Y + τ * Z)) / T

/-- The states on which the function is used. -/
def doubleDom (μS τ q₁ k : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ μS ≤ k * q₁ * (p.1 + p.2.1 + τ * p.2.2) ∧
    q₁ * (p.1 + p.2.1 + τ * p.2.2) ≤ μS}

/-- The function of one city, `A = δ Z c / (2 q₁)` and `B = δ Z / q₂`. -/
noncomputable def doubleV (X Y Z τ T G A B : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - X - X * Real.log (p.1 / X)) + (p.2.1 - Y - Y * Real.log (p.2.1 / Y))
    + A * om X Y Z τ T p ^ 2 + B * psi G (1 + om X Y Z τ T p) (p.2.2 / Z)

/-- The derivative with respect to `ω`. -/
noncomputable def doubleVω (X Y Z τ T G A B : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * A * om X Y Z τ T p + B * ((1 + om X Y Z τ T p) / (1 + om X Y Z τ T p + G)
    * (G / (1 + om X Y Z τ T p + G) * (p.2.2 / Z / (1 + om X Y Z τ T p) - 1)
      - (1 + G / (1 + om X Y Z τ T p + G)) * Real.log (p.2.2 / Z / (1 + om X Y Z τ T p))))

/-- The derivative with respect to `u`. -/
noncomputable def doubleVu (X Y Z τ T G B : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  B * ((1 + om X Y Z τ T p) / (1 + om X Y Z τ T p + G) * (1 - (1 + om X Y Z τ T p) / (p.2.2 / Z)))

namespace Num

variable (n : Num γ δ ν μS μI μR X Y Z τ q₁ q₂ k T g gx κ c)
include n

theorem region {p : ℝ × ℝ × ℝ} (hp : p ∈ doubleDom μS τ q₁ k) :
    -((k - 1) * (1 + g - gx)) ≤ k * om X Y Z τ T p ∧ om X Y Z τ T p ≤ κ ∧
      gx * (p.1 / X) ≤ 1 + g + om X Y Z τ T p ∧ 1 / 2 ≤ 1 + om X Y Z τ T p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have hT := n.T_pos
  have hq := n.q1_pos
  obtain ⟨P, hP⟩ : ∃ P, P = p.1 + p.2.1 + τ * p.2.2 := ⟨_, rfl⟩
  have e1 : om X Y Z τ T p * T = P - T * (1 + g) := by
    unfold om; rw [div_mul_cancel₀ _ hT.ne', ← hP, n.size_eq]
  rw [← hP] at h4 h5
  have b1 : -((k - 1) * (1 + g - gx)) ≤ k * om X Y Z τ T p := by
    have : q₁ * T * -((k - 1) * (1 + g - gx)) ≤ q₁ * T * (k * om X Y Z τ T p) := by
      have e2 : q₁ * T * (k * om X Y Z τ T p) = k * q₁ * P - k * q₁ * (T * (1 + g)) := by
        linear_combination k * q₁ * e1
      have e3 := n.μS_eq
      rw [n.eq_κ] at e3
      rw [e2]; linarith
    exact le_of_mul_le_mul_left this (mul_pos hq hT)
  have b2 : om X Y Z τ T p ≤ κ := by
    have : q₁ * T * om X Y Z τ T p ≤ q₁ * T * κ := by
      have e2 : q₁ * T * om X Y Z τ T p = q₁ * P - q₁ * (T * (1 + g)) := by
        linear_combination q₁ * e1
      rw [e2]; linarith [n.μS_eq]
    exact le_of_mul_le_mul_left this (mul_pos hq hT)
  refine ⟨b1, b2, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hT
    have e2 : gx * (p.1 / X) * T = p.1 := by
      have := n.city.X_pos.ne'
      field_simp
      linear_combination n.eq_gx
    rw [e2]
    linarith [mul_pos n.τ_pos h3]
  · have h6 : 0 ≤ (2 - k) * (1 + g - gx) :=
      mul_nonneg (by linarith [n.k_le]) (by linarith [n.gx_lt])
    have h7 : k * -(1 + g - gx) ≤ k * (2 * om X Y Z τ T p) := by linarith
    linarith [le_of_mul_le_mul_left h7 (by linarith [n.k_gt]), n.g_le]

/-- **Dissipation**, as an identity. -/
theorem diss_eq {x y z f : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hM : 0 < 1 + om X Y Z τ T (x, y, z)) :
    (1 - X / x + doubleVω X Y Z τ T (max g 0) (δ * Z * c / (2 * q₁)) (δ * Z / q₂) (x, y, z) / T)
          * (μS * (1 - x) - ν * x + δ * z - x * f)
        + (1 - Y / y
          + doubleVω X Y Z τ T (max g 0) (δ * Z * c / (2 * q₁)) (δ * Z / q₂) (x, y, z) / T)
          * (x * f - (γ + μI) * y)
        + (τ * (doubleVω X Y Z τ T (max g 0) (δ * Z * c / (2 * q₁)) (δ * Z / q₂) (x, y, z) / T)
          + doubleVu X Y Z τ T (max g 0) (δ * Z / q₂) (x, y, z) / Z)
          * (γ * y + ν * x - (δ + μR) * z)
      = (X - x * Y / y) * f + (γ + μI) * Y * (Real.log (x / X) - y / Y + 1)
        - (δ * Z * redE g (max g 0) gx κ c k (q₁ / q₂) (q₁ * q₂ / (γ * δ)) (x / X)
            (om X Y Z τ T (x, y, z)) (z / Z / (1 + om X Y Z τ T (x, y, z)))
          + ν * τ * (γ + μI) * X / q₂ * (x / X - 1 - Real.log (x / X))) := by
  have hX := n.city.X_pos
  have hY := n.city.Y_pos
  have hZ := n.city.Z_pos
  have hT := n.T_pos
  have hq := n.q1_pos
  have hq2 := n.q2_pos
  have h1 := n.size_deriv x y z
  have h2 := n.z_deriv x y z
  have hG : 0 ≤ max g 0 := le_max_right _ _
  -- the terms with `x` and `y` alone
  have h3 : (1 - X / x) * (μS * (1 - x) - ν * x + δ * z - x * f)
        + (1 - Y / y) * (x * f - (γ + μI) * y)
      = (X - x * Y / y) * f + (γ + μI) * Y * (Real.log (x / X) - y / Y + 1)
        - ((δ * Z + μS) * (1 / (x / X) - 1 + Real.log (x / X))
          + (μS + ν) * X * (x / X - 1 - Real.log (x / X))
          - (δ * z - δ * Z) * (1 - 1 / (x / X))) := by
    generalize Real.log (x / X) = l
    have h := sub_eq_zero.2 n.city.eq_x
    rw [← sub_eq_zero, ← mul_zero l, ← h]
    field_simp
    ring
  have h4 := n.aX_eq
  have h5 := n.θμ_eq
  unfold om at hM ⊢
  simp only at hM ⊢
  unfold doubleVω doubleVu redE om
  simp only
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (x + y + τ * z - (X + Y + τ * Z)) / T := ⟨_, rfl⟩
  rw [← hω] at h1 h2 hM ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = z / Z / (1 + ω) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hu : z / Z = (1 + ω) * s := by rw [hs]; field_simp
  have hz' : z = (1 + ω) * s * Z := by rw [← hu]; field_simp
  rw [← hs, hu]
  rw [hu] at h2
  have hr1 : (1 + ω) / ((1 + ω) * s) = 1 / s := by field_simp
  rw [hr1]
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log s := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (x / X) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (1 + ω) / (1 + ω + max g 0) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = max g 0 / (1 + ω + max g 0) := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = x / X := ⟨_, rfl⟩
  rw [← hL, ← hl, ← hR, ← hS, ← hpr]
  rw [← hl, ← hpr, h4] at h3
  rw [← hpr] at h1 h2
  have h6 : δ * z = δ * Z * ((1 + ω) * s) := by linear_combination δ * hz'
  -- collect the terms
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (δ * Z * c / (2 * q₁)) * ω
    + δ * Z / q₂ * (R * (S * (s - 1) - (1 + S) * L)) := ⟨_, rfl⟩
  rw [← hW]
  have e1 : W / T * (T * (q₁ * (ω + κ * (pr - 1))))
      = δ * Z * (c * ω * (ω + κ * (pr - 1))
        + R * (q₁ / q₂ * (ω + κ * (pr - 1)) * (S * (s - 1) - (1 + S) * L))) := by
    rw [hW]; field_simp
  have e2 : δ * Z / q₂ * (R * (1 - 1 / s)) / Z
        * (Z * (q₂ * ((1 + ω) * s - (1 + g + ω - g * pr))))
      = δ * Z * (R * ((1 - 1 / s) * ((1 + ω) * s - (1 + g + ω - g * pr)))) := by field_simp
  linear_combination h3 + W / T * h1 + δ * Z / q₂ * (R * (1 - 1 / s)) / Z * h2 - e1 - e2
    + (1 / pr - 1 + l) * h5 + (1 - 1 / pr) * h6

theorem exists_cityV :
    ∃ v vx vy vz, CityV γ δ ν μS μI μR X Y Z (doubleDom μS τ q₁ k) (Ici 0) v vx vy vz ∧
      (∀ p ∈ doubleDom μS τ q₁ k, 0 ≤ v p) ∧
      ∀ b, ∃ K ⊆ doubleDom μS τ q₁ k, IsCompact K ∧ ∀ p ∈ doubleDom μS τ q₁ k, v p ≤ b → p ∈ K := by
  have hX := n.city.X_pos
  have hY := n.city.Y_pos
  have hZ := n.city.Z_pos
  have hT := n.T_pos
  have hq := n.q1_pos
  have hq2 := n.q2_pos
  have hc := n.c_pos
  have hτ := n.τ_pos
  have hδ := n.city.δ_pos
  obtain ⟨G, hG⟩ : ∃ G, G = max g 0 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; exact le_max_right _ _
  obtain ⟨A, hA⟩ : ∃ A, A = δ * Z * c / (2 * q₁) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = δ * Z / q₂ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  let D := doubleDom μS τ q₁ k
  have hM : ∀ p ∈ D, 1 / 2 ≤ 1 + om X Y Z τ T p := fun p hp => (n.region hp).2.2.2
  have hM0 : ∀ p ∈ D, 0 < 1 + om X Y Z τ T p := fun p hp => by linarith [hM p hp]
  have hnn : ∀ p ∈ D, 0 ≤ p.1 - X - X * Real.log (p.1 / X) ∧
      0 ≤ p.2.1 - Y - Y * Real.log (p.2.1 / Y) ∧ 0 ≤ A * om X Y Z τ T p ^ 2 ∧
      0 ≤ B * psi G (1 + om X Y Z τ T p) (p.2.2 / Z) := fun p hp =>
    ⟨goh_nonneg hX hp.1, goh_nonneg hY hp.2.1, mul_nonneg hA0.le (sq_nonneg _),
      mul_nonneg hB0.le (mul_nonneg (div_nonneg (sq_nonneg _) (by linarith [hM0 p hp]))
        (hfun_nonneg (div_pos (div_pos hp.2.2.1 hZ) (hM0 p hp))))⟩
  -- continuity
  have cx : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1) D := by fun_prop
  have cy : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) D := by fun_prop
  have cz : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2 / Z) D := by fun_prop
  have cω : ContinuousOn (fun p => om X Y Z τ T p) D := by unfold om; fun_prop
  have cM : ContinuousOn (fun p => 1 + om X Y Z τ T p) D := continuousOn_const.add cω
  have cMG : ContinuousOn (fun p => 1 + om X Y Z τ T p + G) D := cM.add continuousOn_const
  have hMG : ∀ p ∈ D, 1 + om X Y Z τ T p + G ≠ 0 := fun p hp => by linarith [hM0 p hp]
  have hMne : ∀ p ∈ D, 1 + om X Y Z τ T p ≠ 0 := fun p hp => (hM0 p hp).ne'
  have hu0 : ∀ p ∈ D, 0 < p.2.2 / Z := fun p hp => div_pos hp.2.2.1 hZ
  have cs : ContinuousOn (fun p => p.2.2 / Z / (1 + om X Y Z τ T p)) D := cz.div cM hMne
  have cls : ContinuousOn (fun p => Real.log (p.2.2 / Z / (1 + om X Y Z τ T p))) D :=
    cs.log fun p hp => (div_pos (hu0 p hp) (hM0 p hp)).ne'
  have cK : ContinuousOn (fun p => (1 + om X Y Z τ T p) / (1 + om X Y Z τ T p + G)) D :=
    cM.div cMG hMG
  have cS : ContinuousOn (fun p => G / (1 + om X Y Z τ T p + G)) D :=
    continuousOn_const.div cMG hMG
  have cVω : ContinuousOn (fun p => doubleVω X Y Z τ T G A B p) D :=
    (continuousOn_const.mul cω).add (continuousOn_const.mul (cK.mul
      ((cS.mul (cs.sub continuousOn_const)).sub ((continuousOn_const.add cS).mul cls))))
  have cVu : ContinuousOn (fun p => doubleVu X Y Z τ T G B p) D :=
    continuousOn_const.mul (cK.mul (continuousOn_const.sub
      (cM.div cz fun p hp => (hu0 p hp).ne')))
  have cG : ∀ {a : ℝ} {r : ℝ × ℝ × ℝ → ℝ}, 0 < a → ContinuousOn r D → (∀ p ∈ D, 0 < r p) →
      ContinuousOn (fun p => r p - a - a * Real.log (r p / a)) D := fun ha hr h0 =>
    (hr.sub continuousOn_const).sub (continuousOn_const.mul
      ((hr.div_const _).log fun p hp => (div_pos (h0 p hp) ha).ne'))
  have cD : ∀ {a : ℝ} {r : ℝ × ℝ × ℝ → ℝ}, ContinuousOn r D → (∀ p ∈ D, 0 < r p) →
      ContinuousOn (fun p => 1 - a / r p) D :=
    fun hr h0 => continuousOn_const.sub (continuousOn_const.div hr fun p hp => (h0 p hp).ne')
  have cψ : ContinuousOn (fun p => psi G (1 + om X Y Z τ T p) (p.2.2 / Z)) D :=
    ((cM.pow 2).div cMG hMG).mul ((cs.sub continuousOn_const).sub cls)
  refine ⟨doubleV X Y Z τ T G A B, fun p => 1 - X / p.1 + doubleVω X Y Z τ T G A B p / T,
    fun p => 1 - Y / p.2.1 + doubleVω X Y Z τ T G A B p / T,
    fun p => τ * (doubleVω X Y Z τ T G A B p / T) + doubleVu X Y Z τ T G B p / Z,
    ⟨fun p hp => ⟨hp.1, hp.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun p hp => ?_, fun b => ?_⟩
  · exact (((cG hX cx fun p hp => hp.1).add (cG hY cy fun p hp => hp.2.1)).add
      (continuousOn_const.mul (cω.pow 2))).add (continuousOn_const.mul cψ)
  · exact (cD cx fun p hp => hp.1).add (cVω.div_const _)
  · exact (cD cy fun p hp => hp.2.1).add (cVω.div_const _)
  · exact (continuousOn_const.mul (cVω.div_const _)).add (cVu.div_const _)
  · intro x y z x' y' z' S t hx hy hz hD
    have d1 := (((hx.add hy).add (hz.const_mul τ)).sub_const (X + Y + τ * Z)).div_const T
    have d2 := hasDeriv_psi (d1.const_add 1) (hz.div_const Z) hG0 (hM0 _ hD) (hu0 _ hD)
    refine ((((hasDeriv_goh hX hx hD.1).add (hasDeriv_goh hY hy hD.2.1)).add
      ((d1.pow 2).const_mul A)).add (d2.const_mul B)).congr_deriv ?_
    simp only [Pi.add_apply]
    unfold doubleVω doubleVu om
    simp only
    push_cast
    ring
  · intro x y z f hD _
    obtain ⟨r1, r2, r3, r4⟩ := n.region hD
    have hM' := hM0 _ hD
    have hx : 0 < x := hD.1
    have hy : 0 < y := hD.2.1
    have hz : 0 < z := hD.2.2.1
    have hp : 0 < x / X := div_pos hx hX
    have key := n.diss_eq (f := f) hx hy hz hM'
    rw [← hG, ← hA, ← hB] at key
    simp only
    rw [key]
    have h1 := redE_pos n.k_gt n.k_le n.gx_pos n.gx_lt n.g_le n.eq_κ n.eq_c (div_pos hq hq2)
      ((div_lt_one hq2).2 n.ε_lt) n.θ_ge hp
      (div_pos (hu0 _ hD) hM') r1 r2 r3
    rw [← hG] at h1
    simp only at h1
    have hD0 : 0 < δ * Z := mul_pos hδ hZ
    have h2 : 0 ≤ ν * τ * (γ + μI) * X / q₂ * (x / X - 1 - Real.log (x / X)) := by
      refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg n.city.ν_nonneg hτ.le)
        (by linarith [n.city.γ_pos, n.city.μI_pos])) hX.le) hq2.le) (hfun_nonneg hp)
    rcases h1 with h1 | ⟨h3, h4, h5⟩
    · have := mul_pos hD0 h1
      exact ⟨by linarith, fun _ => by linarith⟩
    · have hne : (x, y, z) = (X, Y, Z) := by
        rw [h4, add_zero, div_one] at h5
        rw [div_eq_one_iff_eq hX.ne'] at h3
        rw [div_eq_one_iff_eq hZ.ne'] at h5
        unfold om at h4
        rw [div_eq_zero_iff, or_iff_left hT.ne'] at h4
        simp only at h4
        subst h3 h5
        have : y = Y := by linarith
        rw [this]
      refine ⟨?_, fun h => absurd hne h⟩
      have h6 : redE g G gx κ c k (q₁ / q₂) (q₁ * q₂ / (γ * δ)) (x / X) (om X Y Z τ T (x, y, z))
          (z / Z / (1 + om X Y Z τ T (x, y, z))) = 0 := by
        rw [h5, h4, h3]; unfold redE; simp
      rw [h6]
      linarith
  · obtain ⟨n1, n2, n3, n4⟩ := hnn p hp
    unfold doubleV
    linarith
  · -- compact sublevel sets
    obtain ⟨w0, hw0⟩ : ∃ w0, w0 = B * (1 / 4 / (1 + κ + G)) := ⟨_, rfl⟩
    have hκ := n.κ_pos
    have hw0' : 0 < w0 := by rw [hw0]; positivity
    have hcl : IsClosed {p : ℝ × ℝ × ℝ | μS ≤ k * q₁ * (p.1 + p.2.1 + τ * p.2.2) ∧
        q₁ * (p.1 + p.2.1 + τ * p.2.2) ≤ μS} := by
      have h1 : IsClosed {p : ℝ × ℝ × ℝ | μS ≤ k * q₁ * (p.1 + p.2.1 + τ * p.2.2)} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have h2 : IsClosed {p : ℝ × ℝ × ℝ | q₁ * (p.1 + p.2.1 + τ * p.2.2) ≤ μS} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact h1.inter h2
    refine ⟨(Icc (X * Real.exp (-(b / X + 1))) (2 * (b + X))
      ×ˢ Icc (Y * Real.exp (-(b / Y + 1))) (2 * (b + Y))
      ×ˢ Icc (Z * (1 / 2 * Real.exp (-(b / w0 + 1)))) (μS / q₁ / τ))
        ∩ {p | μS ≤ k * q₁ * (p.1 + p.2.1 + τ * p.2.2) ∧ q₁ * (p.1 + p.2.1 + τ * p.2.2) ≤ μS},
      fun p hp => ?_, (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right hcl,
      fun p hp hb => ?_⟩
    · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
      exact ⟨(mul_pos hX (Real.exp_pos _)).trans_le h1.1, (mul_pos hY (Real.exp_pos _)).trans_le h2.1,
        (mul_pos hZ (mul_pos (by norm_num) (Real.exp_pos _))).trans_le h3.1, h4⟩
    · obtain ⟨n1, n2, n3, n4⟩ := hnn p hp
      unfold doubleV at hb
      have b1 : p.1 - X - X * Real.log (p.1 / X) ≤ b := by linarith
      have b2 : p.2.1 - Y - Y * Real.log (p.2.1 / Y) ≤ b := by linarith
      have b3 : B * psi G (1 + om X Y Z τ T p) (p.2.2 / Z) ≤ b := by linarith
      obtain ⟨r1, r2, r3, r4⟩ := n.region hp
      have hM' := hM0 p hp
      obtain ⟨M, hMdef⟩ : ∃ M, M = 1 + om X Y Z τ T p := ⟨_, rfl⟩
      rw [← hMdef] at b3 r4 hM'
      have hs := div_pos (hu0 p hp) hM'
      have b4 : w0 * hfun (p.2.2 / Z / M) ≤ b := by
        refine le_trans ?_ b3
        unfold psi
        rw [hw0, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hfun_nonneg hs)) hB0.le
        exact div_le_div₀ (sq_nonneg _) (by nlinarith) (by linarith) (by linarith)
      have b5 : Real.exp (-(b / w0 + 1)) ≤ p.2.2 / Z / M := by
        rw [← Real.le_log_iff_exp_le hs]
        have : hfun (p.2.2 / Z / M) ≤ b / w0 := by rw [le_div_iff₀' hw0']; exact b4
        unfold hfun at this
        linarith
      have b6 : Z * (1 / 2 * Real.exp (-(b / w0 + 1))) ≤ p.2.2 := by
        rw [le_div_iff₀ hM', le_div_iff₀ hZ] at b5
        have := mul_le_mul_of_nonneg_left r4 (mul_pos hZ (Real.exp_pos (-(b / w0 + 1)))).le
        linarith
      have b7 : p.2.2 ≤ μS / q₁ / τ := by
        rw [le_div_iff₀ hτ, le_div_iff₀ hq]
        have := mul_pos hq (add_pos hp.1 hp.2.1)
        linarith [hp.2.2.2.2]
      exact ⟨⟨⟨goh_lower hX hp.1 b1, by linarith [goh_upper hX hp.1]⟩,
        ⟨goh_lower hY hp.2.1 b2, by linarith [goh_upper hY hp.2.1]⟩, ⟨b6, b7⟩⟩, hp.2.2.2⟩

end Num

end SIRS.Unified.Unordered.Double
