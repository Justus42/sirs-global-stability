module

public import SIRS.Lyapunov

@[expose] public section

/-!
# A function `V` that decreases for all rates and any number of cities

  `V = ∑ i, c i * [ (x i - x* i - x* i * log (x i / x* i)) + (y i - y* i - y* i * log (y i / y* i))
                    + y* i * (z i * log (z i / z* i) - z i + z* i) ]`

`entropyVdot_eq`: if the matrix `c i * x* i * W i j * y* j` has equal row and column sums, then the
derivative of `V` along the model is minus a sum of nonnegative terms. There is no condition on the
rates. `entropyVdot_neg`: it is negative at every state with `x, y, z > 0` except the equilibrium.
-/

open Set

namespace SIRS

/-- `h a = a - 1 - log a`, nonnegative, zero only at `a = 1`. -/
noncomputable def hfun (a : ℝ) : ℝ := a - 1 - Real.log a

/-- `a * log a - a + 1`, nonnegative, zero only at `a = 1`. -/
noncomputable def entfun (a : ℝ) : ℝ := a * Real.log a - a + 1

theorem hfun_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ hfun a := by
  have := Real.log_le_sub_one_of_pos ha
  unfold hfun; linarith

theorem entfun_pos {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) : 0 < entfun a := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.2 ha) (inv_ne_one.2 h1)
  rw [Real.log_inv] at h
  have h2 := mul_lt_mul_of_pos_left h ha
  rw [mul_sub, mul_inv_cancel₀ ha.ne'] at h2
  unfold entfun; linarith

theorem entfun_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ entfun a := by
  rcases eq_or_ne a 1 with rfl | h
  · simp [entfun]
  · exact (entfun_pos ha h).le

/-- **The identity for a single city** (step 3 of the plain-text proof); `X` is `x*`. -/
theorem city_identity (X : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    Real.log s - u * (1 - 1 / s) + Real.log u * (X * (s - 1) + (1 - X) * (u - 1))
      = (1 - X * s) * hfun (u / s) + (1 - X) * entfun u + X * entfun s := by
  unfold hfun entfun
  rw [Real.log_div hu.ne' hs.ne']
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- The function `V`. Only meaningful where all `x i`, `y i` are positive and all `z i` nonnegative. -/
noncomputable def entropyV (c : ι → ℝ) (e s : State ι) : ℝ :=
  ∑ i, c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
    + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
    + e.y i * (s.z i * Real.log (s.z i / e.z i) - s.z i + e.z i))

/-- The derivative of `entropyV` along the vector field; note `x' = -(y' + z')`. -/
noncomputable def entropyVdot (P : Params ι) (c : ι → ℝ) (e s : State ι) : ℝ :=
  ∑ i, c i * ((1 - e.x i / s.x i) * (-(P.dy s i + P.dz s i))
    + (1 - e.y i / s.y i) * P.dy s i
    + e.y i * Real.log (s.z i / e.z i) * P.dz s i)

/-- `entropyVdot` really is the derivative along solutions. -/
theorem hasDerivWithinAt_entropyV {P : Params ι} {c : ι → ℝ} {e : State ι} {u : ℝ → State ι}
    (hu : P.IsSolution u) (hex : ∀ i, 0 < e.x i) (hey : ∀ i, 0 < e.y i) (hez : ∀ i, 0 < e.z i)
    {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i, 0 < (u t).x i) (hy : ∀ i, 0 < (u t).y i)
    (hz : ∀ i, 0 < (u t).z i) :
    HasDerivWithinAt (fun τ => entropyV c e (u τ)) (entropyVdot P c e (u t)) (Ici 0) t := by
  have hyd : ∀ i, HasDerivWithinAt (fun τ => (u τ).y i) (P.dy (u t) i) (Ici 0) t := fun i =>
    (hasDerivWithinAt_pi.1 (hu t ht).fst) i
  have hzd : ∀ i, HasDerivWithinAt (fun τ => (u τ).z i) (P.dz (u t) i) (Ici 0) t := fun i =>
    (hasDerivWithinAt_pi.1 (hu t ht).snd) i
  unfold entropyV entropyVdot
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  have hxd : HasDerivWithinAt (fun τ => (u τ).x i) (-(P.dy (u t) i + P.dz (u t) i)) (Ici 0) t :=
    (((hyd i).const_sub 1).sub (hzd i)).congr_deriv (by ring)
  have hlx := (hxd.div_const (e.x i)).log (div_pos (hx i) (hex i)).ne'
  have hly := ((hyd i).div_const (e.y i)).log (div_pos (hy i) (hey i)).ne'
  have hlz := ((hzd i).div_const (e.z i)).log (div_pos (hz i) (hez i)).ne'
  have h := ((((hxd.sub_const (e.x i)).sub (hlx.const_mul (e.x i))).add
    (((hyd i).sub_const (e.y i)).sub (hly.const_mul (e.y i)))).add
    (((((hzd i).mul hlz).sub (hzd i)).add_const (e.z i)).const_mul (e.y i))).const_mul (c i)
  refine h.congr_deriv ?_
  have h1 := (hex i).ne'
  have h2 := (hx i).ne'
  have h3 := (hey i).ne'
  have h4 := (hy i).ne'
  have h5 := (hez i).ne'
  have h6 := (hz i).ne'
  field_simp
  ring

/-- The contribution of one city to `V'`. The last sum cancels when all cities are added. -/
theorem entropy_city {P : Params ι} {e s : State ι} (he : P.field e = 0) (hex : ∀ i, 0 < e.x i)
    (hey : ∀ i, 0 < e.y i) (hez : ∀ i, 0 < e.z i) (hx : ∀ i, 0 < s.x i) (hy : ∀ i, 0 < s.y i)
    (hz : ∀ i, 0 < s.z i) (i : ι) :
    (1 - e.x i / s.x i) * (-(P.dy s i + P.dz s i)) + (1 - e.y i / s.y i) * P.dy s i
        + e.y i * Real.log (s.z i / e.z i) * P.dz s i
      = -(∑ j, e.x i * P.W i j * e.y j
            * hfun (s.x i / e.x i * (s.y j / e.y j) / (s.y i / e.y i)))
        - P.γ i * e.y i * ((1 - s.x i) * hfun (s.z i / e.z i / (s.x i / e.x i))
            + (1 - e.x i) * entfun (s.z i / e.z i) + e.x i * entfun (s.x i / e.x i))
        + ∑ j, e.x i * P.W i j * e.y j
            * ((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i))) := by
  have hdy : e.x i * ∑ j, P.W i j * e.y j = P.γ i * e.y i :=
    sub_eq_zero.1 (congrFun (congrArg Prod.fst he) i)
  have hdz : P.γ i * e.y i = P.δ i * e.z i :=
    sub_eq_zero.1 (congrFun (congrArg Prod.snd he) i)
  have x0 := hex i
  have y0 := hey i
  have z0 := hez i
  have x1 := hx i
  have y1 := hy i
  have z1 := hz i
  -- both sums over `j` together
  have hsum : -(∑ j, e.x i * P.W i j * e.y j
            * hfun (s.x i / e.x i * (s.y j / e.y j) / (s.y i / e.y i)))
        + ∑ j, e.x i * P.W i j * e.y j
            * ((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
      = e.x i * (∑ j, P.W i j * s.y j) * (1 - s.x i / e.x i / (s.y i / e.y i))
        + P.γ i * e.y i * (1 + Real.log (s.x i / e.x i) - s.y i / e.y i) := by
    rw [← hdy, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a1 := div_pos x1 x0
    have a2 := div_pos (hy j) (hey j)
    have a3 := div_pos y1 y0
    have y2 := (hey j).ne'
    unfold hfun
    rw [Real.log_div (mul_pos a1 a2).ne' a3.ne', Real.log_mul a1.ne' a2.ne']
    field_simp
    ring
  have hcity := city_identity (e.x i) (div_pos x1 x0) (div_pos z1 z0)
  rw [mul_div_cancel₀ _ x0.ne'] at hcity
  rw [← hcity, sub_add_eq_add_sub, hsum]
  -- what is left is algebra, with the equations of the equilibrium
  have hδ : P.δ i = P.γ i * e.y i / e.z i := by rw [eq_div_iff z0.ne', hdz]
  have hxe : e.x i = 1 - e.y i - e.z i := rfl
  have hys : s.y i = 1 - s.x i - s.z i := by have := s.x_add_y_add_z i; linarith
  have hz' : P.dz s i = -P.γ i * (e.x i * (s.x i / e.x i - 1)
      + (1 - e.x i) * (s.z i / e.z i - 1)) := by
    rw [mul_sub, mul_div_cancel₀ _ x0.ne']
    simp only [Params.dz]
    rw [hδ, hys, hxe]
    field_simp
    ring
  have hlogs : e.y i * Real.log (s.z i / e.z i) * P.dz s i = -(P.γ i * e.y i
      * (Real.log (s.z i / e.z i) * (e.x i * (s.x i / e.x i - 1)
      + (1 - e.x i) * (s.z i / e.z i - 1)))) := by rw [hz']; ring
  rw [hlogs]
  simp only [Params.dy, Params.dz]
  rw [hδ]
  field_simp
  ring

/-- **The derivative of `V` as minus a sum of nonnegative terms.** No condition on the rates. -/
theorem entropyVdot_eq {P : Params ι} {c : ι → ℝ} {e s : State ι} (he : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (hex : ∀ i, 0 < e.x i) (hey : ∀ i, 0 < e.y i) (hez : ∀ i, 0 < e.z i)
    (hx : ∀ i, 0 < s.x i) (hy : ∀ i, 0 < s.y i) (hz : ∀ i, 0 < s.z i) :
    entropyVdot P c e s
      = -(∑ i, ∑ j, c i * (e.x i * P.W i j * e.y j)
            * hfun (s.x i / e.x i * (s.y j / e.y j) / (s.y i / e.y i)))
        - ∑ i, c i * (P.γ i * e.y i) * ((1 - s.x i) * hfun (s.z i / e.z i / (s.x i / e.x i))
            + (1 - e.x i) * entfun (s.z i / e.z i) + e.x i * entfun (s.x i / e.x i)) := by
  set φ : ι → ℝ := fun j => s.y j / e.y j - Real.log (s.y j / e.y j) with hφ
  have hzero : ∑ i, ∑ j, c i * (e.x i * P.W i j * e.y j) * (φ j - φ i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hc i]
  rw [← add_zero (_ - _), ← hzero, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entropy_city he hex hey hez hx hy hz i, mul_add, mul_sub, mul_neg, Finset.mul_sum,
    Finset.mul_sum]
  simp only [hφ, mul_assoc]

/-- **`V` strictly decreases** at every state with `x, y, z > 0` except the equilibrium. -/
theorem entropyVdot_neg {P : Params ι} (hP : P.Valid) {c : ι → ℝ} {e s : State ι}
    (he : P.field e = 0) (hc0 : ∀ i, 0 < c i)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (hex : ∀ i, 0 < e.x i) (hey : ∀ i, 0 < e.y i) (hez : ∀ i, 0 < e.z i)
    (hx : ∀ i, 0 < s.x i) (hy : ∀ i, 0 < s.y i) (hz : ∀ i, 0 < s.z i) (hne : s ≠ e) :
    entropyVdot P c e s < 0 := by
  have hb : ∀ i, 0 < c i * (P.γ i * e.y i) := fun i =>
    mul_pos (hc0 i) (mul_pos (hP.γ_pos i) (hey i))
  have hx1 : ∀ i, 0 < 1 - s.x i := fun i => by
    linarith [s.x_add_y_add_z i, hy i, hz i]
  have hX1 : ∀ i, 0 < 1 - e.x i := fun i => by
    linarith [e.x_add_y_add_z i, hey i, hez i]
  have t1 : ∀ i, 0 ≤ (1 - s.x i) * hfun (s.z i / e.z i / (s.x i / e.x i)) := fun i =>
    mul_nonneg (hx1 i).le (hfun_nonneg (div_pos (div_pos (hz i) (hez i)) (div_pos (hx i) (hex i))))
  have t2 : ∀ i, 0 ≤ (1 - e.x i) * entfun (s.z i / e.z i) := fun i =>
    mul_nonneg (hX1 i).le (entfun_nonneg (div_pos (hz i) (hez i)))
  have t3 : ∀ i, 0 ≤ e.x i * entfun (s.x i / e.x i) := fun i =>
    mul_nonneg (hex i).le (entfun_nonneg (div_pos (hx i) (hex i)))
  have hfirst : 0 ≤ ∑ i, ∑ j, c i * (e.x i * P.W i j * e.y j)
      * hfun (s.x i / e.x i * (s.y j / e.y j) / (s.y i / e.y i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hc0 i).le (mul_nonneg (mul_nonneg (hex i).le
        (hP.irreducible.nonneg i j)) (hey j).le))
        (hfun_nonneg (div_pos (mul_pos (div_pos (hx i) (hex i)) (div_pos (hy j) (hey j)))
          (div_pos (hy i) (hey i))))
  obtain ⟨i, hi⟩ : ∃ i, s.x i ≠ e.x i ∨ s.z i ≠ e.z i := by
    by_contra! hall
    refine hne (Prod.ext (funext fun i => ?_) (funext fun i => (hall i).2))
    have := s.x_add_y_add_z i
    have := e.x_add_y_add_z i
    have := hall i
    change s.y i = e.y i
    linarith
  have hsecond : 0 < ∑ i, c i * (P.γ i * e.y i)
      * ((1 - s.x i) * hfun (s.z i / e.z i / (s.x i / e.x i))
        + (1 - e.x i) * entfun (s.z i / e.z i) + e.x i * entfun (s.x i / e.x i)) := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hb i).le
      (add_nonneg (add_nonneg (t1 i) (t2 i)) (t3 i))) ⟨i, Finset.mem_univ i, mul_pos (hb i) ?_⟩
    rcases hi with h | h
    · have := mul_pos (hex i) (entfun_pos (div_pos (hx i) (hex i))
        (fun h' => h ((div_eq_one_iff_eq (hex i).ne').1 h')))
      linarith [t1 i, t2 i]
    · have := mul_pos (hX1 i) (entfun_pos (div_pos (hz i) (hez i))
        (fun h' => h ((div_eq_one_iff_eq (hez i).ne').1 h')))
      linarith [t1 i, t3 i]
  rw [entropyVdot_eq he hc hex hey hez hx hy hz]
  linarith

end SIRS
