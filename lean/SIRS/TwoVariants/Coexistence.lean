module

public import SIRS.TwoVariants.Statement

@[expose] public section

/-!
# Three cities: the only equilibrium with both variants

`eq_coexistence`: every admissible equilibrium of `threeCities` at which both variants are present
is `coexistence`.

Let `a, b, c` be the inverses of the susceptible fractions. The equations for `u` and for `v` each
have a nonzero solution only if

  `(a - 3) * (c - 1) * (b - 2) = 3 * (b + 2)`   and   `(a - 2) * (b - 5) * c = 12`,

and `u + v` is determined by `a, b, c` as well, which gives a third equation. Elimination of `a` and
`c` leaves `(b - 6) * h b = 0` for a polynomial `h` of degree 8. Positivity of the solutions forces
`5 < b < 8`, and there `h` is positive. So `b = 6`.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

namespace Coexistence

/-- The polynomial that remains after the elimination. -/
def h (b : ℝ) : ℝ :=
  b ^ 8 - 77 * b ^ 7 + 1698 * b ^ 6 - 13150 * b ^ 5 + 37277 * b ^ 4 - 57081 * b ^ 3
    + 211120 * b ^ 2 - 76460 * b + 3600

/-- `h` is positive between `5` and `8`: on both halves its Bernstein coefficients are positive. -/
theorem h_pos {b : ℝ} (h5 : 5 < b) (h8 : b < 8) : 0 < h b := by
  rcases le_total b (13 / 2) with h1 | h1
  · obtain ⟨s, hs⟩ : ∃ s, s = b - 5 := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = 13 / 2 - b := ⟨_, rfl⟩
    have hs0 : 0 < s := by linarith
    have ht0 : 0 ≤ t := by linarith
    have hb : h b = 102400 / 3 * t ^ 8 + 2109440 / 9 * s * t ^ 7 + 6016000 / 9 * s ^ 2 * t ^ 6
        + 27488512 / 27 * s ^ 3 * t ^ 5 + 23979904 / 27 * s ^ 4 * t ^ 4
        + 4049272 / 9 * s ^ 5 * t ^ 3 + 3815500 / 27 * s ^ 6 * t ^ 2
        + 1026502 / 27 * s ^ 7 * t + 75391 / 9 * s ^ 8 := by
      rw [h, hs, ht]; ring
    rw [hb]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, s = b - 13 / 2 := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = 8 - b := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by linarith
    have ht0 : 0 < t := by linarith
    have hb : h b = 75391 / 9 * t ^ 8 + 2592266 / 27 * s * t ^ 7 + 14775848 / 27 * s ^ 2 * t ^ 6
        + 5415280 / 3 * s ^ 3 * t ^ 5 + 32441648 / 9 * s ^ 4 * t ^ 4
        + 39792992 / 9 * s ^ 5 * t ^ 3 + 9780224 / 3 * s ^ 6 * t ^ 2
        + 35837440 / 27 * s ^ 7 * t + 6197248 / 27 * s ^ 8 := by
      rw [h, hs, ht]; ring
    rw [hb]
    positivity

/-- The third equation after `a` is eliminated. -/
def third (b c : ℝ) : ℝ :=
  2 * b ^ 4 * c ^ 3 + b ^ 4 * c ^ 2 - 36 * b ^ 3 * c ^ 3 + 10 * b ^ 3 * c ^ 2 + 8 * b ^ 3 * c
    + 220 * b ^ 2 * c ^ 3 - 230 * b ^ 2 * c ^ 2 + 22 * b ^ 2 * c + 12 * b ^ 2 - 470 * b * c ^ 3
    + 825 * b * c ^ 2 - 478 * b * c - 24 * b + 100 * c ^ 3 - 70 * c ^ 2 - 60 * c

/-- The coefficient of `c` in a linear consequence of the two equations for `b` and `c`. -/
def coeffA (b : ℝ) : ℝ :=
  b ^ 7 - 39 * b ^ 6 + 531 * b ^ 5 - 3091 * b ^ 4 + 6972 * b ^ 3 - 3078 * b ^ 2 + 4000 * b - 1080

/-- The constant term in that linear consequence. -/
def coeffB (b : ℝ) : ℝ :=
  6 * b ^ 6 - 186 * b ^ 5 + 1854 * b ^ 4 - 7302 * b ^ 3 + 9660 * b ^ 2 - 1800 * b - 720

/-- The algebra: the three equations have only one solution with `5 < b` and `0 < c`. -/
theorem solve {a b c S T : ℝ} (hb : 5 < b) (hc : 0 < c)
    (e1 : (a - 3) * (c - 1) * (b - 2) = 3 * (b + 2)) (e2 : (a - 2) * (b - 5) * c = 12)
    (r1 : a * (c - 1) * T + 3 * a * S = 3 * (a - 1))
    (r2 : 24 * b * T + b * (b - 2) * (a - 2) * S = 6 * (b - 1) * (b - 2))
    (r3 : c * T + S = c - 1) : a = 6 ∧ b = 6 ∧ c = 3 ∧ S = 1 / 2 ∧ T = 1 / 2 := by
  -- eliminate `S` and `T`
  have e3 : a ^ 2 * b ^ 2 * c ^ 2 - 5 * a ^ 2 * b ^ 2 * c + a ^ 2 * b ^ 2 - 2 * a ^ 2 * b * c ^ 2
      + 10 * a ^ 2 * b * c - 2 * a ^ 2 * b - 2 * a * b ^ 2 * c ^ 2 + 25 * a * b ^ 2 * c
      + 4 * a * b ^ 2 + 4 * a * b * c ^ 2 - 134 * a * b * c + 130 * a * b + 24 * a * c + 12 * a
      - 6 * b ^ 2 * c + 12 * b * c - 72 * b = 0 := by
    linear_combination (b * (a * b * c - 2 * a * c - 2 * b * c + 4 * c - 24)) * r1
      - (a * (2 * c + 1)) * r2
      - (a * b * (a * b * c - a * b - 2 * a * c + 2 * a - 2 * b * c + 2 * b + 4 * c - 76)) * r3
  -- eliminate `a`
  have p1 : (b - 2) * (b - 5) * c ^ 2 + 2 * (b - 8) * (b + 1) * c + 12 * (b - 2) = 0 := by
    linear_combination -((b - 5) * c) * e1 + ((c - 1) * (b - 2)) * e2
  have p3 : third b c = 0 := by
    rw [third]
    linear_combination ((b - 5) ^ 2 * c ^ 2 / 12) * e3 - ((a * b ^ 3 * c ^ 3
      - 5 * a * b ^ 3 * c ^ 2 + a * b ^ 3 * c - 7 * a * b ^ 2 * c ^ 3
        + 35 * a * b ^ 2 * c ^ 2 - 7 * a * b ^ 2 * c + 10 * a * b * c ^ 3
        - 50 * a * b * c ^ 2 + 10 * a * b * c + 15 * b ^ 3 * c ^ 2 + 6 * b ^ 3 * c
        - 177 * b ^ 2 * c ^ 2 + 36 * b ^ 2 * c + 12 * b ^ 2 + 570 * b * c ^ 2 - 498 * b * c
        - 24 * b - 120 * c ^ 2 - 60 * c) / 12) * e2
  -- eliminate `c`
  have hlin : coeffA b * c + coeffB b = 0 := by
    have h1 : 6 * (b - 5) * (coeffA b * c + coeffB b) = 0 := by
      rw [third] at p3
      rw [coeffA, coeffB]
      linear_combination ((b - 2) ^ 2 * (b - 5) ^ 2) * p3 - ((b - 5) * (2 * b ^ 5 * c
        - 3 * b ^ 5 - 40 * b ^ 4 * c + 88 * b ^ 4 + 292 * b ^ 3 * c
        - 762 * b ^ 3 - 910 * b ^ 2 * c + 2169 * b ^ 2 + 1040 * b * c - 560 * b - 200 * c
          - 180)) * p1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (by norm_num) (by linarith))
  have hb8 : b < 8 := by
    by_contra! h8
    have h1 : 0 < (b - 2) * (b - 5) * c ^ 2 :=
      mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hc 2)
    have h2 : 0 ≤ 2 * (b - 8) * (b + 1) * c :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc.le
    linarith
  have hb6 : b = 6 := by
    have h1 : (12 * (b - 5) * (b - 2) ^ 3 * h b) * (b - 6) = 0 := by
      rw [coeffA, coeffB] at hlin
      rw [h]
      linear_combination (b ^ 7 - 39 * b ^ 6 + 531 * b ^ 5 - 3091 * b ^ 4 + 6972 * b ^ 3
        - 3078 * b ^ 2
        + 4000 * b - 1080) ^ 2 * p1 - (b ^ 9 * c + 2 * b ^ 9 - 46 * b ^ 8 * c - 98 * b ^ 8
          + 814 * b ^ 7 * c
        + 1820 * b ^ 7 - 7198 * b ^ 6 * c - 16208 * b ^ 6 + 33919 * b ^ 5 * c
        + 70862 * b ^ 5 - 82792 * b ^ 4 * c - 133622 * b ^ 4 + 95266 * b ^ 3 * c
        + 81980 * b ^ 3 - 59860 * b ^ 2 * c - 117392 * b ^ 2 + 47560 * b * c - 35920 * b
        - 10800 * c + 24480) * hlin
    have h2 : 0 < 12 * (b - 5) * (b - 2) ^ 3 * h b :=
      mul_pos (mul_pos (by linarith) (pow_pos (by linarith) 3)) (h_pos hb hb8)
    linarith [(mul_eq_zero.1 h1).resolve_left h2.ne']
  subst hb6
  have hc3 : c = 3 := by
    have h1 : (c - 3) * (c - 4) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exfalso
      rw [show c = 4 by linarith] at p3
      norm_num [third] at p3
  subst hc3
  have ha : a = 6 := by linarith
  subst ha
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> linarith

end Coexistence

/-! ### From the model to the equations -/

/-- In terms of nine numbers: the equations of an equilibrium with both variants. -/
theorem coexistence_numbers {x₁ x₂ x₃ u₁ u₂ u₃ v₁ v₂ v₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hx₃ : 0 ≤ x₃) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hv₃ : 0 ≤ v₃) (hu : ¬ (u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0)) (hv : ¬ (v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0))
    (s₁ : x₁ + 101 * u₁ + 101 * v₁ = 1) (s₂ : x₂ + 101 * u₂ + 101 * v₂ = 1)
    (s₃ : x₃ + 101 * u₃ + 101 * v₃ = 1)
    (eu₁ : x₁ * (3 * u₁ + u₂ + u₃) = u₁) (eu₂ : x₂ * (2 * u₂ + 4 * u₃) = u₂)
    (eu₃ : x₃ * (3 * u₁ + u₃) = u₃) (ev₁ : x₁ * (2 * v₁ + 6 * v₂) = v₁)
    (ev₂ : x₂ * (5 * v₂ + 2 * v₃) = v₂) (ev₃ : x₃ * v₁ = v₃) :
    (u₁ = 4 / 1212 ∧ u₂ = 6 / 1212 ∧ u₃ = 6 / 1212) ∧
      (v₁ = 6 / 1212 ∧ v₂ = 4 / 1212 ∧ v₃ = 2 / 1212) := by
  -- all numbers are positive
  have px₁ : 0 < x₁ := hx₁.lt_of_ne' fun h => by
    rw [h, zero_mul] at eu₁ ev₁
    rw [h, ← eu₁, ← ev₁] at s₁
    norm_num at s₁
  have px₂ : 0 < x₂ := hx₂.lt_of_ne' fun h => by
    rw [h, zero_mul] at eu₂ ev₂
    rw [h, ← eu₂, ← ev₂] at s₂
    norm_num at s₂
  have px₃ : 0 < x₃ := hx₃.lt_of_ne' fun h => by
    rw [h, zero_mul] at eu₃ ev₃
    rw [h, ← eu₃, ← ev₃] at s₃
    norm_num at s₃
  have u13 : u₁ = 0 → u₂ = 0 ∧ u₃ = 0 := fun h => by
    rw [h] at eu₁
    have := (mul_eq_zero.1 eu₁).resolve_left px₁.ne'
    constructor <;> linarith
  have u21 : u₂ = 0 → u₃ = 0 := fun h => by
    rw [h] at eu₂
    have := (mul_eq_zero.1 eu₂).resolve_left px₂.ne'
    linarith
  have u32 : u₃ = 0 → u₁ = 0 := fun h => by
    rw [h] at eu₃
    have := (mul_eq_zero.1 eu₃).resolve_left px₃.ne'
    linarith
  have pu₁ : 0 < u₁ := hu₁.lt_of_ne' fun h => hu ⟨h, u13 h⟩
  have pu₃ : 0 < u₃ := hu₃.lt_of_ne' fun h => pu₁.ne' (u32 h)
  have pu₂ : 0 < u₂ := hu₂.lt_of_ne' fun h => pu₃.ne' (u21 h)
  have v12 : v₁ = 0 → v₂ = 0 := fun h => by
    rw [h] at ev₁
    have := (mul_eq_zero.1 ev₁).resolve_left px₁.ne'
    linarith
  have v23 : v₂ = 0 → v₃ = 0 := fun h => by
    rw [h] at ev₂
    have := (mul_eq_zero.1 ev₂).resolve_left px₂.ne'
    linarith
  have pv₁ : 0 < v₁ := hv₁.lt_of_ne' fun h => hv ⟨h, v12 h, v23 (v12 h)⟩
  have pv₃ : 0 < v₃ := ev₃ ▸ mul_pos px₃ pv₁
  have pv₂ : 0 < v₂ := hv₂.lt_of_ne' fun h => pv₃.ne' (v23 h)
  -- the inverses of the susceptible fractions
  obtain ⟨a, ha⟩ : ∃ a, a = x₁⁻¹ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x₂⁻¹ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x₃⁻¹ := ⟨_, rfl⟩
  have pa : 0 < a := ha ▸ inv_pos.2 px₁
  have pb : 0 < b := hb ▸ inv_pos.2 px₂
  have pc : 0 < c := hc ▸ inv_pos.2 px₃
  have ax : a * x₁ = 1 := by rw [ha]; exact inv_mul_cancel₀ px₁.ne'
  have bx : b * x₂ = 1 := by rw [hb]; exact inv_mul_cancel₀ px₂.ne'
  have cx : c * x₃ = 1 := by rw [hc]; exact inv_mul_cancel₀ px₃.ne'
  have fu₁ : (a - 3) * u₁ = u₂ + u₃ := by linear_combination -a * eu₁ + (3 * u₁ + u₂ + u₃) * ax
  have fu₂ : (b - 2) * u₂ = 4 * u₃ := by linear_combination -b * eu₂ + (2 * u₂ + 4 * u₃) * bx
  have fu₃ : (c - 1) * u₃ = 3 * u₁ := by linear_combination -c * eu₃ + (3 * u₁ + u₃) * cx
  have fv₁ : (a - 2) * v₁ = 6 * v₂ := by linear_combination -a * ev₁ + (2 * v₁ + 6 * v₂) * ax
  have fv₂ : (b - 5) * v₂ = 2 * v₃ := by linear_combination -b * ev₂ + (5 * v₂ + 2 * v₃) * bx
  have fv₃ : c * v₃ = v₁ := by linear_combination -c * ev₃ + v₁ * cx
  have g₁ : a - 1 = a * (101 * u₁ + 101 * v₁) := by linear_combination -a * s₁ + ax
  have g₂ : b - 1 = b * (101 * u₂ + 101 * v₂) := by linear_combination -b * s₂ + bx
  have g₃ : c - 1 = c * (101 * u₃ + 101 * v₃) := by linear_combination -c * s₃ + cx
  have hb5 : 5 < b := by
    have h1 : 0 < (b - 5) * v₂ := by rw [fv₂]; linarith
    linarith [(mul_pos_iff_of_pos_right pv₂).1 h1]
  have e1 : (a - 3) * (c - 1) * (b - 2) = 3 * (b + 2) := by
    refine mul_right_cancel₀ pu₃.ne' ?_
    linear_combination ((a - 3) * (b - 2)) * fu₃ + (3 * (b - 2)) * fu₁ + 3 * fu₂
  have e2 : (a - 2) * (b - 5) * c = 12 := by
    refine mul_right_cancel₀ pv₃.ne' ?_
    linear_combination ((a - 2) * (b - 5)) * fv₃ + (b - 5) * fv₁ + 6 * fv₂
  obtain ⟨h1, h2, h3, h4, h5⟩ := Coexistence.solve (S := 101 * v₁) (T := 101 * u₃) hb5 pc e1 e2
    (by linear_combination (101 * a) * fu₃ - 3 * g₁)
    (by linear_combination (101 * b * (b - 2)) * fv₁ - (6 * 101 * b) * fu₂ - (6 * (b - 2)) * g₂)
    (by linear_combination -101 * fv₃ - g₃)
  subst h1 h2 h3
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

theorem isCoexistence : threeCities.IsCoexistence coexistence where
  admissible i := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fin_cases i <;>
      norm_num [coexistence, State.x, State.u, State.v, State.p, State.q]
  u_ne_zero h := by
    have := congrFun h 0
    norm_num [coexistence, State.u] at this
  v_ne_zero h := by
    have := congrFun h 0
    norm_num [coexistence, State.v] at this
  stationary := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (funext fun i => ?_))) <;> fin_cases i <;>
      norm_num [Params.field, Params.du, Params.dv, Params.dp, Params.dq, threeCities, coexistence,
        State.x, State.u, State.v, State.p, State.q, Fin.sum_univ_three]

/-- **`coexistence` is the only equilibrium with both variants.** -/
theorem eq_coexistence {s : State (Fin 3)} (hs : threeCities.IsCoexistence s) :
    s = coexistence := by
  have hp : ∀ i, s.p i = 100 * s.u i := fun i => by
    have h : 1 * s.u i - 1 / 100 * s.p i = 0 :=
      congrFun (congrArg (fun a : State (Fin 3) => a.p) hs.stationary) i
    linarith
  have hq : ∀ i, s.q i = 100 * s.v i := fun i => by
    have h : 1 * s.v i - 1 / 100 * s.q i = 0 :=
      congrFun (congrArg (fun a : State (Fin 3) => a.q) hs.stationary) i
    linarith
  have hx : ∀ i, s.x i + 101 * s.u i + 101 * s.v i = 1 := fun i => by
    rw [State.x, hp, hq]; ring
  have hu : ∀ i, s.x i * ∑ j, threeCities.W i j * s.u j - 1 * s.u i = 0 := fun i =>
    congrFun (congrArg (fun a : State (Fin 3) => a.u) hs.stationary) i
  have hv : ∀ i, s.x i * ∑ j, threeCities.M i j * s.v j - 1 * s.v i = 0 := fun i =>
    congrFun (congrArg (fun a : State (Fin 3) => a.v) hs.stationary) i
  have hu₁ := hu 0
  have hu₂ := hu 1
  have hu₃ := hu 2
  have hv₁ := hv 0
  have hv₂ := hv 1
  have hv₃ := hv 2
  simp [threeCities, Fin.sum_univ_three] at hu₁ hu₂ hu₃ hv₁ hv₂ hv₃
  have ha := hs.admissible
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := coexistence_numbers (ha 0).1 (ha 1).1 (ha 2).1 (ha 0).2.1
    (ha 1).2.1 (ha 2).2.1 (ha 0).2.2.1 (ha 1).2.2.1 (ha 2).2.2.1
    (fun h => hs.u_ne_zero (funext fun i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]))
    (fun h => hs.v_ne_zero (funext fun i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]))
    (hx 0) (hx 1) (hx 2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · fin_cases i
    exacts [h1, h2, h3]
  · fin_cases i
    exacts [h4, h5, h6]
  · refine (hp i).trans ?_
    fin_cases i
    · change 100 * s.u 0 = 400 / 1212
      rw [h1]; norm_num
    · change 100 * s.u 1 = 600 / 1212
      rw [h2]; norm_num
    · change 100 * s.u 2 = 600 / 1212
      rw [h3]; norm_num
  · refine (hq i).trans ?_
    fin_cases i
    · change 100 * s.v 0 = 600 / 1212
      rw [h4]; norm_num
    · change 100 * s.v 1 = 400 / 1212
      rw [h5]; norm_num
    · change 100 * s.v 2 = 200 / 1212
      rw [h6]; norm_num

end SIRS.TwoVariants
