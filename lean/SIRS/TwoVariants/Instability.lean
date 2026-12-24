module

public import SIRS.TwoVariants.Coexistence
public import SIRS.TwoVariants.Dynamics
public import SIRS.ImmuneStages.ThreeStages

@[expose] public section

/-!
# Three cities: the equilibrium with both variants is not stable

The recovery rates and the rates of losing immunity are the same for both variants, so the fractions
`u`, `v` and `r = p + q` solve a system of nine equations. `quad` is a quadratic form in the nine
deviations from `coexistence`. Close to `coexistence` its derivative along solutions is at least
`quad / 500` (`growing_le`). So if it is positive at the start, it grows at least like `exp (t / 500)`
as long as the solution stays close, and there are such starts arbitrarily close to `coexistence`.
Hence `coexistence` is not stable (`not_stable`), by `not_stableIn_of_growth` of
`SIRS/ImmuneStages/ThreeStages.lean`.

The coefficients of `quad` were found numerically and rounded to integers. The proof only uses that
they satisfy the inequality `linear_part`.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

namespace Unstable

/-- A linear form in nine variables. -/
def lin (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ : ℝ) : ℝ :=
  c₁ * a₁ + c₂ * a₂ + c₃ * a₃ + c₄ * b₁ + c₅ * b₂ + c₆ * b₃ + c₇ * r₁ + c₈ * r₂ + c₉ * r₃

section Forms

/- Deviations of `u` (`a₁, a₂, a₃`), of `v` (`b₁, b₂, b₃`) and of `p + q` (`r₁, r₂, r₃`). -/
variable (a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ : ℝ)

/-- Row 1 of the matrix of `quad`. -/
def g₁ : ℝ :=
  lin 1284 1049 883 (-873) (-2228) (-1053) (-234) 485 (-310) a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- Row 2 of the matrix of `quad`. -/
def g₂ : ℝ :=
  lin 1049 876 693 (-692) (-1663) (-855) (-177) 409 (-298) a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- Row 3 of the matrix of `quad`. -/
def g₃ : ℝ :=
  lin 883 693 596 (-576) (-1474) (-690) (-157) 316 (-200) a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- Row 4 of the matrix of `quad`. -/
def g₄ : ℝ :=
  lin (-873) (-692) (-576) 518 1250 638 137 (-314) 218 a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- Row 5 of the matrix of `quad`. -/
def g₅ : ℝ :=
  lin (-2228) (-1663) (-1474) 1250 2965 1478 348 (-736) 483 a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- Row 6 of the matrix of `quad`. -/
def g₆ : ℝ :=
  lin (-1053) (-855) (-690) 638 1478 776 166 (-391) 283 a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- Row 7 of the matrix of `quad`. -/
def g₇ : ℝ :=
  lin (-234) (-177) (-157) 137 348 166 35 (-79) 49 a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- Row 8 of the matrix of `quad`. -/
def g₈ : ℝ :=
  lin 485 409 316 (-314) (-736) (-391) (-79) 188 (-145) a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- Row 9 of the matrix of `quad`. -/
def g₉ : ℝ :=
  lin (-310) (-298) (-200) 218 483 283 49 (-145) 118 a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

/-- The quadratic form. -/
def quad : ℝ :=
  a₁ * g₁ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ + a₂ * g₂ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ + a₃ * g₃ a₁ a₂ a₃ b₁
    b₂ b₃ r₁ r₂ r₃ + b₁ * g₄ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ + b₂ * g₅ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ +
    b₃ * g₆ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ + r₁ * g₇ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ + r₂ * g₈ a₁ a₂ a₃
    b₁ b₂ b₃ r₁ r₂ r₃ + r₃ * g₉ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃

end Forms

/-- The derivative of `quad` if the nine deviations have the derivatives `a₁'` to `r₃'`. -/
def quadDot (a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ a₁' a₂' a₃' b₁' b₂' b₃' r₁' r₂' r₃' : ℝ) : ℝ :=
  2 * (g₁ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ * a₁' + g₂ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ * a₂' + g₃ a₁ a₂ a₃ b₁ b₂
    b₃ r₁ r₂ r₃ * a₃' + g₄ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ * b₁' + g₅ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ *
    b₂' + g₆ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ * b₃' + g₇ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ * r₁' + g₈ a₁ a₂
    a₃ b₁ b₂ b₃ r₁ r₂ r₃ * r₂' + g₉ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ * r₃')

/-- **The linear part of the model**: a positive multiple of `quad` and of some squares remains. -/
theorem linear_part (a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ : ℝ) :
    1 / 500 * quad a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃
      + 1 / 10 ^ 8 * ((g₁ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) ^ 2 + (g₂ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) ^ 2
        + (g₃ a₁ a₂ a₃
        b₁ b₂ b₃ r₁ r₂ r₃) ^ 2 + (g₄ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) ^ 2 + (g₅ a₁ a₂ a₃ b₁ b₂
        b₃ r₁ r₂ r₃) ^ 2 + (g₆ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) ^ 2 + 2 * ((a₁ + b₁ + r₁) ^ 2 +
        (a₂ + b₂ + r₂) ^ 2 + (a₃ + b₃ + r₃) ^ 2))
      ≤ quadDot a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃
        (-105 / 202 * a₁ + 1 / 6 * a₂ + 1 / 6 * a₃ - 2 / 101 * b₁ - 2 / 101 * r₁)
        (-211 / 303 * a₂ + 2 / 3 * a₃ - 3 / 101 * b₂ - 3 / 101 * r₂)
        (a₁ - 413 / 606 * a₃ - 3 / 202 * b₃ - 3 / 202 * r₃)
        (-3 / 101 * a₁ - 211 / 303 * b₁ + b₂ - 3 / 101 * r₁)
        (-2 / 101 * a₂ - 113 / 606 * b₂ + 1 / 3 * b₃ - 2 / 101 * r₂)
        (-1 / 202 * a₃ + 1 / 3 * b₁ - 203 / 202 * b₃ - 1 / 202 * r₃)
        (a₁ + b₁ - 1 / 100 * r₁)
        (a₂ + b₂ - 1 / 100 * r₂)
        (a₃ + b₃ - 1 / 100 * r₃) := by
  simp only [quad, quadDot, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, lin]
  linear_combination 12287 / 1000 * sq_nonneg (a₁ + 141 / 1000 * a₂ + 167 / 1000 * a₃
    - 21 / 200 * b₁ - 167 / 500 * b₂ - 2 / 25 * b₃ - 9 / 100 * r₁ + 27 / 250 * r₂ - 1 / 25 * r₃)
    + 11379 / 1000 * sq_nonneg (a₂ + 9 / 125 * a₃ - 18 / 125 * b₁ - 253 / 1000 * b₂
      - 163 / 1000 * b₃ + 39 / 1000 * r₁ + 33 / 1000 * r₂ - 97 / 1000 * r₃)
    + 1388 / 125 * sq_nonneg (a₃ - 29 / 250 * b₁ - 139 / 1000 * b₂ - 51 / 500 * b₃
      - 7 / 500 * r₁ - 7 / 200 * r₂ - 13 / 500 * r₃)
    + 433 / 40 * sq_nonneg (b₁ + 201 / 1000 * b₂ + 17 / 125 * b₃ - 3 / 125 * r₁ - 1 / 20 * r₂
      + 17 / 1000 * r₃)
    + 12071 / 1000 * sq_nonneg (b₂ + 4 / 125 * b₃ + 77 / 1000 * r₁ - 31 / 500 * r₂ + 1 / 1000 * r₃)
    + 1222 / 125 * sq_nonneg (b₃ + 39 / 1000 * r₁ - 13 / 125 * r₂ + 29 / 1000 * r₃)
    + 47 / 500 * sq_nonneg (r₁ + 22 / 125 * r₂ + 839 / 1000 * r₃)
    + 301 / 1000 * sq_nonneg (r₂ - 69 / 125 * r₃)
    + 91 / 500 * sq_nonneg (r₃)
    + 31809181 / 15150000000 * sq_nonneg (a₁ - a₂)
    + 75903739 / 30300000000 * sq_nonneg (a₁ + a₃)
    + 23837687 / 5050000000 * sq_nonneg (a₁ + b₁)
    + 28541189 / 6060000000 * sq_nonneg (a₁ - b₂)
    + 736091 / 300000000 * sq_nonneg (a₁ - b₃)
    + 827601 / 10100000000 * sq_nonneg (a₁ + r₁)
    + 1981131 / 5050000000 * sq_nonneg (a₁ - r₂)
    + 16432421 / 10100000000 * sq_nonneg (a₁ - r₃)
    + 395637559 / 101000000000 * sq_nonneg (a₂ - a₃)
    + 263515919 / 60600000000 * sq_nonneg (a₂ + b₁)
    + 92424243 / 25250000000 * sq_nonneg (a₂ - b₂)
    + 51681881 / 30300000000 * sq_nonneg (a₂ - b₃)
    + 33083 / 15781250 * sq_nonneg (a₂ - r₁)
    + 308370223 / 75750000000 * sq_nonneg (a₂ + r₂)
    + 2529209 / 631250000 * sq_nonneg (a₂ - r₃)
    + 518328121 / 303000000000 * sq_nonneg (a₃ + b₁)
    + 24872701 / 7575000000 * sq_nonneg (a₃ - b₂)
    + 48849653 / 18937500000 * sq_nonneg (a₃ - b₃)
    + 71962519 / 18937500000 * sq_nonneg (a₃ + r₁)
    + 132853789 / 37875000000 * sq_nonneg (a₃ + r₂)
    + 6001479 / 25250000000 * sq_nonneg (a₃ + r₃)
    + 33697947 / 50500000000 * sq_nonneg (b₁ - b₂)
    + 67370887 / 50500000000 * sq_nonneg (b₁ + b₃)
    + 31068239 / 50500000000 * sq_nonneg (b₁ + r₁)
    + 228937369 / 50500000000 * sq_nonneg (b₁ + r₂)
    + 11394431 / 25250000000 * sq_nonneg (b₁ + r₃)
    + 134401303 / 101000000000 * sq_nonneg (b₂ - b₃)
    + 45041701 / 101000000000 * sq_nonneg (b₂ - r₁)
    + 167344037 / 60600000000 * sq_nonneg (b₂ + r₂)
    + 32818247 / 10100000000 * sq_nonneg (b₂ - r₃)
    + 114735383 / 101000000000 * sq_nonneg (b₃ - r₁)
    + 82254781 / 60600000000 * sq_nonneg (b₃ - r₂)
    + 376971971 / 101000000000 * sq_nonneg (b₃ + r₃)
    + 19462487 / 101000000000 * sq_nonneg (r₁ + r₂)
    + 20838081 / 50500000000 * sq_nonneg (r₁ - r₃)
    + 49666619 / 101000000000 * sq_nonneg (r₂ - r₃)
    + 990041779 / 30300000000 * sq_nonneg a₁
    + 7281369349 / 303000000000 * sq_nonneg a₂
    + 9156729383 / 303000000000 * sq_nonneg a₃
    + 9188548541 / 303000000000 * sq_nonneg b₁
    + 11078381929 / 303000000000 * sq_nonneg b₂
    + 11337475021 / 303000000000 * sq_nonneg b₃
    + 12564936089 / 303000000000 * sq_nonneg r₁
    + 662563137 / 20200000000 * sq_nonneg r₂
    + 3744067803 / 101000000000 * sq_nonneg r₃

/-- A product of three factors, one of them small. -/
theorem small_product {g x f m : ℝ} (h1 : -m ≤ f) (h2 : f ≤ m) :
    2 * (g * (x * f)) ≤ m * (g ^ 2 + x ^ 2) := by
  have h3 := mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (g + x))
  have h4 := mul_nonneg (by linarith : 0 ≤ m + f) (sq_nonneg (g - x))
  linarith

/-- **The whole model** close to the equilibrium: the quadratic terms are smaller than the
squares left over in `linear_part`. -/
theorem full_part {a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ : ℝ}
    (ha₁ : -(1 / 10 ^ 9) < a₁ ∧ a₁ < 1 / 10 ^ 9) (ha₂ : -(1 / 10 ^ 9) < a₂ ∧ a₂ < 1 / 10 ^ 9) (ha₃
    : -(1 / 10 ^ 9) < a₃ ∧ a₃ < 1 / 10 ^ 9) (hb₁ : -(1 / 10 ^ 9) < b₁ ∧ b₁ < 1 / 10 ^ 9) (hb₂
    : -(1 / 10 ^ 9) < b₂ ∧ b₂ < 1 / 10 ^ 9) (hb₃ : -(1 / 10 ^ 9) < b₃ ∧ b₃ < 1 / 10 ^ 9) :
    1 / 500 * quad a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ ≤ quadDot a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃
        (-105 / 202 * a₁ + 1 / 6 * a₂ + 1 / 6 * a₃ - 2 / 101 * b₁ - 2 / 101 * r₁
          - (a₁ + b₁ + r₁) * (3 * a₁ + a₂ + a₃))
        (-211 / 303 * a₂ + 2 / 3 * a₃ - 3 / 101 * b₂ - 3 / 101 * r₂
          - (a₂ + b₂ + r₂) * (2 * a₂ + 4 * a₃))
        (a₁ - 413 / 606 * a₃ - 3 / 202 * b₃ - 3 / 202 * r₃
          - (a₃ + b₃ + r₃) * (3 * a₁ + a₃))
        (-3 / 101 * a₁ - 211 / 303 * b₁ + b₂ - 3 / 101 * r₁
          - (a₁ + b₁ + r₁) * (2 * b₁ + 6 * b₂))
        (-2 / 101 * a₂ - 113 / 606 * b₂ + 1 / 3 * b₃ - 2 / 101 * r₂
          - (a₂ + b₂ + r₂) * (5 * b₂ + 2 * b₃))
        (-1 / 202 * a₃ + 1 / 3 * b₁ - 203 / 202 * b₃ - 1 / 202 * r₃
          - (a₃ + b₃ + r₃) * b₁)
        (a₁ + b₁ - 1 / 100 * r₁)
        (a₂ + b₂ - 1 / 100 * r₂)
        (a₃ + b₃ - 1 / 100 * r₃) := by
  have h := linear_part a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃
  have q₁ := small_product (g := g₁ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) (x := a₁ + b₁ + r₁)
    (f := 3 * a₁ + a₂ + a₃) (m := 1 / 10 ^ 8) (by linarith) (by linarith)
  have q₂ := small_product (g := g₂ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) (x := a₂ + b₂ + r₂)
    (f := 2 * a₂ + 4 * a₃) (m := 1 / 10 ^ 8) (by linarith) (by linarith)
  have q₃ := small_product (g := g₃ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) (x := a₃ + b₃ + r₃)
    (f := 3 * a₁ + a₃) (m := 1 / 10 ^ 8) (by linarith) (by linarith)
  have q₄ := small_product (g := g₄ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) (x := a₁ + b₁ + r₁)
    (f := 2 * b₁ + 6 * b₂) (m := 1 / 10 ^ 8) (by linarith) (by linarith)
  have q₅ := small_product (g := g₅ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) (x := a₂ + b₂ + r₂)
    (f := 5 * b₂ + 2 * b₃) (m := 1 / 10 ^ 8) (by linarith) (by linarith)
  have q₆ := small_product (g := g₆ a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃) (x := a₃ + b₃ + r₃)
    (f := b₁) (m := 1 / 10 ^ 8) (by linarith) (by linarith)
  unfold quadDot at h ⊢
  linear_combination h + q₁ + q₂ + q₃ + q₄ + q₅ + q₆

/-- `quad` as a function of the state. -/
noncomputable def growing (s : State (Fin 3)) : ℝ :=
  quad (s.u 0 - 4 / 1212) (s.u 1 - 6 / 1212) (s.u 2 - 6 / 1212) (s.v 0 - 6 / 1212)
    (s.v 1 - 4 / 1212)
    (s.v 2 - 2 / 1212) (s.p 0 + s.q 0 - 1000 / 1212) (s.p 1 + s.q 1 - 1000 / 1212) (s.p 2 +
    s.q 2 - 800 / 1212)

/-- The derivative of `growing` along the model. -/
noncomputable def growingDot (s : State (Fin 3)) : ℝ :=
  quadDot (s.u 0 - 4 / 1212) (s.u 1 - 6 / 1212) (s.u 2 - 6 / 1212) (s.v 0 - 6 / 1212)
    (s.v 1 - 4 / 1212)
    (s.v 2 - 2 / 1212) (s.p 0 + s.q 0 - 1000 / 1212) (s.p 1 + s.q 1 - 1000 / 1212) (s.p 2 +
    s.q 2 - 800 / 1212)
    (threeCities.du s 0) (threeCities.du s 1) (threeCities.du s 2) (threeCities.dv s 0)
    (threeCities.dv s 1) (threeCities.dv s 2) (threeCities.dp s 0 + threeCities.dq s 0)
    (threeCities.dp s 1 + threeCities.dq s 1) (threeCities.dp s 2 + threeCities.dq s 2)

/-- Near the equilibrium the function `growing` grows exponentially. -/
theorem growing_le {s : State (Fin 3)} (hs : dist s coexistence < 1 / 10 ^ 9) :
    1 / 500 * growing s ≤ growingDot s := by
  have hu : ∀ i, |s.u i - coexistence.u i| < 1 / 10 ^ 9 := fun i =>
    ((dist_le_pi_dist s.u coexistence.u i).trans (le_max_left _ _)).trans_lt hs
  have hv : ∀ i, |s.v i - coexistence.v i| < 1 / 10 ^ 9 := fun i =>
    ((dist_le_pi_dist s.v coexistence.v i).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hs
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = s.u 0 - 4 / 1212 := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = s.u 1 - 6 / 1212 := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a, a = s.u 2 - 6 / 1212 := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ a, a = s.v 0 - 6 / 1212 := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ a, a = s.v 1 - 4 / 1212 := ⟨_, rfl⟩
  obtain ⟨b₃, hb₃⟩ : ∃ a, a = s.v 2 - 2 / 1212 := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ a, a = s.p 0 + s.q 0 - 1000 / 1212 := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ a, a = s.p 1 + s.q 1 - 1000 / 1212 := ⟨_, rfl⟩
  obtain ⟨r₃, hr₃⟩ : ∃ a, a = s.p 2 + s.q 2 - 800 / 1212 := ⟨_, rfl⟩
  have ka₁ : |a₁| < 1 / 10 ^ 9 := by rw [ha₁]; exact hu 0
  have ka₂ : |a₂| < 1 / 10 ^ 9 := by rw [ha₂]; exact hu 1
  have ka₃ : |a₃| < 1 / 10 ^ 9 := by rw [ha₃]; exact hu 2
  have kb₁ : |b₁| < 1 / 10 ^ 9 := by rw [hb₁]; exact hv 0
  have kb₂ : |b₂| < 1 / 10 ^ 9 := by rw [hb₂]; exact hv 1
  have kb₃ : |b₃| < 1 / 10 ^ 9 := by rw [hb₃]; exact hv 2
  rw [abs_lt] at ka₁ ka₂ ka₃ kb₁ kb₂ kb₃
  have hsum : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ y : Fin 3 → ℝ, ∀ i,
      ∑ j, A i j * y j = A i 0 * y 0 + A i 1 * y 1 + A i 2 * y 2 := fun A y i =>
    Fin.sum_univ_three _
  have ea₁ : s.u 0 = a₁ + 4 / 1212 := by rw [ha₁]; ring
  have ea₂ : s.u 1 = a₂ + 6 / 1212 := by rw [ha₂]; ring
  have ea₃ : s.u 2 = a₃ + 6 / 1212 := by rw [ha₃]; ring
  have eb₁ : s.v 0 = b₁ + 6 / 1212 := by rw [hb₁]; ring
  have eb₂ : s.v 1 = b₂ + 4 / 1212 := by rw [hb₂]; ring
  have eb₃ : s.v 2 = b₃ + 2 / 1212 := by rw [hb₃]; ring
  have er₁ : s.p 0 + s.q 0 = r₁ + 1000 / 1212 := by rw [hr₁]; ring
  have er₂ : s.p 1 + s.q 1 = r₂ + 1000 / 1212 := by rw [hr₂]; ring
  have er₃ : s.p 2 + s.q 2 = r₃ + 800 / 1212 := by rw [hr₃]; ring
  have hx₁ : s.x 0 = 1 / 6 - (a₁ + b₁ + r₁) := by
    rw [State.x]; linarith
  have hx₂ : s.x 1 = 1 / 6 - (a₂ + b₂ + r₂) := by
    rw [State.x]; linarith
  have hx₃ : s.x 2 = 1 / 3 - (a₃ + b₃ + r₃) := by
    rw [State.x]; linarith
  have f₁ : threeCities.du s 0 = (-105 / 202 * a₁ + 1 / 6 * a₂ + 1 / 6 * a₃ - 2 / 101 * b₁
    - 2 / 101 * r₁)
      - (a₁ + b₁ + r₁) * (3 * a₁ + a₂ + a₃) := by
    have h : threeCities.du s 0 = s.x 0 * (3 * s.u 0 + 1 * s.u 1 + 1 * s.u 2)
        - 1 * s.u 0 := by
      rw [Params.du, hsum]; rfl
    rw [h, hx₁, ea₁, ea₂, ea₃]
    ring
  have f₂ : threeCities.du s 1 = (-211 / 303 * a₂ + 2 / 3 * a₃ - 3 / 101 * b₂ - 3 / 101 * r₂)
      - (a₂ + b₂ + r₂) * (2 * a₂ + 4 * a₃) := by
    have h : threeCities.du s 1 = s.x 1 * (0 * s.u 0 + 2 * s.u 1 + 4 * s.u 2)
        - 1 * s.u 1 := by
      rw [Params.du, hsum]; rfl
    rw [h, hx₂, ea₁, ea₂, ea₃]
    ring
  have f₃ : threeCities.du s 2 = (a₁ - 413 / 606 * a₃ - 3 / 202 * b₃ - 3 / 202 * r₃)
      - (a₃ + b₃ + r₃) * (3 * a₁ + a₃) := by
    have h : threeCities.du s 2 = s.x 2 * (3 * s.u 0 + 0 * s.u 1 + 1 * s.u 2)
        - 1 * s.u 2 := by
      rw [Params.du, hsum]; rfl
    rw [h, hx₃, ea₁, ea₂, ea₃]
    ring
  have f₄ : threeCities.dv s 0 = (-3 / 101 * a₁ - 211 / 303 * b₁ + b₂ - 3 / 101 * r₁)
      - (a₁ + b₁ + r₁) * (2 * b₁ + 6 * b₂) := by
    have h : threeCities.dv s 0 = s.x 0 * (2 * s.v 0 + 6 * s.v 1 + 0 * s.v 2)
        - 1 * s.v 0 := by
      rw [Params.dv, hsum]; rfl
    rw [h, hx₁, eb₁, eb₂, eb₃]
    ring
  have f₅ : threeCities.dv s 1 = (-2 / 101 * a₂ - 113 / 606 * b₂ + 1 / 3 * b₃ - 2 / 101 * r₂)
      - (a₂ + b₂ + r₂) * (5 * b₂ + 2 * b₃) := by
    have h : threeCities.dv s 1 = s.x 1 * (0 * s.v 0 + 5 * s.v 1 + 2 * s.v 2)
        - 1 * s.v 1 := by
      rw [Params.dv, hsum]; rfl
    rw [h, hx₂, eb₁, eb₂, eb₃]
    ring
  have f₆ : threeCities.dv s 2 = (-1 / 202 * a₃ + 1 / 3 * b₁ - 203 / 202 * b₃ - 1 / 202 * r₃)
      - (a₃ + b₃ + r₃) * b₁ := by
    have h : threeCities.dv s 2 = s.x 2 * (1 * s.v 0 + 0 * s.v 1 + 0 * s.v 2)
        - 1 * s.v 2 := by
      rw [Params.dv, hsum]; rfl
    rw [h, hx₃, eb₁, eb₂, eb₃]
    ring
  have f₇ : threeCities.dp s 0 + threeCities.dq s 0 = a₁ + b₁ - 1 / 100 * r₁ := by
    change 1 * s.u 0 - 1 / 100 * s.p 0 + (1 * s.v 0 - 1 / 100 * s.q 0) = _
    linarith
  have f₈ : threeCities.dp s 1 + threeCities.dq s 1 = a₂ + b₂ - 1 / 100 * r₂ := by
    change 1 * s.u 1 - 1 / 100 * s.p 1 + (1 * s.v 1 - 1 / 100 * s.q 1) = _
    linarith
  have f₉ : threeCities.dp s 2 + threeCities.dq s 2 = a₃ + b₃ - 1 / 100 * r₃ := by
    change 1 * s.u 2 - 1 / 100 * s.p 2 + (1 * s.v 2 - 1 / 100 * s.q 2) = _
    linarith
  rw [growing, growingDot, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, ← ha₁, ← ha₂, ← ha₃, ← hb₁, ← hb₂,
    ← hb₃, ← hr₁, ← hr₂, ← hr₃]
  exact full_part ka₁ ka₂ ka₃ kb₁ kb₂ kb₃

/-- The derivative of a linear form. -/
theorem hasDerivWithinAt_lin (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ℝ → ℝ}
    {f₁' f₂' f₃' f₄' f₅' f₆' f₇' f₈' f₉' : ℝ} {S : Set ℝ} {t : ℝ}
    (h₁ : HasDerivWithinAt f₁ f₁' S t) (h₂ : HasDerivWithinAt f₂ f₂' S t)
    (h₃ : HasDerivWithinAt f₃ f₃' S t) (h₄ : HasDerivWithinAt f₄ f₄' S t)
    (h₅ : HasDerivWithinAt f₅ f₅' S t) (h₆ : HasDerivWithinAt f₆ f₆' S t)
    (h₇ : HasDerivWithinAt f₇ f₇' S t) (h₈ : HasDerivWithinAt f₈ f₈' S t)
    (h₉ : HasDerivWithinAt f₉ f₉' S t) :
    HasDerivWithinAt (fun τ => lin c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ (f₁ τ) (f₂ τ) (f₃ τ) (f₄ τ) (f₅ τ)
      (f₆ τ) (f₇ τ) (f₈ τ) (f₉ τ))
      (lin c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ f₁' f₂' f₃' f₄' f₅' f₆' f₇' f₈' f₉') S t :=
  (((((((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)).add
    (h₄.const_mul c₄)).add (h₅.const_mul c₅)).add (h₆.const_mul c₆)).add
    (h₇.const_mul c₇)).add (h₈.const_mul c₈) |>.add (h₉.const_mul c₉)

theorem hasDerivWithinAt_growing {z : ℝ → State (Fin 3)} (hz : Solves threeCities.field z) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun τ => growing (z τ)) (growingDot (z t)) (Ici 0) t := by
  have h := hz t ht
  have h₁ : HasDerivWithinAt (fun τ => (z τ).u 0 - 4 / 1212)
      (threeCities.du (z t) 0) (Ici 0) t :=
    (State.hasDerivWithinAt_u h 0).sub_const _
  have h₂ : HasDerivWithinAt (fun τ => (z τ).u 1 - 6 / 1212)
      (threeCities.du (z t) 1) (Ici 0) t :=
    (State.hasDerivWithinAt_u h 1).sub_const _
  have h₃ : HasDerivWithinAt (fun τ => (z τ).u 2 - 6 / 1212)
      (threeCities.du (z t) 2) (Ici 0) t :=
    (State.hasDerivWithinAt_u h 2).sub_const _
  have h₄ : HasDerivWithinAt (fun τ => (z τ).v 0 - 6 / 1212)
      (threeCities.dv (z t) 0) (Ici 0) t :=
    (State.hasDerivWithinAt_v h 0).sub_const _
  have h₅ : HasDerivWithinAt (fun τ => (z τ).v 1 - 4 / 1212)
      (threeCities.dv (z t) 1) (Ici 0) t :=
    (State.hasDerivWithinAt_v h 1).sub_const _
  have h₆ : HasDerivWithinAt (fun τ => (z τ).v 2 - 2 / 1212)
      (threeCities.dv (z t) 2) (Ici 0) t :=
    (State.hasDerivWithinAt_v h 2).sub_const _
  have h₇ : HasDerivWithinAt (fun τ => (z τ).p 0 + (z τ).q 0 - 1000 / 1212)
      (threeCities.dp (z t) 0 + threeCities.dq (z t) 0) (Ici 0) t :=
    ((State.hasDerivWithinAt_p h 0).add (State.hasDerivWithinAt_q h 0)).sub_const _
  have h₈ : HasDerivWithinAt (fun τ => (z τ).p 1 + (z τ).q 1 - 1000 / 1212)
      (threeCities.dp (z t) 1 + threeCities.dq (z t) 1) (Ici 0) t :=
    ((State.hasDerivWithinAt_p h 1).add (State.hasDerivWithinAt_q h 1)).sub_const _
  have h₉ : HasDerivWithinAt (fun τ => (z τ).p 2 + (z τ).q 2 - 800 / 1212)
      (threeCities.dp (z t) 2 + threeCities.dq (z t) 2) (Ici 0) t :=
    ((State.hasDerivWithinAt_p h 2).add (State.hasDerivWithinAt_q h 2)).sub_const _
  have k₁ := hasDerivWithinAt_lin 1284 1049 883 (-873) (-2228) (-1053) (-234) 485 (-310)
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have k₂ := hasDerivWithinAt_lin 1049 876 693 (-692) (-1663) (-855) (-177) 409 (-298)
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have k₃ := hasDerivWithinAt_lin 883 693 596 (-576) (-1474) (-690) (-157) 316 (-200)
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have k₄ := hasDerivWithinAt_lin (-873) (-692) (-576) 518 1250 638 137 (-314) 218
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have k₅ := hasDerivWithinAt_lin (-2228) (-1663) (-1474) 1250 2965 1478 348 (-736) 483
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have k₆ := hasDerivWithinAt_lin (-1053) (-855) (-690) 638 1478 776 166 (-391) 283
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have k₇ := hasDerivWithinAt_lin (-234) (-177) (-157) 137 348 166 35 (-79) 49
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have k₈ := hasDerivWithinAt_lin 485 409 316 (-314) (-736) (-391) (-79) 188 (-145)
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have k₉ := hasDerivWithinAt_lin (-310) (-298) (-200) 218 483 283 49 (-145) 118
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  refine (((((((((h₁.mul k₁).add (h₂.mul k₂)).add (h₃.mul k₃)).add (h₄.mul k₄)).add (h₅.mul k₅)).add
    (h₆.mul k₆)).add (h₇.mul k₇)).add (h₈.mul k₈)).add (h₉.mul k₉)).congr_deriv ?_
  simp only [growingDot, quadDot, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, lin]
  ring

theorem continuous_growing : Continuous growing := by
  unfold growing quad g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ lin State.u State.v State.p State.q
  fun_prop

end Unstable

/-- The rates of the example are admissible. -/
theorem threeCities_nonneg : threeCities.Nonneg where
  W_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [threeCities]
  M_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [threeCities]
  γ₁_pos i := by norm_num [threeCities]
  γ₂_pos i := by norm_num [threeCities]
  δ₁_pos i := by norm_num [threeCities]
  δ₂_pos i := by norm_num [threeCities]

open Unstable in
/-- **The equilibrium with both variants is not stable.** -/
theorem not_stable : ¬ StableIn threeCities.field (admissible (Fin 3)) coexistence := by
  refine ImmuneStages.not_stableIn_of_growth (L := growing) (D := growingDot) (r := 1 / 10 ^ 9)
    (k := 1 / 500) (by norm_num) (by norm_num) continuous_growing
    (fun z hz t ht => hasDerivWithinAt_growing hz ht) (fun s hs => growing_le hs) fun η hη => ?_
  -- slightly more people in city `1` are immune after variant 1
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη (by norm_num : (0 : ℝ) < 1 / 10))
  have hr1 := hr.trans_le (min_le_left _ _)
  have hr2 := hr.trans_le (min_le_right _ _)
  let s : State (Fin 3) := (coexistence.u, coexistence.v,
    ![400 / 1212, 600 / 1212 + r, 600 / 1212], coexistence.q)
  have hs : s ∈ admissible (Fin 3) := by
    intro i
    refine ⟨?_, (isCoexistence.admissible i).2.1, (isCoexistence.admissible i).2.2.1, ?_,
      (isCoexistence.admissible i).2.2.2.2⟩
    · fin_cases i
      · change (0 : ℝ) ≤ 1 - 4 / 1212 - 6 / 1212 - 400 / 1212 - 600 / 1212
        norm_num
      · change 0 ≤ 1 - 6 / 1212 - 4 / 1212 - (600 / 1212 + r) - 400 / 1212
        linarith
      · change (0 : ℝ) ≤ 1 - 6 / 1212 - 2 / 1212 - 600 / 1212 - 200 / 1212
        norm_num
    · fin_cases i
      · change (0 : ℝ) ≤ 400 / 1212
        norm_num
      · change 0 ≤ 600 / 1212 + r
        linarith
      · change (0 : ℝ) ≤ 600 / 1212
        norm_num
  obtain ⟨z, hz0, hz, -⟩ := exists_unique_solution threeCities_nonneg hs
  refine ⟨z, hz, hz0 ▸ hs, ?_, ?_⟩
  · rw [hz0]
    have h1 : dist s.p coexistence.p < η := (dist_pi_lt_iff hη).2 fun i => by
      fin_cases i
      · change |(400 / 1212 : ℝ) - 400 / 1212| < η
        simpa using hη
      · change |600 / 1212 + r - 600 / 1212| < η
        rw [add_sub_cancel_left, abs_of_pos hr0]
        exact hr1
      · change |(600 / 1212 : ℝ) - 600 / 1212| < η
        simpa using hη
    refine max_lt ?_ (max_lt ?_ (max_lt h1 ?_))
    · exact (dist_self coexistence.u).trans_lt hη
    · exact (dist_self coexistence.v).trans_lt hη
    · exact (dist_self coexistence.q).trans_lt hη
  · rw [hz0]
    have h : growing s = 188 * r ^ 2 := by
      change quad (4 / 1212 - 4 / 1212) (6 / 1212 - 6 / 1212) (6 / 1212 - 6 / 1212)
        (6 / 1212 - 6 / 1212) (4 / 1212 - 4 / 1212) (2 / 1212 - 2 / 1212)
        (400 / 1212 + 600 / 1212 - 1000 / 1212) (600 / 1212 + r + 400 / 1212 - 1000 / 1212)
        (600 / 1212 + 200 / 1212 - 800 / 1212) = _
      simp only [quad, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, lin]
      ring
    rw [h]
    positivity

end SIRS.TwoVariants
