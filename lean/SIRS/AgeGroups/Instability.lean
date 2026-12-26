module

public import SIRS.AgeGroups.Dynamics
public import SIRS.AgeGroups.Examples
public import SIRS.ImmuneStages.ThreeStages

@[expose] public section

/-!
# Three age groups: the equilibrium is not stable

`quad` is a quadratic form in the six differences between two states: `x₀, x₁, x₂` for the susceptible and
`y₀, y₁, y₂` for the infective. Along two solutions close to `middle` its derivative is at least `quad / 5`
(`growing_le`). The model is quadratic, so the difference of two solutions satisfies a linear equation whose
coefficients depend on the midpoint of the two (`field_sub`). With `middle` as one of the two solutions this
shows that `middle` is not stable (`not_stable`).

The coefficients of `quad` were found numerically and rounded to integers. The proof only uses that they satisfy
the inequality `linear_part`.
-/

open Set Filter Topology

namespace SIRS.AgeGroups

namespace Unstable

/-- A linear form in six variables. -/
def lin (c₁ c₂ c₃ c₄ c₅ c₆ x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) : ℝ :=
  c₁ * x₀ + c₂ * x₁ + c₃ * x₂ + c₄ * y₀ + c₅ * y₁ + c₆ * y₂

section Forms

variable (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ)

/-- Row 1 of the matrix of `quad`. -/
def g₁ : ℝ :=
  lin 23 767 2457 (-1196) (-1149) (-10510) x₀ x₁ x₂ y₀ y₁ y₂

/-- Row 2 of the matrix of `quad`. -/
def g₂ : ℝ :=
  lin 767 1496 5461 (-5959) (-5739) (-50365) x₀ x₁ x₂ y₀ y₁ y₂

/-- Row 3 of the matrix of `quad`. -/
def g₃ : ℝ :=
  lin 2457 5461 18937 16446 15902 132059 x₀ x₁ x₂ y₀ y₁ y₂

/-- Row 4 of the matrix of `quad`. -/
def g₄ : ℝ :=
  lin (-1196) (-5959) 16446 935044 902908 7754536 x₀ x₁ x₂ y₀ y₁ y₂

/-- Row 5 of the matrix of `quad`. -/
def g₅ : ℝ :=
  lin (-1149) (-5739) 15902 902908 870140 7480186 x₀ x₁ x₂ y₀ y₁ y₂

/-- Row 6 of the matrix of `quad`. -/
def g₆ : ℝ :=
  lin (-10510) (-50365) 132059 7754536 7480186 64246858 x₀ x₁ x₂ y₀ y₁ y₂

/-- The quadratic form. -/
def quad : ℝ :=
  x₀ * g₁ x₀ x₁ x₂ y₀ y₁ y₂ + x₁ * g₂ x₀ x₁ x₂ y₀ y₁ y₂ + x₂ * g₃ x₀ x₁ x₂ y₀ y₁ y₂ + y₀ * g₄ x₀ x₁ x₂ y₀ y₁ y₂
    + y₁ * g₅ x₀ x₁ x₂ y₀ y₁ y₂ + y₂ * g₆ x₀ x₁ x₂ y₀ y₁ y₂

/-- The change of the infection rate in group `0` if the infective change by `y₀, y₁, y₂`. -/
noncomputable def con₀ : ℝ := 100 * y₀ + 95 * y₁ + 17704877500 / 22929371 * y₂

/-- The change of the infection rate in group `1` if the infective change by `y₀, y₁, y₂`. -/
noncomputable def con₁ : ℝ := 2000 / 19 * y₀ + 100 * y₁ + 52781450000 / 22929371 * y₂

/-- The change of the infection rate in group `2` if the infective change by `y₀, y₁, y₂`. -/
noncomputable def con₂ : ℝ := 40000 / 361 * y₀ + 2000 / 19 * y₁ + 315004000000 / 435658049 * y₂

end Forms

/-- The derivative of `quad` if the six differences have the derivatives `x₀'` to `y₂'`. -/
def quadDot (x₀ x₁ x₂ y₀ y₁ y₂ x₀' x₁' x₂' y₀' y₁' y₂' : ℝ) : ℝ :=
  2 * (g₁ x₀ x₁ x₂ y₀ y₁ y₂ * x₀' + g₂ x₀ x₁ x₂ y₀ y₁ y₂ * x₁' + g₃ x₀ x₁ x₂ y₀ y₁ y₂ * x₂' + g₄ x₀ x₁ x₂ y₀ y₁
    y₂ * y₀' + g₅ x₀ x₁ x₂ y₀ y₁ y₂ * y₁' + g₆ x₀ x₁ x₂ y₀ y₁ y₂ * y₂')

/-- **The linear part of the model**: a positive multiple of `quad` and of some squares remains. -/
theorem linear_part (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) :
    1 / 5 * quad x₀ x₁ x₂ y₀ y₁ y₂ + 1 / 10 ^ 11 * ((g₄ x₀ x₁ x₂ y₀ y₁ y₂ - g₁ x₀ x₁ x₂ y₀ y₁ y₂) ^ 2 + (g₅ x₀
      x₁ x₂ y₀ y₁ y₂ - g₂ x₀ x₁ x₂ y₀ y₁ y₂) ^ 2 + (g₆ x₀ x₁ x₂ y₀ y₁ y₂ - g₃ x₀ x₁ x₂ y₀ y₁ y₂) ^ 2 + (x₀ ^ 2
      + x₁ ^ 2 + x₂ ^ 2 + y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2))
      ≤ quadDot x₀ x₁ x₂ y₀ y₁ y₂
      ((-5 / 4) * x₀ + (-76) * y₀ + (-361 / 5) * y₁ + (-708195100 / 1206809) * y₂)
      (1 * x₀ + (-3 / 2) * x₁ + (-160 / 3) * y₀ + (-152 / 3) * y₁ + (-4222516000 / 3620427) * y₂)
      (1 * x₁ + (-5 / 4) * x₂ + (-2560 / 57) * y₀ + (-128 / 3) * y₁ + (-20160256000 / 68788113) * y₂)
      (15 / 76 * x₀ + (-424) * y₀ + 361 / 5 * y₁ + 708195100 / 1206809 * y₂)
      (17 / 38 * x₁ + 163 / 3 * y₀ + (-1348 / 3) * y₁ + 4222516000 / 3620427 * y₂)
      (15 / 76 * x₂ + 2560 / 57 * y₀ + 131 / 3 * y₁ + (-14233800500 / 68788113) * y₂) := by
  simp only [quad, quadDot, g₁, g₂, g₃, g₄, g₅, g₆, lin]
  linear_combination 93956704269 / 475000000000 * sq_nonneg (1 * x₀ + x₁)
    + 2481425700101 / 1900000000000 * sq_nonneg (1 * x₀ - x₂)
    + 93538159355283 / 95000000000 * sq_nonneg (1 / 30 * x₀ - y₀)
    + 51123981311373 / 7600000000 * sq_nonneg (1 / 30 * x₀ - y₁)
    + 411627788155989296799 / 229293710000000000 * sq_nonneg (1 / 30 * x₀ + y₂)
    + 1343210808999 / 1900000000000 * sq_nonneg (1 * x₁ + x₂)
    + 9433320533059 / 7600000000 * sq_nonneg (1 / 30 * x₁ - y₀)
    + 165970228939733 / 190000000000 * sq_nonneg (1 / 30 * x₁ - y₁)
    + 31170320258431657723 / 45858742000000000 * sq_nonneg (1 / 30 * x₁ + y₂)
    + 747827718754841 / 190000000000 * sq_nonneg (1 / 30 * x₂ + y₀)
    + 1498924996099 / 500000000 * sq_nonneg (1 / 30 * x₂ - y₁)
    + 4514995234710805291819 / 229293710000000000 * sq_nonneg (1 / 30 * x₂ - y₂)
    + 1748221073672981 / 5700000000000 * sq_nonneg (1 * y₀ - y₁)
    + 35846469252121217699371 / 6878811300000000000 * sq_nonneg (1 * y₀ - y₂)
    + 39125469712437664310971 / 6878811300000000000 * sq_nonneg (1 * y₁ - y₂)
    + 11323970719854824928349 / 11464685500000000000 * sq_nonneg x₀
    + 205510695005780753460943 / 206364339000000000000 * sq_nonneg x₁
    + 33256496781220832358217 / 34394056500000000000 * sq_nonneg x₂
    + 610388194704154821745579 / 687881130000000000 * sq_nonneg y₀
    + 2024623072164178589938843 / 2292937100000000000 * sq_nonneg y₁
    + 1885511105232823903686407 / 2292937100000000000 * sq_nonneg y₂

/-- A product of three factors, one of them small. -/
theorem small_product {h x f m : ℝ} (hf : |f| ≤ m) : -(m * (h ^ 2 + x ^ 2)) ≤ 2 * (h * (f * x)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hf
  have h3 := mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (h - x))
  have h4 := mul_nonneg (by linarith : 0 ≤ m + f) (sq_nonneg (h + x))
  linarith

/-- **The whole model**: `X₀` to `Y₂` are the small deviations of the midpoint from the equilibrium. -/
theorem full_part (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) {X₀ X₁ X₂ Y₀ Y₁ Y₂ : ℝ}
    (hX₀ : |X₀| ≤ 1 / 10 ^ 15) (hX₁ : |X₁| ≤ 1 / 10 ^ 15) (hX₂ : |X₂| ≤ 1 / 10 ^ 15)
    (hY₀ : |Y₀| ≤ 1 / 10 ^ 15) (hY₁ : |Y₁| ≤ 1 / 10 ^ 15) (hY₂ : |Y₂| ≤ 1 / 10 ^ 15) :
    1 / 5 * quad x₀ x₁ x₂ y₀ y₁ y₂ ≤ quadDot x₀ x₁ x₂ y₀ y₁ y₂
      ((-5 / 4) * x₀ + (-76) * y₀ + (-361 / 5) * y₁ + (-708195100 / 1206809) * y₂ - (con₀ y₀ y₁ y₂ * X₀ + con₀
        Y₀ Y₁ Y₂ * x₀))
      (1 * x₀ + (-3 / 2) * x₁ + (-160 / 3) * y₀ + (-152 / 3) * y₁ + (-4222516000 / 3620427) * y₂ - (con₁ y₀ y₁
        y₂ * X₁ + con₁ Y₀ Y₁ Y₂ * x₁))
      (1 * x₁ + (-5 / 4) * x₂ + (-2560 / 57) * y₀ + (-128 / 3) * y₁ + (-20160256000 / 68788113) * y₂ - (con₂ y₀
        y₁ y₂ * X₂ + con₂ Y₀ Y₁ Y₂ * x₂))
      (15 / 76 * x₀ + (-424) * y₀ + 361 / 5 * y₁ + 708195100 / 1206809 * y₂ + (con₀ y₀ y₁ y₂ * X₀ + con₀ Y₀ Y₁
        Y₂ * x₀))
      (17 / 38 * x₁ + 163 / 3 * y₀ + (-1348 / 3) * y₁ + 4222516000 / 3620427 * y₂ + (con₁ y₀ y₁ y₂ * X₁ + con₁
        Y₀ Y₁ Y₂ * x₁))
      (15 / 76 * x₂ + 2560 / 57 * y₀ + 131 / 3 * y₁ + (-14233800500 / 68788113) * y₂ + (con₂ y₀ y₁ y₂ * X₂ +
        con₂ Y₀ Y₁ Y₂ * x₂)) := by
  have h := linear_part x₀ x₁ x₂ y₀ y₁ y₂
  have f₀ : |con₀ Y₀ Y₁ Y₂| ≤ 968 / 10 ^ 15 := by
    rw [abs_le] at hY₀ hY₁ hY₂ ⊢
    unfold con₀
    constructor <;> 
    linarith [hY₀.1, hY₀.2, hY₁.1, hY₁.2, hY₂.1, hY₂.2]
  have q₀ := small_product (h := g₄ x₀ x₁ x₂ y₀ y₁ y₂ - g₁ x₀ x₁ x₂ y₀ y₁ y₂) (x := x₀) f₀
  have q₀₀ := small_product (h := g₄ x₀ x₁ x₂ y₀ y₁ y₂ - g₁ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₀) hX₀
  have q₀₁ := small_product (h := g₄ x₀ x₁ x₂ y₀ y₁ y₂ - g₁ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₁) hX₀
  have q₀₂ := small_product (h := g₄ x₀ x₁ x₂ y₀ y₁ y₂ - g₁ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₂) hX₀
  have f₁ : |con₁ Y₀ Y₁ Y₂| ≤ 2508 / 10 ^ 15 := by
    rw [abs_le] at hY₀ hY₁ hY₂ ⊢
    unfold con₁
    constructor <;> 
    linarith [hY₀.1, hY₀.2, hY₁.1, hY₁.2, hY₂.1, hY₂.2]
  have q₁ := small_product (h := g₅ x₀ x₁ x₂ y₀ y₁ y₂ - g₂ x₀ x₁ x₂ y₀ y₁ y₂) (x := x₁) f₁
  have q₁₀ := small_product (h := g₅ x₀ x₁ x₂ y₀ y₁ y₂ - g₂ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₀) hX₁
  have q₁₁ := small_product (h := g₅ x₀ x₁ x₂ y₀ y₁ y₂ - g₂ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₁) hX₁
  have q₁₂ := small_product (h := g₅ x₀ x₁ x₂ y₀ y₁ y₂ - g₂ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₂) hX₁
  have f₂ : |con₂ Y₀ Y₁ Y₂| ≤ 941 / 10 ^ 15 := by
    rw [abs_le] at hY₀ hY₁ hY₂ ⊢
    unfold con₂
    constructor <;> 
    linarith [hY₀.1, hY₀.2, hY₁.1, hY₁.2, hY₂.1, hY₂.2]
  have q₂ := small_product (h := g₆ x₀ x₁ x₂ y₀ y₁ y₂ - g₃ x₀ x₁ x₂ y₀ y₁ y₂) (x := x₂) f₂
  have q₂₀ := small_product (h := g₆ x₀ x₁ x₂ y₀ y₁ y₂ - g₃ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₀) hX₂
  have q₂₁ := small_product (h := g₆ x₀ x₁ x₂ y₀ y₁ y₂ - g₃ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₁) hX₂
  have q₂₂ := small_product (h := g₆ x₀ x₁ x₂ y₀ y₁ y₂ - g₃ x₀ x₁ x₂ y₀ y₁ y₂) (x := y₂) hX₂
  unfold quadDot at h ⊢
  unfold con₀ con₁ con₂
  unfold con₀ at q₀
  unfold con₁ at q₁
  unfold con₂ at q₂
  linear_combination h + q₀
    + 100 * q₀₀
    + 95 * q₀₁
    + 17704877500 / 22929371 * q₀₂
    + q₁
    + 2000 / 19 * q₁₀
    + 100 * q₁₁
    + 52781450000 / 22929371 * q₁₂
    + q₂
    + 40000 / 361 * q₂₀
    + 2000 / 19 * q₂₁
    + 315004000000 / 435658049 * q₂₂
    + 184921974027 / 22929371000000000000000 * sq_nonneg (g₄ x₀ x₁ x₂ y₀ y₁ y₂ - g₁ x₀ x₁ x₂ y₀ y₁ y₂)
    + 1785919413 / 358271421875000000000 * sq_nonneg (g₅ x₀ x₁ x₂ y₀ y₁ y₂ - g₂ x₀ x₁ x₂ y₀ y₁ y₂)
    + 3537491163891 / 435658049000000000000000 * sq_nonneg (g₆ x₀ x₁ x₂ y₀ y₁ y₂ - g₃ x₀ x₁ x₂ y₀ y₁ y₂)
    + 1129 / 125000000000000 * sq_nonneg x₀
    + 1873 / 250000000000000 * sq_nonneg x₁
    + 9059 / 1000000000000000 * sq_nonneg x₂
    + 34959 / 3610000000000000 * sq_nonneg y₀
    + 36859 / 3800000000000000 * sq_nonneg y₁
    + 1080934507 / 174263219600000000000 * sq_nonneg y₂

/-- `quad` as a function of the difference of two states. -/
def growing (d : State 3) : ℝ := quad (d.1 0) (d.1 1) (d.1 2) (d.2 0) (d.2 1) (d.2 2)

/-- The derivative of `growing` at `d` if the difference `d` has the derivative `d'`. -/
def growingDot (d d' : State 3) : ℝ :=
  quadDot (d.1 0) (d.1 1) (d.1 2) (d.2 0) (d.2 1) (d.2 2) (d'.1 0) (d'.1 1) (d'.1 2) (d'.2 0) (d'.2 1) (d'.2 2)

/-- The difference of the model at two states. -/
theorem field_sub (s s' : State 3) :
    (threeGroups.field s - threeGroups.field s').1 0 = (-5 / 4) * (s.1 0 - s'.1 0) + (-76) * (s.2 0 - s'.2 0) +
      (-361 / 5) * (s.2 1 - s'.2 1) + (-708195100 / 1206809) * (s.2 2 - s'.2 2) - (con₀ (s.2 0 - s'.2 0) (s.2 1
      - s'.2 1) (s.2 2 - s'.2 2) * ((s.1 0 + s'.1 0) / 2 - middle.1 0) + con₀ ((s.2 0 + s'.2 0) / 2 - middle.2
      0) ((s.2 1 + s'.2 1) / 2 - middle.2 1) ((s.2 2 + s'.2 2) / 2 - middle.2 2) * (s.1 0 - s'.1 0)) ∧
    (threeGroups.field s - threeGroups.field s').1 1 = 1 * (s.1 0 - s'.1 0) + (-3 / 2) * (s.1 1 - s'.1 1) +
      (-160 / 3) * (s.2 0 - s'.2 0) + (-152 / 3) * (s.2 1 - s'.2 1) + (-4222516000 / 3620427) * (s.2 2 - s'.2
      2) - (con₁ (s.2 0 - s'.2 0) (s.2 1 - s'.2 1) (s.2 2 - s'.2 2) * ((s.1 1 + s'.1 1) / 2 - middle.1 1) +
      con₁ ((s.2 0 + s'.2 0) / 2 - middle.2 0) ((s.2 1 + s'.2 1) / 2 - middle.2 1) ((s.2 2 + s'.2 2) / 2 -
      middle.2 2) * (s.1 1 - s'.1 1)) ∧
    (threeGroups.field s - threeGroups.field s').1 2 = 1 * (s.1 1 - s'.1 1) + (-5 / 4) * (s.1 2 - s'.1 2) +
      (-2560 / 57) * (s.2 0 - s'.2 0) + (-128 / 3) * (s.2 1 - s'.2 1) + (-20160256000 / 68788113) * (s.2 2 -
      s'.2 2) - (con₂ (s.2 0 - s'.2 0) (s.2 1 - s'.2 1) (s.2 2 - s'.2 2) * ((s.1 2 + s'.1 2) / 2 - middle.1 2)
      + con₂ ((s.2 0 + s'.2 0) / 2 - middle.2 0) ((s.2 1 + s'.2 1) / 2 - middle.2 1) ((s.2 2 + s'.2 2) / 2 -
      middle.2 2) * (s.1 2 - s'.1 2)) ∧
    (threeGroups.field s - threeGroups.field s').2 0 = 15 / 76 * (s.1 0 - s'.1 0) + (-424) * (s.2 0 - s'.2 0) +
      361 / 5 * (s.2 1 - s'.2 1) + 708195100 / 1206809 * (s.2 2 - s'.2 2) + (con₀ (s.2 0 - s'.2 0) (s.2 1 -
      s'.2 1) (s.2 2 - s'.2 2) * ((s.1 0 + s'.1 0) / 2 - middle.1 0) + con₀ ((s.2 0 + s'.2 0) / 2 - middle.2 0)
      ((s.2 1 + s'.2 1) / 2 - middle.2 1) ((s.2 2 + s'.2 2) / 2 - middle.2 2) * (s.1 0 - s'.1 0)) ∧
    (threeGroups.field s - threeGroups.field s').2 1 = 17 / 38 * (s.1 1 - s'.1 1) + 163 / 3 * (s.2 0 - s'.2 0)
      + (-1348 / 3) * (s.2 1 - s'.2 1) + 4222516000 / 3620427 * (s.2 2 - s'.2 2) + (con₁ (s.2 0 - s'.2 0) (s.2
      1 - s'.2 1) (s.2 2 - s'.2 2) * ((s.1 1 + s'.1 1) / 2 - middle.1 1) + con₁ ((s.2 0 + s'.2 0) / 2 -
      middle.2 0) ((s.2 1 + s'.2 1) / 2 - middle.2 1) ((s.2 2 + s'.2 2) / 2 - middle.2 2) * (s.1 1 - s'.1 1)) ∧
    (threeGroups.field s - threeGroups.field s').2 2 = 15 / 76 * (s.1 2 - s'.1 2) + 2560 / 57 * (s.2 0 - s'.2
      0) + 131 / 3 * (s.2 1 - s'.2 1) + (-14233800500 / 68788113) * (s.2 2 - s'.2 2) + (con₂ (s.2 0 - s'.2 0)
      (s.2 1 - s'.2 1) (s.2 2 - s'.2 2) * ((s.1 2 + s'.1 2) / 2 - middle.1 2) + con₂ ((s.2 0 + s'.2 0) / 2 -
      middle.2 0) ((s.2 1 + s'.2 1) / 2 - middle.2 1) ((s.2 2 + s'.2 2) / 2 - middle.2 2) * (s.1 2 - s'.1 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Params.field, Params.force, Fin.sum_univ_three,
      con₀, con₁, con₂]
    norm_num [threeGroups, middle, before, Params.births, Fin.sum_univ_succ]
    ring

/-- Two states close to `middle`: the function `growing` of their difference grows. -/
theorem growing_le {s s' : State 3} (h : dist s middle ≤ 1 / 10 ^ 15) (h' : dist s' middle ≤ 1 / 10 ^ 15) :
    1 / 5 * growing (s - s') ≤ growingDot (s - s') (threeGroups.field s - threeGroups.field s') := by
  have key : ∀ a b m : ℝ, |a - m| ≤ 1 / 10 ^ 15 → |b - m| ≤ 1 / 10 ^ 15 → |(a + b) / 2 - m| ≤ 1 / 10 ^ 15 :=
    fun a b m h1 h2 => by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h1 : ∀ i, |(s.1 i + s'.1 i) / 2 - middle.1 i| ≤ 1 / 10 ^ 15 := fun i => key _ _ _
    (((dist_le_pi_dist s.1 middle.1 i).trans (le_max_left _ _)).trans h)
    (((dist_le_pi_dist s'.1 middle.1 i).trans (le_max_left _ _)).trans h')
  have h2 : ∀ i, |(s.2 i + s'.2 i) / 2 - middle.2 i| ≤ 1 / 10 ^ 15 := fun i => key _ _ _
    (((dist_le_pi_dist s.2 middle.2 i).trans (le_max_right _ _)).trans h)
    (((dist_le_pi_dist s'.2 middle.2 i).trans (le_max_right _ _)).trans h')
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := field_sub s s'
  rw [growing, growingDot, e₁, e₂, e₃, e₄, e₅, e₆]
  exact full_part _ _ _ _ _ _ (h1 0) (h1 1) (h1 2) (h2 0) (h2 1) (h2 2)

/-- The derivative of a linear form. -/
theorem hasDerivWithinAt_lin (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) {f₁ f₂ f₃ f₄ f₅ f₆ : ℝ → ℝ}
    {f₁' f₂' f₃' f₄' f₅' f₆' : ℝ} {S : Set ℝ} {t : ℝ}
    (h₁ : HasDerivWithinAt f₁ f₁' S t) (h₂ : HasDerivWithinAt f₂ f₂' S t)
    (h₃ : HasDerivWithinAt f₃ f₃' S t) (h₄ : HasDerivWithinAt f₄ f₄' S t)
    (h₅ : HasDerivWithinAt f₅ f₅' S t) (h₆ : HasDerivWithinAt f₆ f₆' S t) :
    HasDerivWithinAt (fun τ => lin c₁ c₂ c₃ c₄ c₅ c₆ (f₁ τ) (f₂ τ) (f₃ τ) (f₄ τ) (f₅ τ) (f₆ τ))
      (lin c₁ c₂ c₃ c₄ c₅ c₆ f₁' f₂' f₃' f₄' f₅' f₆') S t :=
  ((((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)).add
    (h₄.const_mul c₄)).add (h₅.const_mul c₅) |>.add (h₆.const_mul c₆)

/-- The derivative of `growing` along a curve. -/
theorem hasDerivWithinAt_growing {u : ℝ → State 3} {u' : State 3} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u u' S t) : HasDerivWithinAt (fun τ => growing (u τ)) (growingDot (u t) u') S t := by
  have h1 : ∀ i, HasDerivWithinAt (fun τ => (u τ).1 i) (u'.1 i) S t := fun i =>
    (hasDerivWithinAt_pi.1 (hasFDerivAt_fst.comp_hasDerivWithinAt t h)) i
  have h2 : ∀ i, HasDerivWithinAt (fun τ => (u τ).2 i) (u'.2 i) S t := fun i =>
    (hasDerivWithinAt_pi.1 (hasFDerivAt_snd.comp_hasDerivWithinAt t h)) i
  have k₁ := hasDerivWithinAt_lin 23 767 2457 (-1196) (-1149) (-10510)
    (h1 0) (h1 1) (h1 2) (h2 0) (h2 1) (h2 2)
  have k₂ := hasDerivWithinAt_lin 767 1496 5461 (-5959) (-5739) (-50365)
    (h1 0) (h1 1) (h1 2) (h2 0) (h2 1) (h2 2)
  have k₃ := hasDerivWithinAt_lin 2457 5461 18937 16446 15902 132059
    (h1 0) (h1 1) (h1 2) (h2 0) (h2 1) (h2 2)
  have k₄ := hasDerivWithinAt_lin (-1196) (-5959) 16446 935044 902908 7754536
    (h1 0) (h1 1) (h1 2) (h2 0) (h2 1) (h2 2)
  have k₅ := hasDerivWithinAt_lin (-1149) (-5739) 15902 902908 870140 7480186
    (h1 0) (h1 1) (h1 2) (h2 0) (h2 1) (h2 2)
  have k₆ := hasDerivWithinAt_lin (-10510) (-50365) 132059 7754536 7480186 64246858
    (h1 0) (h1 1) (h1 2) (h2 0) (h2 1) (h2 2)
  refine ((((((h1 0).mul k₁).add ((h1 1).mul k₂)).add ((h1 2).mul k₃)).add ((h2 0).mul k₄)).add
    ((h2 1).mul k₅)).add ((h2 2).mul k₆) |>.congr_deriv ?_
  simp only [growingDot, quadDot, g₁, g₂, g₃, g₄, g₅, g₆, lin]
  ring

theorem continuous_growing : Continuous growing := by
  unfold growing quad g₁ g₂ g₃ g₄ g₅ g₆ lin
  fun_prop

/-- A direction in which `growing` is positive: only the susceptible of the last group change. -/
def direction : State 3 := (![0, 0, 1], 0)

theorem growing_direction (r : ℝ) : growing (r • direction) = 18937 * r ^ 2 := by
  simp [growing, direction, quad, g₁, g₂, g₃, g₄, g₅, g₆, lin]
  ring

theorem norm_direction : ‖direction‖ = 1 := by
  rw [direction, Prod.norm_def, norm_zero]
  refine (max_eq_left (norm_nonneg _)).trans (le_antisymm ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![0, 0, 1] : Fin 3 → ℝ) 2

end Unstable

open SIRS.AgeGroups.Unstable in
/-- **The interior equilibrium with three groups is not stable.** -/
theorem not_stable : ¬ StableIn threeGroups.field (box 3) middle := by
  have h0 : threeGroups.field middle = 0 := middle_mem.2
  refine ImmuneStages.not_stableIn_of_growth (L := fun s => growing (s - middle))
    (D := fun s => growingDot (s - middle) (threeGroups.field s)) (r := 1 / 10 ^ 15) (k := 1 / 5)
    (by norm_num) (by norm_num) (continuous_growing.comp (by fun_prop))
    (fun u hu t ht => hasDerivWithinAt_growing ((hu t ht).sub_const middle))
    (fun s hs => ?_) fun η hη => ?_
  · have h := growing_le hs.le (s' := middle) (by rw [dist_self]; positivity)
    rwa [h0, sub_zero] at h
  -- slightly more susceptible people in the last group
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη (by norm_num : (0 : ℝ) < 1 / 10))
  have hr1 := hr.trans_le (min_le_left _ _)
  have hr2 := hr.trans_le (min_le_right _ _)
  have hs : middle + r • direction ∈ box 3 := by
    intro i
    fin_cases i <;> norm_num [middle, direction]
    constructor <;> linarith
  obtain ⟨u, hu0, hu, -⟩ := threeGroups_valid.exists_solution hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, ?_⟩
  · rw [hu0, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr0.le]
    exact hr1
  · rw [hu0, add_sub_cancel_left, growing_direction]
    positivity

/-- **(c) Three groups: an unstable equilibrium.** -/
theorem threeGroups_theorem : ThreeGroupsTheorem :=
  ⟨threeGroups_assumptions, threeGroups_positive, middle, interiorEquilibria_eq, not_stable⟩

end SIRS.AgeGroups
