module

public import Mathlib

@[expose] public section

/-!
# SIRS with a fixed delay and saturated infection (statement)

This is system (6.1) of Y. Enatsu, Y. Nakata, Y. Muroya, Global stability of SIRS epidemic models with a class of nonlinear
incidence rates and distributed delays, Acta Math. Sci. 32 (2012), 851-865, doi 10.1016/S0252-9602(12)60066-6, in the
letters used there:

`S' = B - μ S - β S G(I(t - h)) + δ R`,
`I' = β S G(I(t - h)) - (μ + γ) I`,
`R' = γ I - (μ + δ) R`,   with `G(I) = I / (1 + α I)`.

`S`, `I`, `R` are numbers of people, `B` is the recruitment, `μ` the death rate, the same for all, `γ` the rate of recovery,
`δ` the rate at which immunity is lost and `h` the delay. `R0 = B β / (μ (μ + γ))`.

**Start.** `I` is given on `[-h, 0]`, continuous and not negative, `S` and `R` are given at time `0`. The paper asks for
`S`, `I`, `R` to be positive at time `0`. Here it is enough that they are not negative and that there was some infection in
`[-h, 0]`.

**Restriction.** The population has the size `B / μ` at time `0`, and therefore always. In the paper it may start with another
size, and then it only tends to `B / μ`.

**Statements.**

* `ExactlyOneCourse`: such a start has exactly one course, and in it nothing is negative.
* `EndemicLevel`: for `1 < R0` there is exactly one equilibrium with infection. Its values are given explicitly.
* `Settling`: for `1 < R0` and `0 < δ` every course with infection in the start tends to it.
* `BothFail`: the same if the two sufficient conditions (6.2) and (6.3) of the paper both fail. The paper leaves this case open.
* `BothFailExample`: this case occurs, whatever constants are used in (6.3).

**Not covered.** Starts with a population of another size than `B / μ`; distributed delays, that is system (1.1) of the paper;
functions `G` other than the one above; `δ = 0`, for which condition (6.3) of the paper holds; `R0 ≤ 1`; the speed of
convergence. "Globally asymptotically stable" also means that courses that start near the equilibrium stay near it. That is
not stated here, only that all these courses tend to it.
-/

open Set Filter Topology

namespace SIRS.InfectionDelay

/-! ## The model -/

/-- The data of the model, in the letters of the paper. -/
structure Params where
  /-- The number of people who join the population per unit of time, all of them susceptible. -/
  B : ℝ
  /-- The death rate. -/
  μ : ℝ
  /-- The transmission rate. -/
  β : ℝ
  /-- The strength of the saturation. -/
  α : ℝ
  /-- The rate of recovery. -/
  γ : ℝ
  /-- The rate at which immunity is lost. -/
  δ : ℝ
  /-- The delay. -/
  h : ℝ

namespace Params

/-- The assumptions of the paper on the data. -/
structure Valid (P : Params) : Prop where
  B_pos : 0 < P.B
  μ_pos : 0 < P.μ
  β_pos : 0 < P.β
  α_pos : 0 < P.α
  γ_pos : 0 < P.γ
  δ_nonneg : 0 ≤ P.δ
  h_pos : 0 < P.h

/-- The saturated effect of `x` infectious people. -/
noncomputable def G (P : Params) (x : ℝ) : ℝ := x / (1 + P.α * x)

/-- The basic reproduction number, (1.3) in the paper. -/
noncomputable def R0 (P : Params) : ℝ := P.B * P.β / (P.μ * (P.μ + P.γ))

end Params

/-- What is given at the start: `S` and `R` at time `0`, and `I` on `[-h, 0]`. -/
structure Start where
  S₀ : ℝ
  I₀ : ℝ → ℝ
  R₀ : ℝ

namespace Start

/-- An admissible start. -/
structure Valid (P : Params) (A : Start) : Prop where
  S_nonneg : 0 ≤ A.S₀
  I_continuous : ContinuousOn A.I₀ (Icc (-P.h) 0)
  I_nonneg : ∀ θ ∈ Icc (-P.h) 0, 0 ≤ A.I₀ θ
  R_nonneg : 0 ≤ A.R₀
  /-- The population has its equilibrium size. The paper does not ask for this. -/
  size : A.S₀ + A.I₀ 0 + A.R₀ = P.B / P.μ

/-- There was infection at some time in `[-h, 0]`. -/
def Infected (P : Params) (A : Start) : Prop := ∃ θ ∈ Icc (-P.h) 0, 0 < A.I₀ θ

end Start

/-- `S`, `I`, `R` solve system (6.1) from time `0` on, with start `A`. At time `0` the derivatives are those from the right. -/
structure IsCourse (P : Params) (A : Start) (S I R : ℝ → ℝ) : Prop where
  S_start : S 0 = A.S₀
  I_start : ∀ θ ∈ Icc (-P.h) 0, I θ = A.I₀ θ
  R_start : R 0 = A.R₀
  S_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt S (P.B - P.μ * S t - P.β * S t * P.G (I (t - P.h)) + P.δ * R t) (Ici 0) t
  I_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt I (P.β * S t * P.G (I (t - P.h)) - (P.μ + P.γ) * I t) (Ici 0) t
  R_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt R (P.γ * I t - (P.μ + P.δ) * R t) (Ici 0) t

/-- An equilibrium of system (6.1) with infection. In the paper this is `E∗ = (S∗, I∗, R∗)`. -/
structure IsEndemic (P : Params) (S₁ I₁ R₁ : ℝ) : Prop where
  S_pos : 0 < S₁
  I_pos : 0 < I₁
  R_pos : 0 < R₁
  S_eq : P.B - P.μ * S₁ - P.β * S₁ * P.G I₁ + P.δ * R₁ = 0
  I_eq : P.β * S₁ * P.G I₁ - (P.μ + P.γ) * I₁ = 0
  R_eq : P.γ * I₁ - (P.μ + P.δ) * R₁ = 0

/-! ## The two conditions of the paper -/

/-- (6.2): immunity is lost fast. Theorem A of the paper, taken there from Muroya, Enatsu, Nakata (2011), gives global
asymptotic stability for `1 < R0` under this condition. -/
def FastLoss (P : Params) : Prop := P.β * P.γ / (P.α * (P.μ + P.γ) + P.β) - P.μ < P.δ

/-- Condition (I) of Theorem 1.2 of the paper on the constants `C₁`, `C₂`, for the equilibrium value `I₁`. -/
structure Constants (P : Params) (I₁ C₁ C₂ : ℝ) : Prop where
  C₁_pos : 0 < C₁
  C₂_pos : 0 < C₂
  C₁_le : ∀ x, 0 ≤ x → x ≤ P.B / P.μ → x ≠ I₁ → C₁ ≤ (P.G x - P.G I₁) / (x - I₁)
  C₂_le : ∀ x, 0 < x → x ≤ P.B / P.μ → x ≠ I₁ → C₂ ≤ (x / P.G x - I₁ / P.G I₁) / (x - I₁)

/-- The bound `δ₂(α)` of Corollary 6.1 of the paper. It depends on the choice of `C₁` and `C₂`. -/
noncomputable def lossBound (P : Params) (C₁ C₂ : ℝ) : ℝ :=
  2 * C₁ * C₂ * (P.μ + P.γ) * P.B / (P.μ + P.β * P.G (P.B / P.μ)) +
    √((2 * C₁ * C₂ * (P.μ + P.γ) * P.B / (P.μ + P.β * P.G (P.B / P.μ))) ^ 2 +
      4 * P.μ * C₁ * C₂ * (P.μ + P.γ) * P.B / (P.μ + P.β * P.G (P.B / P.μ)))

/-- (6.3): immunity is lost slowly. Corollary 6.1 of the paper gives global asymptotic stability for `1 < R0` under this
condition. -/
def SlowLoss (P : Params) (C₁ C₂ : ℝ) : Prop := 0 ≤ P.δ ∧ P.δ < lossBound P C₁ C₂

/-! ## The statements -/

/-- **Every start has exactly one course.** In it nothing is negative and the population keeps its size. -/
def ExactlyOneCourse : Prop :=
  ∀ P : Params, P.Valid → 0 < P.δ → ∀ A : Start, A.Valid P →
    ∃ S I R : ℝ → ℝ, IsCourse P A S I R ∧
      (∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ R t ∧ S t + I t + R t = P.B / P.μ) ∧
      ∀ S' I' R' : ℝ → ℝ, IsCourse P A S' I' R' →
        EqOn S' S (Ici 0) ∧ EqOn I' I (Ici (-P.h)) ∧ EqOn R' R (Ici 0)

/-- **Exactly one equilibrium with infection**, if `1 < R0`, with explicit values. -/
def EndemicLevel : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 → ∀ S₁ I₁ R₁ : ℝ, IsEndemic P S₁ I₁ R₁ ↔
    I₁ = (P.B / P.μ - (P.μ + P.γ) / P.β) / (1 + P.α * (P.μ + P.γ) / P.β + P.γ / (P.μ + P.δ)) ∧
      S₁ = (P.μ + P.γ) / P.β * (1 + P.α * I₁) ∧ R₁ = P.γ / (P.μ + P.δ) * I₁

/-- **The infection always settles.** Let `1 < R0` and `0 < δ`. Then every course with infection in the start tends to the
equilibrium with infection, whatever the delay and the other rates. -/
def Settling : Prop :=
  ∀ P : Params, P.Valid → 0 < P.δ → 1 < P.R0 → ∀ S₁ I₁ R₁ : ℝ, IsEndemic P S₁ I₁ R₁ →
    ∀ A : Start, A.Valid P → A.Infected P → ∀ S I R : ℝ → ℝ, IsCourse P A S I R →
      Tendsto S atTop (𝓝 S₁) ∧ Tendsto I atTop (𝓝 I₁) ∧ Tendsto R atTop (𝓝 R₁)

/-- **The case in which both conditions of the paper fail.** There, too, every course with infection in the start tends to
the equilibrium with infection, if the population has its equilibrium size at the start. Here `0 < δ` need not be assumed, it
follows. -/
def BothFail : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 → ∀ S₁ I₁ R₁ : ℝ, IsEndemic P S₁ I₁ R₁ →
    ¬ FastLoss P → ∀ C₁ C₂ : ℝ, Constants P I₁ C₁ C₂ → ¬ SlowLoss P C₁ C₂ →
      ∀ A : Start, A.Valid P → A.Infected P → ∀ S I R : ℝ → ℝ, IsCourse P A S I R →
        Tendsto S atTop (𝓝 S₁) ∧ Tendsto I atTop (𝓝 I₁) ∧ Tendsto R atTop (𝓝 R₁)

/-- **This case occurs.** There are admissible data with `1 < R0` for which (6.2) fails, constants as in (6.3) exist, and
(6.3) fails for every choice of them. There is also a start with all three groups present at time `0`, as the paper asks. -/
def BothFailExample : Prop :=
  ∃ P : Params, P.Valid ∧ 1 < P.R0 ∧ ¬ FastLoss P ∧ (∃ S₁ I₁ R₁ : ℝ, IsEndemic P S₁ I₁ R₁ ∧
    (∃ C₁ C₂ : ℝ, Constants P I₁ C₁ C₂) ∧ ∀ C₁ C₂ : ℝ, Constants P I₁ C₁ C₂ → ¬ SlowLoss P C₁ C₂) ∧
    ∃ A : Start, A.Valid P ∧ A.Infected P ∧ 0 < A.S₀ ∧ 0 < A.I₀ 0 ∧ 0 < A.R₀

end SIRS.InfectionDelay
