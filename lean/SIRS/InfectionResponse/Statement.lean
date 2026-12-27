module

public import SIRS.InfectionNetwork.Statement

@[expose] public section

/-!
# SIRS in which people become more careful, or infection saturates (statement)

The model of `SIRS/InfectionNetwork/Statement.lean`: finitely many cities, every city with its own rates, every pair of cities
with its own arbitrary course of infectivity, births and deaths included. The only new thing is how the force of infection
acts. There a susceptible person of city `i` is infected at the rate `F i`. Here the rate is `g i (F i)`, with a function `g i`
of its own for every city.

**The response `g`** (`IsResponse g r`). `g 0 = 0`; `g` does not decrease, so more infectious people never infect fewer; and
`g x / x` does not increase, so the effect per infectious person never grows. For small `x`, `g x` is about `r * x` with
`0 < r`. So people may avoid contacts when there are many cases, or contacts with several infectious people may count only
once. Examples are `x`, `min x b`, `x / (1 + b * x)` and `(1 - exp (-b * x)) / b`, see `ExampleResponses`. Not included is a
response that decreases, that is, so much care that more infectious people infect fewer. It is not assumed that `g` is
differentiable at any other place than `0`.

**Course.** With `S i = 1 - y i - z i`, everything is as in the network model, with `g i (F i)` in the place of `F i`:

`(y i)' = S i * g i (F i) - (c i + m i) * y i`,   `(z i)' = c i * y i - (d i + m i) * z i`,
`F i t = F₀ i t + ∑ j, ∫ s in 0..t, exp (-m j * (t - s)) * lam i j (t - s) * S j s * g j (F j s)`.

**Basic reproduction number.** While there are few infections, `g i (F i)` is `r i * F i`. So `R0` is the spectral radius of the
matrix `r i * nextGen i j`.

**Statements.**

* `ExactlyOneCourse`: every start has exactly one course, and in it nothing is negative.
* `EndemicLevel`: for `1 < R0` there is exactly one equilibrium with infection, and it has infection in every city.
* `Settling`: for `1 < R0` every course whose start contains infection that reaches at least one city tends to it in every
  city.
* `OnePopulation`: the same for a single city, with explicit equations for the equilibrium.
* `NoResponse`: for `g x = x` this is the model of `SIRS/InfectionNetwork/Statement.lean`.
* `ExampleResponses`: the four examples above are responses.

Nothing is said about `R0 ≤ 1`, about care that depends on the past or on the number of deaths, about responses that
decrease, about networks that are not irreducible, or about the speed of convergence.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionResponse

/-! ## The model -/

/-- `g` is an admissible response with slope `r` at `0`. Only the values at `0 ≤ x` matter. -/
structure IsResponse (g : ℝ → ℝ) (r : ℝ) : Prop where
  zero : g 0 = 0
  /-- More infectious people never infect fewer. -/
  mono : MonotoneOn g (Ici 0)
  /-- The effect per infectious person never grows: `g y / y ≤ g x / x` for `0 < x ≤ y`. -/
  per_person : ∀ x y, 0 < x → x ≤ y → g y * x ≤ g x * y
  slope_pos : 0 < r
  slope : HasDerivWithinAt g r (Ici 0) 0

/-- The data of the model with city set `ι`: a network, and a response with its slope at `0` for every city. -/
structure Net (ι : Type*) where
  /-- The rates and the courses of infectivity, with the meaning they have without a response. -/
  net : InfectionNetwork.Net ι
  /-- The rate at which a susceptible person of city `i` is infected, as a function of the force of infection. -/
  g : ι → ℝ → ℝ
  /-- The slopes of the responses at `0`. -/
  r : ι → ℝ

variable {ι : Type*}

namespace Net

/-- The assumptions on the data. -/
structure Valid (N : Net ι) : Prop where
  net : N.net.Valid
  response : ∀ i, IsResponse (N.g i) (N.r i)

/-- The next-generation matrix for few infections. -/
noncomputable def nextGen (N : Net ι) : Matrix ι ι ℝ := Matrix.of fun i j => N.r i * N.net.nextGen i j

/-- The basic reproduction number: the spectral radius of the next-generation matrix, with values in `[0, ∞]`. -/
noncomputable def R0 [Fintype ι] [DecidableEq ι] (N : Net ι) : ENNReal :=
  spectralRadius ℂ (N.nextGen.map (algebraMap ℝ ℂ))

end Net

variable [Fintype ι]

/-- `y`, `z`, `F` are the two protected fractions and the force of infection in every city from time `0` on, with start
`A`. -/
structure IsCourse (N : Net ι) (A : InfectionNetwork.Start ι) (y z F : ι → ℝ → ℝ) : Prop where
  y_continuous : ∀ i, ContinuousOn (y i) (Ici 0)
  z_continuous : ∀ i, ContinuousOn (z i) (Ici 0)
  F_measurable : ∀ i, Measurable (F i)
  /-- The responses are given for `0 ≤ F` only. -/
  F_nonneg : ∀ i t, 0 ≤ t → 0 ≤ F i t
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ i T, ∃ C, ∀ t ∈ Icc 0 T, F i t ≤ C
  /-- `(y i)' = (1 - y i - z i) * g i (F i) - (c i + m i) * y i` -/
  y_eq : ∀ i t, 0 ≤ t →
    y i t = (A i).y₀ + ∫ s in 0..t, ((1 - y i s - z i s) * N.g i (F i s) - (N.net.c i + N.net.m i) * y i s)
  /-- `(z i)' = c i * y i - (d i + m i) * z i` -/
  z_eq : ∀ i t, 0 ≤ t →
    z i t = (A i).z₀ + ∫ s in 0..t, (N.net.c i * y i s - (N.net.d i + N.net.m i) * z i s)
  /-- Those infected in city `j` at time `s` contribute `(N.net.link i j).kernel (t - s)` in city `i` at time `t`. -/
  F_eq : ∀ i t, 0 ≤ t →
    F i t = (A i).F₀ t + ∑ j, ∫ s in 0..t, (N.net.link i j).kernel (t - s) * ((1 - y j s - z j s) * N.g j (F j s))

/-- A constant state of the network with infection: the fractions are not negative, everything flows in as fast as it
flows out, `F` is the force of infection of the constant numbers of infections per unit of time, and `F` is not zero in
every city. -/
structure IsEndemic (N : Net ι) (y z F : ι → ℝ) : Prop where
  y_nonneg : ∀ i, 0 ≤ y i
  z_nonneg : ∀ i, 0 ≤ z i
  sum_le_one : ∀ i, y i + z i ≤ 1
  F_nonneg : ∀ i, 0 ≤ F i
  y_eq : ∀ i, (1 - y i - z i) * N.g i (F i) = (N.net.c i + N.net.m i) * y i
  z_eq : ∀ i, N.net.c i * y i = (N.net.d i + N.net.m i) * z i
  F_eq : ∀ i, F i = ∑ j, N.net.nextGen i j * ((1 - y j - z j) * N.g j (F j))
  F_ne_zero : F ≠ 0

/-! ## The statements -/

/-- **Every start has exactly one course.** In it the fractions and the forces of infection are never negative. The
network need not be irreducible. -/
def ExactlyOneCourse : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → ∀ A : InfectionNetwork.Start (Fin n), (∀ i, (A i).Valid) →
    ∃ y z F : Fin n → ℝ → ℝ, IsCourse N A y z F ∧
      (∀ i t, 0 ≤ t → 0 ≤ y i t ∧ 0 ≤ z i t ∧ 0 ≤ 1 - y i t - z i t ∧ 0 ≤ F i t) ∧
      ∀ y' z' F' : Fin n → ℝ → ℝ, IsCourse N A y' z' F' →
        ∀ i, EqOn (y' i) (y i) (Ici 0) ∧ EqOn (z' i) (z i) (Ici 0) ∧ EqOn (F' i) (F i) (Ici 0)

/-- **Exactly one equilibrium with infection.** For an irreducible network with `1 < R0` there is exactly one, and there
the infection, the immune and the susceptible are present in every city. -/
def EndemicLevel : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → N.net.nextGen.IsIrreducible → 1 < N.R0 →
    ∃ y z F : Fin n → ℝ, IsEndemic N y z F ∧ (∀ i, 0 < y i ∧ 0 < z i ∧ 0 < 1 - y i - z i ∧ 0 < F i) ∧
      ∀ y' z' F' : Fin n → ℝ, IsEndemic N y' z' F' → y' = y ∧ z' = z ∧ F' = F

/-- **The infection always settles.** Let the network be irreducible and `1 < R0`. Whatever the courses of infectivity and
the responses, every course whose start contains infection that reaches at least one city tends to the equilibrium with
infection in every city. By `EndemicLevel` there is exactly one `y₁`, `z₁`, `F₁`. -/
def Settling : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → N.net.nextGen.IsIrreducible → 1 < N.R0 →
    ∀ y₁ z₁ F₁ : Fin n → ℝ, IsEndemic N y₁ z₁ F₁ →
      ∀ A : InfectionNetwork.Start (Fin n), (∀ i, (A i).Valid) → (∃ i, (A i).Infected) →
        ∀ y z F : Fin n → ℝ → ℝ, IsCourse N A y z F → ∀ i,
          Tendsto (y i) atTop (𝓝 (y₁ i)) ∧ Tendsto (z i) atTop (𝓝 (z₁ i)) ∧ Tendsto (F i) atTop (𝓝 (F₁ i))

/-- One city whose people infect only each other, with the response `g`. -/
def single (P : InfectionAge.Params) (g : ℝ → ℝ) (r : ℝ) : Net (Fin 1) :=
  ⟨InfectionNetwork.single P, fun _ => g, fun _ => r⟩

/-- **One population.** If one person infects more than one other while there are few infections, `1 < r * P.R0`, then there is
exactly one `F₁ > 0` with `F₁ = P.R0 * g F₁ / (1 + P.duration * g F₁)`, and in every course whose start contains infection the
force of infection tends to `F₁` and the susceptible fraction to `1 / (1 + P.duration * g F₁)`. -/
def OnePopulation : Prop :=
  ∀ P : InfectionAge.Params, P.Valid → ∀ (g : ℝ → ℝ) (r : ℝ), IsResponse g r → 1 < r * P.R0 →
    ∃ F₁ > 0, F₁ = P.R0 * g F₁ / (1 + P.duration * g F₁) ∧
      (∀ F' > 0, F' = P.R0 * g F' / (1 + P.duration * g F') → F' = F₁) ∧
      ∀ A : InfectionAge.Start, A.Valid → A.Infected → ∀ y z F : ℝ → ℝ,
        IsCourse (single P g r) (fun _ => A) (fun _ => y) (fun _ => z) (fun _ => F) →
          Tendsto F atTop (𝓝 F₁) ∧ Tendsto (fun t => 1 - y t - z t) atTop (𝓝 (1 / (1 + P.duration * g F₁)))

/-- Without a response, that is for `g x = x`, this is the model of `SIRS/InfectionNetwork/Statement.lean`: the same `R0`, for
admissible data and starts the same courses, and the same equilibria with infection. -/
def NoResponse : Prop :=
  ∀ (n : ℕ) (N : InfectionNetwork.Net (Fin n)), N.Valid →
    let N' : Net (Fin n) := ⟨N, fun _ x => x, fun _ => 1⟩
    N'.Valid ∧ N'.R0 = N.R0 ∧
      (∀ A : InfectionNetwork.Start (Fin n), (∀ i, (A i).Valid) → ∀ y z F : Fin n → ℝ → ℝ,
        IsCourse N' A y z F ↔ InfectionNetwork.IsCourse N A y z F) ∧
      ∀ y z F : Fin n → ℝ, IsEndemic N' y z F ↔ InfectionNetwork.IsEndemic N y z F

/-- Examples of responses, all with slope `1`: no response, a highest possible rate `b`, and two kinds of gradual
saturation. The networks to which they can be applied are given by `InfectionNetwork.ExampleTheorem`. -/
def ExampleResponses : Prop :=
  IsResponse (fun x => x) 1 ∧ ∀ b > 0, IsResponse (fun x => min x b) 1 ∧ IsResponse (fun x => x / (1 + b * x)) 1 ∧
    IsResponse (fun x => (1 - Real.exp (-b * x)) / b) 1

end SIRS.InfectionResponse
