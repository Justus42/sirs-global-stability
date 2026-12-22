module

public import Mathlib

/-!
# The threshold theorem for network SIRS epidemics, with births and with a latent period

**The question.** An infection leaves immunity that fades. In several cities that infect each other, does
the number of infected people settle, or can it swing forever? For the three models below it settles, and
one number, the basic reproduction number `R0`, decides where.

**The models.** There are `n` cities. In city `i`, `x i`, `y i`, `z i` are the fractions of susceptible,
infectious and immune people. The number `W i j ≥ 0` says how strongly city `j` infects city `i`. People
recover at rate `γ i` and lose their immunity at rate `δ i`.

1. *Basic model* (`SIRS.Params`), with `x i + y i + z i = 1`:

     `x i' = δ i * z i - x i * ∑ j, W i j * y j`
     `y i' = x i * ∑ j, W i j * y j - γ i * y i`
     `z i' = γ i * y i - δ i * z i`

2. *With births and deaths* (`SIRS.Demography.Params`): people are born and die at the same rate
   `μ i ≥ 0`. Everybody is born susceptible, and the disease does not kill.
3. *With a latent period, births and deaths* (`SIRS.Latency.Params`): infected people first belong to a
   fourth state `a i`, which is not yet infectious, and leave it at rate `α i`.

**The assumptions.** `W` is irreducible: the infection can travel from every city to every other one,
possibly through other cities. The rates `γ i`, `δ i`, `α i` are positive. Nothing else is assumed: the
rates may differ from city to city, and `W` need not be symmetric.

**What is built into the models.** Infection is proportional to `x i * y j` (mass action, no saturation).
Nobody moves between cities, the disease does not kill, and there is no chance. Birth and death rates agree
in each city, so its size is constant and the fractions sum to `1`.

**The results.** For each model there are two theorems.

* `threshold`, `threshold_births`, `threshold_latency`: the model has the behaviour `ThresholdLaw`. If
  `R0 ≤ 1`, the disease dies out from every start. If `1 < R0`, there is exactly one state in which the
  disease persists, and every start with an infection converges to it. The limit is stable.
* `lyapunov`, `lyapunov_births`, `lyapunov_latency`: for `1 < R0` one explicit function `V` explains the
  convergence. It is positive away from the equilibrium and strictly decreases along every solution.

**How they are related.** The results are not independent. The basic model is the case `μ = 0` of the
model with births, so `threshold` and `lyapunov` are special cases of `threshold_births` and
`lyapunov_births`. They are stated separately because the basic model is the one of the literature and of
the conjecture below. The model with a latent period contains neither of the other two: they
correspond to its limit `α → ∞`, not to a value of `α`.

**What was known.** The basic model in this form is due to Gatti and Como (arXiv:2604.21065v2). They prove
existence and uniqueness of solutions (Lemma 1), the case `R0 ≤ 1` (Theorem 2) and, for `1 < R0`, that the
endemic equilibrium exists, is unique (Corollary 1) and is locally stable (Theorem 3). That *every* start
with an infection converges to it is what they conjecture from simulations, and prove for `W` of rank one
with equal recovery rates (Proposition 2). Whether the results on convergence stated here are new is
unknown: the literature search had gaps, and some related papers could not be read.

**How the state is stored.** The fraction `x` is defined as `1` minus the other fractions, so that the sum
is `1` by definition, and the equation for `x` follows from the others.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS

/-! ## What is claimed about a model `s' = F s` -/

section ThresholdLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u` solves `u' = F u` for all times `t ≥ 0` (one-sided derivative at `t = 0`). -/
def Solves (F : E → E) (u : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt u (F (u t)) (Ici 0) t

/-- **Stability** of the state `e` in the sense of Lyapunov, among the admissible states `Adm`: solutions
that start close enough to `e` stay as close to `e` as desired for all times `t ≥ 0`. In the models below,
the distance of two states is the largest difference of a stored fraction in a city. -/
def StableIn (F : E → E) (Adm : Set E) (e : E) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → dist (u 0) e < η →
    ∀ t, 0 ≤ t → dist (u t) e < ε

/-- **The full threshold behaviour** of the model `s' = F s` with admissible states `Adm`, states with
infection `Inf`, disease-free state `free` and basic reproduction number `R0`.

1. Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
2. If `R0 ≤ 1`, there is no admissible equilibrium with infection, the disease-free state is stable, and
   every admissible solution converges to it.
3. If `1 < R0`, the disease-free state is not stable, and the solutions without infection at time `0`
   converge to it. There is exactly one admissible equilibrium `e` with infection. It is stable, and every
   admissible solution with infection at time `0` converges to it. -/
def ThresholdLaw (F : E → E) (Adm Inf : Set E) (free : E) (R0 : ENNReal) : Prop :=
  (∀ s ∈ Adm, ∃ u : ℝ → E, u 0 = s ∧ Solves F u ∧ (∀ t, 0 ≤ t → u t ∈ Adm) ∧
    ∀ v : ℝ → E, v 0 = s → Solves F v → ∀ t, 0 ≤ t → v t = u t) ∧
  (R0 ≤ 1 →
    (∀ e ∈ Adm, e ∈ Inf → F e ≠ 0) ∧ StableIn F Adm free ∧
      ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → Tendsto u atTop (𝓝 free)) ∧
  (1 < R0 →
    ¬ StableIn F Adm free ∧
    (∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∉ Inf → Tendsto u atTop (𝓝 free)) ∧
    ∃ e ∈ Adm, e ∈ Inf ∧ F e = 0 ∧ (∀ e' ∈ Adm, e' ∈ Inf → F e' = 0 → e' = e) ∧
      StableIn F Adm e ∧
      ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∈ Inf → Tendsto u atTop (𝓝 e))

end ThresholdLaw

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The building block of `V`: `G q₀ q = q - q₀ - q₀ * log (q / q₀)`. For `q, q₀ > 0` it is `≥ 0`, it is `0`
only for `q = q₀`, and it grows without bound as `q` approaches `0`. -/
noncomputable def G (q₀ q : ℝ) : ℝ := q - q₀ - q₀ * Real.log (q / q₀)

/-- **`V` is a strict Lyapunov function** for the equilibrium `e` of the model `s' = F s`, on the set `Pos`
of states with positive fractions:

* `V` is `0` at `e` and positive at every other state in `Pos`;
* every admissible solution with infection at time `0` is in `Pos` at every time `t > 0`, and there the
  derivative of `V` along the solution is negative whenever the solution is not at `e`. -/
def StrictLyapunov (F : E → E) (Adm Inf Pos : Set E) (e : E) (V : E → ℝ) : Prop :=
  V e = 0 ∧ (∀ s ∈ Pos, s ≠ e → 0 < V s) ∧
    ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∈ Inf → ∀ t, 0 < t →
      u t ∈ Pos ∧ (u t ≠ e → ∃ d < 0, HasDerivAt (fun τ => V (u τ)) d t)

end Lyapunov

/-! ## 1. The basic model -/

/-- The rates of a network SIRS model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i`. -/
  W : Matrix ι ι ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ i` are positive.

Mathlib's `Matrix.IsIrreducible` contains nonnegativity and asks for a path of positive length between
any two cities. For a single city it means `0 < W`. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i

/-- A state `(y, z)`: infected and immune fractions of every city. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ)

namespace State

variable {ι : Type*}

/-- Infected fractions. -/
def y (s : State ι) : ι → ℝ := s.1

/-- Immune fractions. -/
def z (s : State ι) : ι → ℝ := s.2

/-- Susceptible fractions: everybody who is neither infected nor immune. -/
def x (s : State ι) (i : ι) : ℝ := 1 - s.y i - s.z i

end State

namespace Params

variable {ι : Type*} [Fintype ι]

/-- Right-hand side of the equation for `y i`: new infections minus recoveries. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - P.γ i * s.y i

/-- Right-hand side of the equation for `z i`: recoveries minus losses of immunity. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - P.δ i * s.z i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of `diag(γ)⁻¹ * W`, the largest absolute value
of a complex eigenvalue. Its type `ENNReal` is the interval `[0, ∞]`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ ((Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map (algebraMap ℝ ℂ))

end Params

namespace Demography

/-! The next three definitions serve the basic model and the model with births. -/

variable {ι : Type*}

/-- Admissible states: all fractions `x i`, `y i`, `z i` are nonnegative (their sum is `1`). -/
def admissible (ι : Type*) : Set (State ι) := {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i}

/-- States with infection in at least one city. -/
def infected (ι : Type*) : Set (State ι) := {s | ∃ i, s.y i ≠ 0}

/-- The disease-free state: nobody is infected or immune, so `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0)

end Demography

/-- **The threshold theorem for the basic model.** Any number `n` of cities, `W` nonnegative and
irreducible, all recovery rates and all rates of immunity loss positive, no further condition. For
`1 < R0` it contains the conjecture of Gatti and Como. For `n = 0` the statement is trivial. -/
theorem threshold (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
      (Demography.diseaseFree (Fin n)) P.R0 := by
  sorry

/-- **The function `V` for the basic model.** Let `e = (x*, y*, z*)` be an admissible equilibrium with
infection. There are weights `c i > 0`, which depend on the rates and on `e` but not on the solution, such
that `V = ∑ i, c i * (G (x* i) (x i) + G (y* i) (y i) + y* i * G (z* i) (z i))` is a strict Lyapunov
function. -/
theorem lyapunov (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) (e : State (Fin n))
    (he : e ∈ Demography.admissible (Fin n)) (hI : e ∈ Demography.infected (Fin n))
    (hF : P.field e = 0) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      StrictLyapunov P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i) + e.y i * G (e.z i) (s.z i)) := by
  sorry

/-! ## 2. The model with births and deaths

  `x i' = μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j`
  `y i' = x i * ∑ j, W i j * y j - (γ i + μ i) * y i`
  `z i' = γ i * y i - (δ i + μ i) * z i` -/

namespace Demography

/-- The rates: those of the SIRS model (`W`, `γ`, `δ`) and the birth and death rates `μ`. -/
structure Params (ι : Type*) extends SIRS.Params ι where
  /-- Birth rate, equal to the death rate. -/
  μ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ i` are positive, all
`μ i` are nonnegative. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  rates : P.toParams.Valid
  μ_nonneg : ∀ i, 0 ≤ P.μ i

namespace Params

variable {ι : Type*}

/-- The next-generation matrix: `W i j` times the mean duration `1 / (γ j + μ j)` of an infection. For
`μ = 0` it has the same spectral radius as `diag(γ)⁻¹ * W`. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.W i j / (P.γ j + P.μ j)

variable [Fintype ι]

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - (P.γ i + P.μ i) * s.y i

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - (P.δ i + P.μ i) * s.z i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

end Params

end Demography

/-- **The threshold theorem with births and deaths**: any number of cities, `W` nonnegative and
irreducible, `γ i, δ i > 0`, `μ i ≥ 0`, no further condition. -/
theorem threshold_births (n : ℕ) (P : Demography.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
      (Demography.diseaseFree (Fin n)) P.R0 := by
  sorry

/-- **The function `V` with births and deaths.** As `lyapunov`; the weight of the immune group is now
`δ i * y* i / (δ i + μ i)`. -/
theorem lyapunov_births (n : ℕ) (P : Demography.Params (Fin n)) (hP : P.Valid) (e : State (Fin n))
    (he : e ∈ Demography.admissible (Fin n)) (hI : e ∈ Demography.infected (Fin n))
    (hF : P.field e = 0) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      StrictLyapunov P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i)
          + P.δ i * e.y i / (P.δ i + P.μ i) * G (e.z i) (s.z i)) := by
  sorry

/-! ## 3. The model with a latent period, births and deaths

  `x i' = μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j`
  `a i' = x i * ∑ j, W i j * y j - (α i + μ i) * a i`
  `y i' = α i * a i - (γ i + μ i) * y i`
  `z i' = γ i * y i - (δ i + μ i) * z i` -/

namespace Latency

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i`. -/
  W : Matrix ι ι ℝ
  /-- Rates at which latent people become infectious. -/
  α : ι → ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ
  /-- Birth rates, equal to the death rates. -/
  μ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `α i`, `γ i`, `δ i` are
positive, all `μ i` are nonnegative. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  α_pos : ∀ i, 0 < P.α i
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i
  μ_nonneg : ∀ i, 0 ≤ P.μ i

/-- A state `(a, y, z)`: latent, infectious and immune fractions of every city. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

namespace State

/-- Latent fractions: infected, but not yet infectious. -/
def a (s : State ι) : ι → ℝ := s.1

/-- Infectious fractions. -/
def y (s : State ι) : ι → ℝ := s.2.1

/-- Immune fractions. -/
def z (s : State ι) : ι → ℝ := s.2.2

/-- Susceptible fractions. -/
def x (s : State ι) (i : ι) : ℝ := 1 - s.a i - s.y i - s.z i

end State

/-- Admissible states: all fractions are nonnegative (their sum is `1`). -/
def admissible (ι : Type*) : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.a i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i}

/-- States with infection, latent or infectious, in at least one city. -/
def infected (ι : Type*) : Set (State ι) := {s | ∃ i, s.a i ≠ 0 ∨ s.y i ≠ 0}

/-- The disease-free state: `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0, 0)

namespace Params

/-- The next-generation matrix: `W i j` times the probability `α j / (α j + μ j)` of surviving the
latent period times the mean duration `1 / (γ j + μ j)` of the infectious period. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.W i j * P.α j / ((P.α j + P.μ j) * (P.γ j + P.μ j))

variable [Fintype ι]

/-- Right-hand side of the equation for `a i`. -/
def da (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - (P.α i + P.μ i) * s.a i

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.α i * s.a i - (P.γ i + P.μ i) * s.y i

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - (P.δ i + P.μ i) * s.z i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.da s, P.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

end Params

end Latency

/-- **The threshold theorem with a latent period**: any number of cities, `W` nonnegative and
irreducible, `α i, γ i, δ i > 0`, `μ i ≥ 0`, no further condition. -/
theorem threshold_latency (n : ℕ) (P : Latency.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Latency.admissible (Fin n)) (Latency.infected (Fin n))
      (Latency.diseaseFree (Fin n)) P.R0 := by
  sorry

/-- **The function `V` with a latent period.** As `lyapunov`, for four groups. For `μ = 0` the weights
inside the bracket are `1`, `1`, `1 + a* i` and `a* i + y* i`. -/
theorem lyapunov_latency (n : ℕ) (P : Latency.Params (Fin n)) (hP : P.Valid)
    (e : Latency.State (Fin n)) (he : e ∈ Latency.admissible (Fin n))
    (hI : e ∈ Latency.infected (Fin n)) (hF : P.field e = 0) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      StrictLyapunov P.field (Latency.admissible (Fin n)) (Latency.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.a i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.a i) (s.a i)
          + (P.α i + P.μ i + P.δ i * e.z i) / P.α i * G (e.y i) (s.y i)
          + P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i) * G (e.z i) (s.z i)) := by
  sorry

end SIRS
