module

public import SIRS.Demography.Statement

@[expose] public section

/-!
# One city, two infectious stages and vaccination: the statement

Only definitions and one statement. The model is the system (1) of S. Ottaviano, M. Sensi, S. Sottile,
*Global stability of SAIRS epidemic models*, arXiv 2109.05122. With the fractions `x` (susceptible),
`a` (first stage), `y` (second stage), `z` (immune), all with sum `1`:

  `x' = μ - x * (βA * a + βI * y) - (μ + ν) * x + δ * z`
  `a' = x * (βA * a + βI * y) - (α + κ + μ) * a`
  `y' = α * a - (γ + μ) * y`
  `z' = κ * a + γ * y + ν * x - (δ + μ) * z`

Their Conjecture 15 says: if `1 < R0`, the equilibrium with infection is globally asymptotically
stable. `ConjectureOfSlowSecondStage` is this statement for `γ ≤ κ`: direct recovery from the first
stage is at least as fast as recovery from the second one. (There `γ` is called `δ_I`, `κ` is called
`δ_A`, and `δ` is called `γ`.) The rate `δ` at which immunity is lost has to be positive.

`Solves` and `StableIn` are defined in `SIRS/Demography/Statement.lean`. The proof is
`VaccinatedStages.conjectureOfSlowSecondStage` in `SIRS/VaccinatedStages/Main.lean`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

/-- The rates of the model. -/
structure Params where
  /-- Infection rate from people in the first stage. -/
  βA : ℝ
  /-- Infection rate from people in the second stage. -/
  βI : ℝ
  /-- Rate of the transition from the first to the second stage. -/
  α : ℝ
  /-- Recovery rate from the first stage. -/
  κ : ℝ
  /-- Recovery rate from the second stage. -/
  γ : ℝ
  /-- Rate at which immunity is lost. -/
  δ : ℝ
  /-- Vaccination rate of the susceptible. -/
  ν : ℝ
  /-- Birth rate, equal to the death rate. -/
  μ : ℝ

/-- A state `(a, y, z)`: the fractions of people in the first stage, in the second stage and immune. -/
abbrev State := ℝ × ℝ × ℝ

namespace State

/-- People in the first stage. -/
def a (s : State) : ℝ := s.1

/-- People in the second stage. -/
def y (s : State) : ℝ := s.2.1

/-- Immune people. -/
def z (s : State) : ℝ := s.2.2

/-- Susceptible people. -/
def x (s : State) : ℝ := 1 - s.a - s.y - s.z

end State

/-- Admissible states: all fractions are nonnegative (their sum is `1`). -/
def admissible : Set State := {s | 0 ≤ s.x ∧ 0 ≤ s.a ∧ 0 ≤ s.y ∧ 0 ≤ s.z}

namespace Params

/-- The standing assumptions on the signs. People leave both stages, and immunity is lost. -/
structure Valid (P : Params) : Prop where
  βA_nonneg : 0 ≤ P.βA
  βI_nonneg : 0 ≤ P.βI
  α_pos : 0 < P.α
  κ_nonneg : 0 ≤ P.κ
  γ_nonneg : 0 ≤ P.γ
  δ_pos : 0 < P.δ
  ν_nonneg : 0 ≤ P.ν
  μ_nonneg : 0 ≤ P.μ
  γμ_pos : 0 < P.γ + P.μ

/-- States with somebody who can still infect others. The second condition matters only if the second
stage does not infect: then people in this stage recover without a single new infection. -/
def infected (P : Params) : Set State := {s | s.a ≠ 0 ∨ (s.y ≠ 0 ∧ 0 < P.βI)}

/-- New infections per unit of time. -/
def newInfections (P : Params) (s : State) : ℝ := s.x * (P.βA * s.a + P.βI * s.y)

/-- The vector field of the model. -/
def field (P : Params) (s : State) : State :=
  (P.newInfections s - (P.α + P.κ + P.μ) * s.a,
    P.α * s.a - (P.γ + P.μ) * s.y,
    P.κ * s.a + P.γ * s.y + P.ν * s.x - (P.δ + P.μ) * s.z)

/-- The fraction of susceptible people without infection. -/
noncomputable def x₀ (P : Params) : ℝ := (P.δ + P.μ) / (P.δ + P.μ + P.ν)

/-- The basic reproduction number: the infections caused by one newly infected person among `x₀`
susceptible people, during the first and during the second stage. -/
noncomputable def R0 (P : Params) : ℝ :=
  P.x₀ * (P.βA / (P.α + P.κ + P.μ) + P.βI * (P.α / (P.α + P.κ + P.μ)) / (P.γ + P.μ))

/-- Check of the definitions: the equation for `x = 1 - a - y - z` is the intended one. -/
theorem dx_eq (P : Params) (s : State) :
    -((P.field s).a + (P.field s).y + (P.field s).z)
      = P.μ - P.newInfections s - (P.μ + P.ν) * s.x + P.δ * s.z := by
  simp only [field, State.x, State.a, State.y, State.z]; ring

/-- There is exactly one admissible equilibrium with infection. It is stable, and every solution that
starts in an admissible state with infection converges to it. -/
def EndemicGloballyStable (P : Params) : Prop :=
  ∃ e ∈ admissible, e ∈ P.infected ∧ P.field e = 0 ∧
    (∀ e' ∈ admissible, e' ∈ P.infected → P.field e' = 0 → e' = e) ∧
    StableIn P.field admissible e ∧
    ∀ u : ℝ → State, Solves P.field u → u 0 ∈ admissible → u 0 ∈ P.infected → Tendsto u atTop (𝓝 e)

/-- Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible. -/
def HasSolutions (P : Params) : Prop :=
  ∀ s ∈ admissible, ∃ u : ℝ → State, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ admissible) ∧
    ∀ v : ℝ → State, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t

end Params

/-- **Conjecture 15 of arXiv 2109.05122 for `γ ≤ κ` and `0 < δ`**, for all other rates and every
`R0 > 1`. -/
def ConjectureOfSlowSecondStage : Prop :=
  ∀ P : Params, P.Valid → P.γ ≤ P.κ → P.HasSolutions ∧ (1 < P.R0 → P.EndemicGloballyStable)

end SIRS.VaccinatedStages
