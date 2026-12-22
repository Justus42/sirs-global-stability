module

public import SIRS.Latency.Statement

@[expose] public section

/-!
# The threshold statement with two infectious stages

Only definitions and one statement. An infected person passes through a first stage `a` and, unless
he or she recovers directly, a second stage `y`. Both stages may infect, with separate and arbitrary
rates. For cities `i` with fractions `x i` (susceptible), `a i`, `y i`, `z i` (immune), all with sum
`1`:

  `x i' = μ i * (1 - x i) + δ i * z i - x i * ∑ j, (WA i j * a j + WI i j * y j)`
  `a i' = x i * ∑ j, (WA i j * a j + WI i j * y j) - (α i + κ i + μ i) * a i`
  `y i' = α i * a i - (γ i + μ i) * y i`
  `z i' = κ i * a i + γ i * y i - (δ i + μ i) * z i`

Every infection starts in the first stage, and nobody returns from the second stage to the first.
Everybody is born susceptible, and the disease does not kill. The only condition on the rates apart
from signs is `κ i ≤ γ i`: direct recovery from the first stage is at most as fast as recovery from
the second one. For `WA = 0` and `κ = 0` this is the model with a latent period of
`SIRS/Latency/Statement.lean` (proved in `SIRS/TwoStage/Example.lean`).

The type `Latency.State` of states `(a, y, z)`, with `x` defined as `1 - a - y - z`, the set
`Latency.admissible` of states with nonnegative fractions and the state `Latency.diseaseFree`
(`a = y = z = 0`) are those of that file. `ThresholdLaw`, "the whole threshold behaviour", is
defined in `SIRS/Demography/Statement.lean`. The proof is `TwoStage.thresholdTheorem` in
`SIRS/TwoStage/Main.lean`.
-/

open Set Filter Topology

namespace SIRS.TwoStage

open Latency (admissible)

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `WA i j` is the infection rate from people in the first stage in city `j` to city `i`. -/
  WA : Matrix ι ι ℝ
  /-- `WI i j` is the infection rate from people in the second stage in city `j` to city `i`. -/
  WI : Matrix ι ι ℝ
  /-- Rates of the transition from the first to the second stage. -/
  α : ι → ℝ
  /-- Recovery rates from the first stage. -/
  κ : ι → ℝ
  /-- Recovery rates from the second stage. -/
  γ : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ
  /-- Birth rates, equal to the death rates. -/
  μ : ι → ℝ

/-- A state `(a, y, z)`: the fractions of people in the first stage, in the second stage and immune,
in every city. As in the model with a latent period, `s.x i = 1 - s.a i - s.y i - s.z i`. -/
abbrev State (ι : Type*) := Latency.State ι

variable {ι : Type*}

namespace Params

/-- The next-generation matrix: the number of infections in city `i` caused by one newly infected
person of city `j` while everybody is susceptible. The first stage lasts `1 / (α j + κ j + μ j)` on
average, the second one is reached with probability `α j / (α j + κ j + μ j)` and then lasts
`1 / (γ j + μ j)`. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.WA i j / (P.α j + P.κ j + P.μ j)
    + P.WI i j * P.α j / ((P.α j + P.κ j + P.μ j) * (P.γ j + P.μ j))

/-- The standing assumptions: all infection rates are nonnegative, the next-generation matrix is
irreducible, `α i`, `γ i`, `δ i` are positive, `μ i ≥ 0`, and `0 ≤ κ i ≤ γ i`. -/
structure Valid (P : Params ι) : Prop where
  WA_nonneg : ∀ i j, 0 ≤ P.WA i j
  WI_nonneg : ∀ i j, 0 ≤ P.WI i j
  irreducible : P.nextGen.IsIrreducible
  α_pos : ∀ i, 0 < P.α i
  κ_nonneg : ∀ i, 0 ≤ P.κ i
  κ_le_γ : ∀ i, P.κ i ≤ P.γ i
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i
  μ_nonneg : ∀ i, 0 ≤ P.μ i

/-- States with somebody who can still infect others: in some city there are people in the first
stage, or people in the second stage whose infection rate to at least one city is not zero.

The second condition matters only if the second stage of a city infects nobody anywhere. Infected
people who are all in such a stage recover without a single new infection. -/
def infected (P : Params ι) : Set (State ι) :=
  {s | ∃ i, s.a i ≠ 0 ∨ (s.y i ≠ 0 ∧ ∃ k, 0 < P.WI k i)}

variable [Fintype ι]

/-- The infection rate per susceptible person in city `i`. -/
def force (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  ∑ j, (P.WA i j * s.a j + P.WI i j * s.y j)

/-- Right-hand side of the equation for `a i`. -/
def da (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * P.force s i - (P.α i + P.κ i + P.μ i) * s.a i

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.α i * s.a i - (P.γ i + P.μ i) * s.y i

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.κ i * s.a i + P.γ i * s.y i - (P.δ i + P.μ i) * s.z i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.da s, P.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

/-- Check of the definitions: the equation for `x i = 1 - a i - y i - z i` is the intended one. -/
theorem dx_eq (P : Params ι) (s : State ι) (i : ι) :
    -(P.da s i + P.dy s i + P.dz s i)
      = P.μ i * (1 - s.x i) + P.δ i * s.z i - s.x i * P.force s i := by
  simp only [da, dy, dz, Latency.State.x]; ring

end Params

/-- **The threshold theorem with two infectious stages**: any number of cities, all rates different
from city to city, irreducible next-generation matrix, `κ i ≤ γ i`, no further condition. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field (admissible (Fin n)) P.infected (Latency.diseaseFree (Fin n)) P.R0

end SIRS.TwoStage
