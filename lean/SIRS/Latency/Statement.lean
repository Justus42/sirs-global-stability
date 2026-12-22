module

public import SIRS.Demography.Statement

@[expose] public section

/-!
# The threshold statement with a latent period, births and deaths

Only definitions and one statement. For cities `i` with fractions `x i` (susceptible), `a i`
(latent: infected, but not yet infectious), `y i` (infectious), `z i` (immune), all with sum `1`:

  `x i' = μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j`
  `a i' = x i * ∑ j, W i j * y j - (α i + μ i) * a i`
  `y i' = α i * a i - (γ i + μ i) * y i`
  `z i' = γ i * y i - (δ i + μ i) * z i`

`1 / α i` is the mean latent period. Everybody is born susceptible, and the disease does not kill. A
state stores `a`, `y`, `z`, and `x` is defined as `1 - a - y - z`.

`ThresholdLaw`, "the whole threshold behaviour", is defined in `SIRS/Demography/Statement.lean`. The
proof is `Latency.thresholdTheorem` in `SIRS/Latency/Main.lean`.
-/

open Set Filter Topology

namespace SIRS.Latency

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

/-- Latent fractions. -/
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

/-- Check of the definitions: the equation for `x i = 1 - a i - y i - z i` is the intended one. -/
theorem dx_eq (P : Params ι) (s : State ι) (i : ι) :
    -(P.da s i + P.dy s i + P.dz s i)
      = P.μ i * (1 - s.x i) + P.δ i * s.z i - s.x i * ∑ j, P.W i j * s.y j := by
  simp only [da, dy, dz, State.x]; ring

end Params

/-- **The threshold theorem with a latent period**: any number of cities, `W` nonnegative and
irreducible, `α i, γ i, δ i > 0`, `μ i ≥ 0`, no further condition. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field (admissible (Fin n)) (infected (Fin n)) (diseaseFree (Fin n)) P.R0

end SIRS.Latency
