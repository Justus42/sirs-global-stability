module

public import SIRS.Demography.Statement

@[expose] public section

/-!
# The threshold statement with two stages of immunity

Only definitions and one statement. After recovery a person passes through two stages of immunity
`z₁` and `z₂`, one after the other, and is then susceptible again. For cities `i` with fractions
`x i` (susceptible), `y i` (infected), `z₁ i`, `z₂ i` (immune), all with sum `1`:

  `x i'  = δ₂ i * z₂ i - x i * ∑ j, W i j * y j`
  `y i'  = x i * ∑ j, W i j * y j - γ i * y i`
  `z₁ i' = γ i * y i - δ₁ i * z₁ i`
  `z₂ i' = δ₁ i * z₁ i - δ₂ i * z₂ i`

There are no births and deaths. A state stores `y`, `z₁` and `z₂`, and `x` is defined as
`1 - y - z₁ - z₂`. `ThresholdLaw`, "the whole threshold behaviour", is defined in
`SIRS/Demography/Statement.lean`. The proof is `ImmuneStages.thresholdTheorem` in
`SIRS/ImmuneStages/Main.lean`. With three stages of immunity the statement is false, already for one
city: `SIRS/ImmuneStages/ThreeStages.lean`.
-/

open Set Filter Topology

namespace SIRS.ImmuneStages

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i`. -/
  W : Matrix ι ι ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates of the transition from the first to the second stage of immunity. -/
  δ₁ : ι → ℝ
  /-- Rates at which people in the second stage become susceptible again. -/
  δ₂ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ₁ i`, `δ₂ i` are
positive. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  γ_pos : ∀ i, 0 < P.γ i
  δ₁_pos : ∀ i, 0 < P.δ₁ i
  δ₂_pos : ∀ i, 0 < P.δ₂ i

/-- A state `(y, z₁, z₂)`: the infected fraction and the two immune fractions of every city. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

namespace State

/-- Infected fractions. -/
def y (s : State ι) : ι → ℝ := s.1

/-- Fractions in the first stage of immunity. -/
def z₁ (s : State ι) : ι → ℝ := s.2.1

/-- Fractions in the second stage of immunity. -/
def z₂ (s : State ι) : ι → ℝ := s.2.2

/-- Susceptible fractions. -/
def x (s : State ι) (i : ι) : ℝ := 1 - s.y i - s.z₁ i - s.z₂ i

end State

/-- Admissible states: all fractions are nonnegative (their sum is `1`). -/
def admissible (ι : Type*) : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z₁ i ∧ 0 ≤ s.z₂ i}

/-- States with infection in at least one city. -/
def infected (ι : Type*) : Set (State ι) := {s | ∃ i, s.y i ≠ 0}

/-- The disease-free state: nobody is infected or immune, so `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0, 0)

namespace Params

/-- The next-generation matrix: the number of infections in city `i` caused by one infected person
of city `j` while everybody is susceptible, that is `W i j` times the mean duration `1 / γ j` of an
infection. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.W i j / P.γ j

variable [Fintype ι]

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - P.γ i * s.y i

/-- Right-hand side of the equation for `z₁ i`. -/
def dz₁ (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - P.δ₁ i * s.z₁ i

/-- Right-hand side of the equation for `z₂ i`. -/
def dz₂ (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.δ₁ i * s.z₁ i - P.δ₂ i * s.z₂ i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.dy s, P.dz₁ s, P.dz₂ s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

/-- Check of the definitions: the equation for `x i = 1 - y i - z₁ i - z₂ i` is the intended one. -/
theorem dx_eq (P : Params ι) (s : State ι) (i : ι) :
    -(P.dy s i + P.dz₁ s i + P.dz₂ s i)
      = P.δ₂ i * s.z₂ i - s.x i * ∑ j, P.W i j * s.y j := by
  simp only [dy, dz₁, dz₂]; ring

end Params

/-- **The threshold theorem with two stages of immunity**: any number of cities, `W` nonnegative and
irreducible, `γ i, δ₁ i, δ₂ i > 0`, all rates different from city to city, no further condition. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field (admissible (Fin n)) (infected (Fin n)) (diseaseFree (Fin n)) P.R0

end SIRS.ImmuneStages
