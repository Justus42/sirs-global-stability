module

public import SIRS.ImmuneStages.Statement

@[expose] public section

/-!
# The threshold statement with two stages of immunity, births and deaths

Only definitions and one statement. It is the model of `SIRS/ImmuneStages/Statement.lean` with a birth
and death rate `μ i ≥ 0` in every city. For cities `i` with fractions `x i` (susceptible), `y i`
(infected), `z₁ i`, `z₂ i` (first and second stage of immunity), all with sum `1`:

  `x i'  = μ i * (1 - x i) + δ₂ i * z₂ i - x i * ∑ j, W i j * y j`
  `y i'  = x i * ∑ j, W i j * y j - (γ i + μ i) * y i`
  `z₁ i' = γ i * y i - (δ₁ i + μ i) * z₁ i`
  `z₂ i' = δ₁ i * z₁ i - (δ₂ i + μ i) * z₂ i`

Everybody is born susceptible, the disease does not kill, and births and deaths have the same rate, so
the size of a city does not change. Cities with and without births may be mixed. In a city with births
`δ₂ i = 0` is allowed: there, whoever reaches the second stage stays immune for life.

States, admissible states, states with infection and the disease-free state are those of
`SIRS/ImmuneStages/Statement.lean`: a state stores `y`, `z₁` and `z₂`, and `x` is defined as
`1 - y - z₁ - z₂`. `ThresholdLaw`, "the whole threshold behaviour", is defined in
`SIRS/Demography/Statement.lean`.
-/

open Set Filter Topology

namespace SIRS.ImmuneBirths

/-- A state `(y, z₁, z₂)`, the same as without births and deaths. -/
abbrev State (ι : Type*) := ImmuneStages.State ι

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
  /-- Birth rates, equal to the death rates. -/
  μ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ₁ i` are positive, all
`δ₂ i`, `μ i` are nonnegative, and in no city both of them are zero. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  γ_pos : ∀ i, 0 < P.γ i
  δ₁_pos : ∀ i, 0 < P.δ₁ i
  δ₂_nonneg : ∀ i, 0 ≤ P.δ₂ i
  μ_nonneg : ∀ i, 0 ≤ P.μ i
  δ₂μ_pos : ∀ i, 0 < P.δ₂ i + P.μ i

variable {ι : Type*}

namespace Params

/-- The next-generation matrix: the number of infections in city `i` caused by one infected person of
city `j` while everybody is susceptible, that is `W i j` times the mean duration `1 / (γ j + μ j)` of
an infection. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.W i j / (P.γ j + P.μ j)

variable [Fintype ι]

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - (P.γ i + P.μ i) * s.y i

/-- Right-hand side of the equation for `z₁ i`. -/
def dz₁ (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - (P.δ₁ i + P.μ i) * s.z₁ i

/-- Right-hand side of the equation for `z₂ i`. -/
def dz₂ (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.δ₁ i * s.z₁ i - (P.δ₂ i + P.μ i) * s.z₂ i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.dy s, P.dz₁ s, P.dz₂ s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

/-- Check of the definitions: the equation for `x i = 1 - y i - z₁ i - z₂ i` is the intended one. -/
theorem dx_eq (P : Params ι) (s : State ι) (i : ι) :
    -(P.dy s i + P.dz₁ s i + P.dz₂ s i)
      = P.μ i * (1 - s.x i) + P.δ₂ i * s.z₂ i - s.x i * ∑ j, P.W i j * s.y j := by
  simp only [dy, dz₁, dz₂, ImmuneStages.State.x]; ring

end Params

/-- **The threshold theorem with two stages of immunity, births and deaths**: any number of cities, `W`
nonnegative and irreducible, `γ i, δ₁ i > 0`, `δ₂ i, μ i ≥ 0`, `δ₂ i + μ i > 0`, all rates different
from city to city, no further condition. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field (ImmuneStages.admissible (Fin n)) (ImmuneStages.infected (Fin n))
      (ImmuneStages.diseaseFree (Fin n)) P.R0

end SIRS.ImmuneBirths
