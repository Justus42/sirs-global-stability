module

public import SIRS.Demography.Statement

@[expose] public section

/-!
# One threshold statement for the network SIRS model with births, deaths, vaccination, saturation

This file contains definitions and one statement, no proofs of substance. The model:

  `x i' = μS i * (1 - x i) - ν i * x i + δ i * z i - x i * ∑ j, W i j * g i j (y j)`
  `y i' = x i * ∑ j, W i j * g i j (y j) - (γ i + μI i) * y i`
  `z i' = γ i * y i + ν i * x i - (δ i + μR i) * z i`

`x i`, `y i`, `z i` are the numbers of susceptible, infected and immune people in city `i`, measured in
units of the normal size of the city. People are born susceptible at the constant rate `μS i`.
Susceptible, infected and immune people die at the rates `μS i`, `μI i`, `μR i`, so the disease may kill
and the size of a city may change. Susceptible people are vaccinated at the rate `ν i`. The function
`g i j` describes how the infection of city `i` by city `j` saturates.

`ThresholdLaw` ("the whole threshold behaviour") is defined in `SIRS/Demography/Statement.lean`. The
proof of `ThresholdTheorem` is `Unified.thresholdTheorem` in `SIRS/Unified/Main.lean`.
-/

open Set Filter Topology

namespace SIRS.Unified

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i` while few people are infected. -/
  W : Matrix ι ι ℝ
  /-- `g i j y` is the infectiousness of city `j` for city `i` when `y` people are infected in `j`. -/
  g : ι → ι → ℝ → ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ
  /-- Vaccination rates of the susceptible. -/
  ν : ι → ℝ
  /-- Death rates of the susceptible; also the birth rates. -/
  μS : ι → ℝ
  /-- Death rates of the infected. -/
  μI : ι → ℝ
  /-- Death rates of the immune. -/
  μR : ι → ℝ

/-- **Saturation.** The infectiousness `g y` grows with the number `y` of infected people, but at most
in proportion to it: `g` increases and `g y / y` decreases (both need not be strict). `slope` says
that the initial slope is finite and positive, so `√y` is excluded; the value `1` only fixes the unit.
Examples are `g y = y` and `g y = y / (1 + |y|)`.

`lipschitz` matters only for `y < 0`, which never occurs in the model; for `y ≥ 0` it follows from the
other conditions. -/
structure IsSaturating (g : ℝ → ℝ) : Prop where
  zero : g 0 = 0
  increasing : MonotoneOn g (Ici 0)
  ratio_decreasing : AntitoneOn (fun y => g y / y) (Ioi 0)
  slope : Tendsto (fun y => g y / y) (𝓝[>] 0) (𝓝 1)
  lipschitz : LocallyLipschitz g

/-- The standing assumptions. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  saturating : ∀ i j, IsSaturating (P.g i j)
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i
  ν_nonneg : ∀ i, 0 ≤ P.ν i
  μS_nonneg : ∀ i, 0 ≤ P.μS i
  /-- The infected and the immune die at least as fast as the susceptible. -/
  μS_le_μI : ∀ i, P.μS i ≤ P.μI i
  μS_le_μR : ∀ i, P.μS i ≤ P.μR i
  /-- Only where vaccination is faster than recovery: the immune die at most as fast as the infected. -/
  μR_le_μI : ∀ i, P.γ i < P.ν i → P.μR i ≤ P.μI i
  /-- A city without births is closed: nobody dies there either. -/
  closed : ∀ i, P.μS i = 0 → P.μI i = 0 ∧ P.μR i = 0

/-- A state `(x, y, z)`: susceptible, infected and immune people of every city. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

/-- Susceptible people. -/
def State.x (s : State ι) : ι → ℝ := s.1

/-- Infected people. -/
def State.y (s : State ι) : ι → ℝ := s.2.1

/-- Immune people. -/
def State.z (s : State ι) : ι → ℝ := s.2.2

/-- States with infection in at least one city. -/
def infected (ι : Type*) : Set (State ι) := {s | ∃ i, s.y i ≠ 0}

namespace Params

/-- Admissible states: no number is negative, and a closed city has its normal size `1`. -/
def admissible (P : Params ι) : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i ∧ (P.μS i = 0 → s.x i + s.y i + s.z i = 1)}

/-- The number of susceptible people in city `i` without infection (vaccination keeps it below `1`). -/
noncomputable def x₀ (P : Params ι) (i : ι) : ℝ :=
  if P.μS i = 0 then P.δ i / (P.δ i + P.ν i)
  else P.μS i * (P.δ i + P.μR i) / (P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i)

/-- The disease-free state: nobody is infected, and the immune are the vaccinated. -/
noncomputable def diseaseFree (P : Params ι) : State ι :=
  (P.x₀, 0, fun i => P.ν i * P.x₀ i / (P.δ i + P.μR i))

/-- The next-generation matrix: the number of people in city `i` infected by one infected person of city
`j` during the mean duration `1 / (γ j + μI j)` of an infection. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.x₀ i * P.W i j / (P.γ j + P.μI j)

variable [Fintype ι]

/-- New infections in city `i` per unit of time. -/
def newInfections (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * P.g i j (s.y j)

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι :=
  (fun i => P.μS i * (1 - s.x i) - P.ν i * s.x i + P.δ i * s.z i - P.newInfections s i,
    fun i => P.newInfections s i - (P.γ i + P.μI i) * s.y i,
    fun i => P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μR i) * s.z i)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

end Params

/-- **The threshold theorem**: any number of cities, all rates may differ between the cities. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field P.admissible (infected (Fin n)) P.diseaseFree P.R0

end SIRS.Unified
