module

public import SIRS.Demography.Statement

@[expose] public section

/-!
# The network theorem with deaths from the disease: the statement

Only definitions and two statements. The model is the one of `SIRS/VaccinatedNetwork/Statement.lean` with
three additional death rates per city, `dA i` in the first infectious stage, `dY i` in the second one and
`dZ i` among the immune, and with vaccination of a fraction `p i` of the newborn. For cities `i` with numbers
`x i` (susceptible), `a i`, `y i` (infected), `z i` (immune):

  `x i' = μ i * (1 - p i) - μ i * x i + δ i * z i - ν i * x i - x i * ∑ j, (WA i j * a j + WI i j * y j)`
  `a i' = x i * ∑ j, (WA i j * a j + WI i j * y j) - (α i + κ i + μ i + dA i) * a i`
  `y i' = α i * a i - (γ i + μ i + dY i) * y i`
  `z i' = μ i * p i + κ i * a i + γ i * y i + ν i * x i - (δ i + μ i + dZ i) * z i`

People are born at a constant rate. Those who are vaccinated at birth are immune, the others are susceptible. All
numbers are measured in units of the size that the city has if nobody dies from the additional causes. Then this
size is `1`, and the birth rate is `μ i`. The infection rates refer to numbers of people, not to fractions: `WA i j`
is a rate per infected person of city `j`, multiplied by the unit of city `j`. The size `x i + a i + y i + z i` of a
city may change, so a state has four numbers per city. The immune are both the recovered and the vaccinated, and
`dZ i` applies to both.

A city without births, `μ i = 0`, is closed: nobody dies there either, and its size is always `1`. Together with
`dA i = dY i = dZ i = 0` and `p i = 0` this is the earlier model.

Not covered by `FatalTheorem` are cities in which people die from the disease, immunity is lost, and one of the following
holds: nobody recovers from the second stage (`γ i = 0`); the susceptible are vaccinated and the immune die from the
additional causes; the susceptible are vaccinated, and both inequalities of (B) fail.

`ThresholdLaw`, "the whole threshold behaviour", is defined in `SIRS/Demography/Statement.lean`. The proof of
`FatalTheorem` and `UnconditionalTheorem` is in `SIRS/FatalNetwork/Main.lean`, and
`SIRS/FatalNetwork/SpecialCase.lean` derives `VaccinatedNetwork.EveryNetworkTheorem` from it.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

/-- The rates of a network of cities. -/
structure Params (ι : Type*) where
  /-- Infection rates caused by people in the first stage: `WA i j` from city `j` to city `i`. -/
  WA : Matrix ι ι ℝ
  /-- Infection rates caused by people in the second stage. -/
  WI : Matrix ι ι ℝ
  /-- Transition rates from the first to the second infectious stage. -/
  α : ι → ℝ
  /-- Recovery rates from the first stage. -/
  κ : ι → ℝ
  /-- Recovery rates from the second stage. -/
  γ : ι → ℝ
  /-- Rates of loss of immunity. -/
  δ : ι → ℝ
  /-- Vaccination rates of the susceptible. -/
  ν : ι → ℝ
  /-- Birth rates, and death rates without the disease. -/
  μ : ι → ℝ
  /-- The vaccinated fraction of the newborn. -/
  p : ι → ℝ
  /-- Additional death rates in the first infectious stage. -/
  dA : ι → ℝ
  /-- Additional death rates in the second infectious stage. -/
  dY : ι → ℝ
  /-- Additional death rates of the immune. -/
  dZ : ι → ℝ

/-- A state `(x, a, y, z)`: susceptible people, people in the first stage, in the second stage, and immune
people of every city. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

namespace State

/-- Susceptible people. -/
def x (s : State ι) : ι → ℝ := s.1

/-- Infected people in the first stage. -/
def a (s : State ι) : ι → ℝ := s.2.1

/-- Infected people in the second stage. -/
def y (s : State ι) : ι → ℝ := s.2.2.1

/-- Immune people. -/
def z (s : State ι) : ι → ℝ := s.2.2.2

end State

namespace Params

/-- The standing assumptions: `α i` and `γ i + μ i` are positive, all other rates are nonnegative, and infection
can spread, directly or in several steps, from every city to every other one (for one city: `WA + WI` is
positive). `δμ_pos` says that some people become susceptible: immunity is lost, or there are births and not all
newborn are vaccinated. In a city without births nobody dies, so the additional death rates are zero there. -/
structure Valid (P : Params ι) : Prop where
  WA_nonneg : ∀ i j, 0 ≤ P.WA i j
  WI_nonneg : ∀ i j, 0 ≤ P.WI i j
  irreducible : (P.WA + P.WI).IsIrreducible
  α_pos : ∀ i, 0 < P.α i
  κ_nonneg : ∀ i, 0 ≤ P.κ i
  γ_nonneg : ∀ i, 0 ≤ P.γ i
  δ_nonneg : ∀ i, 0 ≤ P.δ i
  ν_nonneg : ∀ i, 0 ≤ P.ν i
  μ_nonneg : ∀ i, 0 ≤ P.μ i
  p_nonneg : ∀ i, 0 ≤ P.p i
  p_le_one : ∀ i, P.p i ≤ 1
  dA_nonneg : ∀ i, 0 ≤ P.dA i
  dY_nonneg : ∀ i, 0 ≤ P.dY i
  dZ_nonneg : ∀ i, 0 ≤ P.dZ i
  γμ_pos : ∀ i, 0 < P.γ i + P.μ i
  δμ_pos : ∀ i, 0 < P.δ i + P.μ i * (1 - P.p i)
  closed : ∀ i, P.μ i = 0 → P.dA i = 0 ∧ P.dY i = 0 ∧ P.dZ i = 0

/-- **Condition (A)**: nobody dies from the disease in city `i`. The other rates are arbitrary. -/
def CondA (P : Params ι) (i : ι) : Prop := P.dA i = 0 ∧ P.dY i = 0 ∧ P.dZ i = 0

/-- **Condition (B)**. People recover from the second stage, and one of two things holds.

* The susceptible are not vaccinated in city `i` (the newborn may be). The other rates are arbitrary.
* The immune do not die from the additional causes, and one of the two inequalities holds. The first one holds, for
  example, if `κ i ≤ γ i` and `dA i ≤ dY i`, and also if `κ i = 0`. The second one holds, for example, if
  `δ i ≤ γ i + dY i`, so if immunity lasts longer on average than the second stage without natural deaths. -/
def CondB (P : Params ι) (i : ι) : Prop :=
  0 < P.γ i ∧ (P.ν i = 0 ∨ (P.dZ i = 0 ∧
    (P.κ i * (P.α i + P.κ i + P.dA i) ≤ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i ∨
      P.κ i * P.δ i ≤ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i)))

/-- **Condition (C)**: lifelong immunity in city `i`. The other rates are arbitrary. -/
def CondC (P : Params ι) (i : ι) : Prop := P.δ i = 0

/-- Admissible states: no number is negative, and a closed city has the size `1`. -/
def admissible (P : Params ι) : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.a i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i ∧
    (P.μ i = 0 → s.x i + s.a i + s.y i + s.z i = 1)}

/-- States with somebody who can still infect others: in some city there are people in the first stage, or
people in the second stage whose infection rate to at least one city is not zero. -/
def infected (P : Params ι) : Set (State ι) :=
  {s | ∃ i, s.a i ≠ 0 ∨ (s.y i ≠ 0 ∧ ∃ k, 0 < P.WI k i)}

/-- The number of susceptible people in city `i` without infection. -/
noncomputable def x₀ (P : Params ι) (i : ι) : ℝ :=
  if P.μ i = 0 then P.δ i / (P.δ i + P.ν i)
  else P.μ i * (P.δ i + P.μ i + P.dZ i - P.p i * (P.μ i + P.dZ i))
    / (P.μ i * (P.δ i + P.μ i + P.dZ i) + P.ν i * (P.μ i + P.dZ i))

/-- The state without infection. The immune are the vaccinated. -/
noncomputable def diseaseFree (P : Params ι) : State ι :=
  (P.x₀, 0, 0, fun i => (P.μ i * P.p i + P.ν i * P.x₀ i) / (P.δ i + P.μ i + P.dZ i))

/-- The next-generation matrix: the infections in city `i`, where `x₀ i` people are susceptible, caused by one
newly infected person of city `j`. The numbers are measured in the units of the two cities, which does not change the
spectral radius. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.x₀ i * (P.WA i j / (P.α j + P.κ j + P.μ j + P.dA j)
    + P.WI i j * P.α j / ((P.α j + P.κ j + P.μ j + P.dA j) * (P.γ j + P.μ j + P.dY j)))

variable [Fintype ι]

/-- The infection rate per susceptible person in city `i`. -/
def force (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  ∑ j, (P.WA i j * s.a j + P.WI i j * s.y j)

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι :=
  (fun i => P.μ i * (1 - P.p i) - P.μ i * s.x i + P.δ i * s.z i - P.ν i * s.x i - s.x i * P.force s i,
    fun i => s.x i * P.force s i - (P.α i + P.κ i + P.μ i + P.dA i) * s.a i,
    fun i => P.α i * s.a i - (P.γ i + P.μ i + P.dY i) * s.y i,
    fun i => P.μ i * P.p i + P.κ i * s.a i + P.γ i * s.y i + P.ν i * s.x i
      - (P.δ i + P.μ i + P.dZ i) * s.z i)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

end Params

/-- **The target: the whole threshold behaviour of a network in which the disease may kill**, if every city
satisfies (A), (B) or (C). Different cities may satisfy different conditions, and all rates may differ between
the cities. `ThresholdLaw` says: solutions exist and are unique; if `R0 ≤ 1`, the infection dies out from every
initial state, and if `1 < R0`, there is exactly one equilibrium with infection, it is stable, and all solutions
with infection at the beginning converge to it. -/
def FatalTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → (∀ i, P.CondA i ∨ P.CondB i ∨ P.CondC i) →
    ThresholdLaw P.field P.admissible P.infected P.diseaseFree P.R0

/-- **What holds without (A), (B), (C).**

* Solutions exist, are unique and stay admissible.
* If `R0 ≤ 1`, there is no equilibrium with infection. If in addition every city has no vaccination of the
  susceptible, or no additional deaths among the immune, or lifelong immunity, then the state without infection is
  stable, and all solutions converge to it. All cities with (A), (B) or (C) are of this kind.
* If `1 < R0`, there is exactly one equilibrium with infection. Whether it is stable is **not** part of this
  statement. The state without infection is not stable, and the solutions without infection at the beginning converge
  to it. -/
def UnconditionalTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    (∀ s ∈ P.admissible, ∃ u : ℝ → State (Fin n), u 0 = s ∧ Solves P.field u ∧
      (∀ t, 0 ≤ t → u t ∈ P.admissible) ∧
      ∀ v : ℝ → State (Fin n), v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t) ∧
    (P.R0 ≤ 1 →
      (∀ e ∈ P.admissible, e ∈ P.infected → P.field e ≠ 0) ∧
      ((∀ i, P.ν i = 0 ∨ P.dZ i = 0 ∨ P.δ i = 0) →
        StableIn P.field P.admissible P.diseaseFree ∧
        ∀ u : ℝ → State (Fin n), Solves P.field u → u 0 ∈ P.admissible →
          Tendsto u atTop (𝓝 P.diseaseFree))) ∧
    (1 < P.R0 →
      (∃! e, e ∈ P.admissible ∧ e ∈ P.infected ∧ P.field e = 0) ∧
      ¬ StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u : ℝ → State (Fin n), Solves P.field u → u 0 ∈ P.admissible → u 0 ∉ P.infected →
        Tendsto u atTop (𝓝 P.diseaseFree))

end SIRS.FatalNetwork
