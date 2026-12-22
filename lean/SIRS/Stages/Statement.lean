module

public import SIRS.Demography.Statement

@[expose] public section

/-!
# The threshold statement for infections with any number of stages

Only definitions, checks of the definitions, and one statement. Every city `i` has its own finite set
`κ i` of stages of infection. For fractions `x i` (susceptible), `I i q` (infected, in stage `q`) and
`z i` (immune), all with sum `1` in every city, the model is

  `x i'   = μ i * (1 - x i) + δ i * z i - J i`,      `J i = x i * ∑ j, ∑ q, W i j q * I j q`
  `I i q' = b i q * J i + ∑ p, T i p q * I i p - (r i + μ i + ∑ p, T i q p) * I i q`
  `z i'   = r i * ∑ q, I i q - (δ i + μ i) * z i`

* `W i j q`: rate at which people in stage `q` of city `j` infect people of city `i`; may be zero.
* `b i q`: fraction of the newly infected of city `i` that start in stage `q`.
* `T i p q`: rate of moving from stage `p` to stage `q`. Loops and branches are allowed.
* `r i`: rate of recovery, **the same from every stage** of city `i`.
* `δ i`, `μ i`: rate of loss of immunity; birth rate, equal to the death rate.

Everybody is born susceptible, and the disease does not kill. A state stores `I` and `z`, and `x` is
defined as `1 - ∑ q, I i q - z i`.

`ThresholdLaw`, "the whole threshold behaviour", is defined in `SIRS/Demography/Statement.lean`. The
proof is `Stages.thresholdTheorem` in `SIRS/Stages/Main.lean`.
-/

open Set Filter Topology

namespace SIRS.Stages

/-- The rates of the model. City `i` has the set `κ i` of stages. -/
structure Params {ι : Type*} (κ : ι → Type*) where
  /-- `W i j q` is the infection rate from stage `q` of city `j` to city `i`. -/
  W : (i j : ι) → κ j → ℝ
  /-- `b i q` is the fraction of the newly infected of city `i` that start in stage `q`. -/
  b : (i : ι) → κ i → ℝ
  /-- `T i p q` is the rate of moving from stage `p` to stage `q` in city `i`. -/
  T : (i : ι) → Matrix (κ i) (κ i) ℝ
  /-- Recovery rates, the same for all stages of a city. -/
  r : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ
  /-- Birth rates, equal to the death rates. -/
  μ : ι → ℝ

/-- A state `(I, z)`: the fractions of every stage of every city, and the immune fractions. -/
abbrev State {ι : Type*} (κ : ι → Type*) := ((i : ι) → κ i → ℝ) × (ι → ℝ)

variable {ι : Type*} {κ : ι → Type*}

namespace State

/-- Infected fractions, for every stage. -/
def I (s : State κ) : (i : ι) → κ i → ℝ := s.1

/-- Immune fractions. -/
def z (s : State κ) : ι → ℝ := s.2

variable [∀ i, Fintype (κ i)]

/-- Infected fractions, all stages together. -/
def N (s : State κ) (i : ι) : ℝ := ∑ q, s.I i q

/-- Susceptible fractions. -/
def x (s : State κ) (i : ι) : ℝ := 1 - s.N i - s.z i

end State

/-- The disease-free state: `x i = 1` in every city. -/
def diseaseFree (κ : ι → Type*) : State κ := (0, 0)

variable [∀ i, Fintype (κ i)]

/-- Admissible states: all fractions are nonnegative (their sum is `1` in every city). -/
def admissible (κ : ι → Type*) [∀ i, Fintype (κ i)] : Set (State κ) :=
  {s | ∀ i, 0 ≤ s.x i ∧ (∀ q, 0 ≤ s.I i q) ∧ 0 ≤ s.z i}

namespace Params

/-- Total rate of leaving stage `q` of city `i`: recovery, death, moving to another stage. (A rate
`T i q q` has no effect, because it is also counted as arriving in `q`.) -/
def outRate (P : Params κ) (i : ι) (q : κ i) : ℝ := P.r i + P.μ i + ∑ p, P.T i q p

/-! ### The basic reproduction number -/

section R0

variable [∀ i, DecidableEq (κ i)]

/-- `time i p q`: the expected total time in stage `q` that a person in stage `p` of city `i` still
has ahead. This is the matrix `(diag(outRate) - T)⁻¹`; see `Params.outRate_mul_time` in
`SIRS/Stages/Duration.lean` for the equation that characterizes these times. -/
noncomputable def time (P : Params κ) (i : ι) : Matrix (κ i) (κ i) ℝ :=
  (Matrix.diagonal (P.outRate i) - P.T i)⁻¹

/-- `offspring i j p`: the expected number of people of city `i` that a person in stage `p` of city
`j` will still infect, if everybody in city `i` is susceptible. -/
noncomputable def offspring (P : Params κ) (i j : ι) (p : κ j) : ℝ :=
  ∑ q, P.time j p q * P.W i j q

/-- The next-generation matrix: `nextGen i j` is the expected number of people of city `i` that a
newly infected person of city `j` will infect, if everybody in city `i` is susceptible. -/
noncomputable def nextGen (P : Params κ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ p, P.b j p * P.offspring i j p

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [Fintype ι] [DecidableEq ι] (P : Params κ) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

/-- States with infection: in some city there are people in a stage from which they can still infect
somebody, now or after moving to other stages. People in stages without this possibility do not
count, because they cannot start an epidemic. -/
def infected (P : Params κ) : Set (State κ) :=
  {s | ∃ (j : ι) (q : κ j), s.I j q ≠ 0 ∧ ∃ i, P.offspring i j q ≠ 0}

/-- The standing assumptions. All rates are nonnegative, `r i` and `δ i` are positive, the fractions
`b i q` sum to `1`, and the next-generation matrix is irreducible: the infection can get from every
city to every other one, possibly through further cities (for a single city: a newly infected person
can infect somebody). No condition on which stages can be reached or are infectious. -/
structure Valid (P : Params κ) : Prop where
  W_nonneg : ∀ i j q, 0 ≤ P.W i j q
  b_nonneg : ∀ i q, 0 ≤ P.b i q
  b_sum : ∀ i, ∑ q, P.b i q = 1
  T_nonneg : ∀ i p q, 0 ≤ P.T i p q
  r_pos : ∀ i, 0 < P.r i
  δ_pos : ∀ i, 0 < P.δ i
  μ_nonneg : ∀ i, 0 ≤ P.μ i
  irreducible : P.nextGen.IsIrreducible

end R0

/-! ### The equations -/

variable [Fintype ι]

/-- `J i`, the rate of new infections in city `i`. -/
def newInf (P : Params κ) (s : State κ) (i : ι) : ℝ := s.x i * ∑ j, ∑ q, P.W i j q * s.I j q

/-- Right-hand side of the equation for `I i q`. -/
def dI (P : Params κ) (s : State κ) (i : ι) (q : κ i) : ℝ :=
  P.b i q * P.newInf s i + ∑ p, P.T i p q * s.I i p - P.outRate i q * s.I i q

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params κ) (s : State κ) (i : ι) : ℝ := P.r i * s.N i - (P.δ i + P.μ i) * s.z i

/-- The vector field of the model. -/
def field (P : Params κ) (s : State κ) : State κ := (P.dI s, P.dz s)

/-- All stages together: infections come in at rate `J i`, and everybody leaves at the rate
`r i + μ i`. The stages do not matter. -/
theorem sum_dI (P : Params κ) (s : State κ) {i : ι} (hb : ∑ q, P.b i q = 1) :
    ∑ q, P.dI s i q = P.newInf s i - (P.r i + P.μ i) * s.N i := by
  simp only [dI, outRate, State.N, Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul,
    ← Finset.sum_mul, hb, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  ring

/-- Check of the definitions: the equation for `x i` is the intended one. -/
theorem dx_eq (P : Params κ) (s : State κ) {i : ι} (hb : ∑ q, P.b i q = 1) :
    -(∑ q, P.dI s i q + P.dz s i)
      = P.μ i * (1 - s.x i) + P.δ i * s.z i - P.newInf s i := by
  rw [P.sum_dI s hb]
  simp only [dz, State.x]; ring

end Params

/-- **The threshold theorem for any number of stages of infection**: any number of cities, any number
of stages in every city, any rates that satisfy `Params.Valid`. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℕ) (P : Params fun i => Fin (m i)), P.Valid →
    ThresholdLaw P.field (admissible _) P.infected (diseaseFree _) P.R0

end SIRS.Stages
