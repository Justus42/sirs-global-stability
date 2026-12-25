module

public import SIRS.ImmuneStages.Statement

@[expose] public section

/-!
# The threshold statement with two states of protection

Only definitions and one statement. After recovery a person is in a first state of protection `z₁`.
From there he or she either becomes susceptible at once, with rate `ε i`, or changes to a second
state of protection `z₂`, with rate `δ₁ i`; from the second state one becomes susceptible with rate
`δ₂ i`. For cities `i` with fractions `x i` (susceptible), `y i` (infected), `z₁ i`, `z₂ i`
(protected), all with sum `1`:

  `x i'  = ε i * z₁ i + δ₂ i * z₂ i - x i * ∑ j, W i j * y j`
  `y i'  = x i * ∑ j, W i j * y j - γ i * y i`
  `z₁ i' = γ i * y i - (δ₁ i + ε i) * z₁ i`
  `z₂ i' = δ₁ i * z₁ i - δ₂ i * z₂ i`

There are no births and deaths. The risk of losing the protection grows with the time since recovery
if `ε i < δ₂ i` (protection that holds at first and wanes later), is constant if `ε i = δ₂ i`, and
falls if `δ₂ i < ε i`. All three cases are allowed, also mixed from city to city. For `ε = 0` this
is the model with two stages of immunity of `SIRS/ImmuneStages/Statement.lean`.

The type `ImmuneStages.State` of states `(y, z₁, z₂)`, with `x` defined as `1 - y - z₁ - z₂`, the
set `ImmuneStages.admissible` of states with nonnegative fractions, the set `ImmuneStages.infected`
of states with `y i ≠ 0` for some `i`, and the state `ImmuneStages.diseaseFree`
(`y = z₁ = z₂ = 0`) are those of that file. `ThresholdLaw`, "the whole threshold behaviour", is
defined in `SIRS/Demography/Statement.lean`. The proof is `LateWaning.thresholdTheorem` in
`SIRS/LateWaning/Main.lean`.
-/

open Set Filter Topology

namespace SIRS.LateWaning

open ImmuneStages (admissible infected diseaseFree)

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i`. -/
  W : Matrix ι ι ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates at which people in the first state of protection become susceptible again. -/
  ε : ι → ℝ
  /-- Rates of the transition from the first to the second state of protection. -/
  δ₁ : ι → ℝ
  /-- Rates at which people in the second state of protection become susceptible again. -/
  δ₂ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ₁ i`, `δ₂ i` are
positive, all `ε i` are nonnegative. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  γ_pos : ∀ i, 0 < P.γ i
  ε_nonneg : ∀ i, 0 ≤ P.ε i
  δ₁_pos : ∀ i, 0 < P.δ₁ i
  δ₂_pos : ∀ i, 0 < P.δ₂ i

/-- A state `(y, z₁, z₂)`: the infected fraction and the two protected fractions of every city. As
in the model with two stages of immunity, `s.x i = 1 - s.y i - s.z₁ i - s.z₂ i`. -/
abbrev State (ι : Type*) := ImmuneStages.State ι

variable {ι : Type*}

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
  P.γ i * s.y i - (P.δ₁ i + P.ε i) * s.z₁ i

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
      = P.ε i * s.z₁ i + P.δ₂ i * s.z₂ i - s.x i * ∑ j, P.W i j * s.y j := by
  simp only [dy, dz₁, dz₂]; ring

end Params

/-- **The threshold theorem with two states of protection**: any number of cities, `W` nonnegative
and irreducible, `γ i, δ₁ i, δ₂ i > 0`, `ε i ≥ 0`, all rates different from city to city, no further
condition. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field (admissible (Fin n)) (infected (Fin n)) (diseaseFree (Fin n)) P.R0

end SIRS.LateWaning
