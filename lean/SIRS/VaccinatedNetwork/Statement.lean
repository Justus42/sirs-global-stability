module

public import SIRS.TwoStage.Statement

@[expose] public section

/-!
# Two infectious stages and vaccination in a network of cities: the target statement

Only definitions and two statements. Both are proved in `SIRS/VaccinatedNetwork/Main.lean`. The model is
the one of `SIRS/TwoStage/Statement.lean` with vaccination of the susceptible at the rate `ν i`:

  `x i' = μ i * (1 - x i) + δ i * z i - ν i * x i - x i * ∑ j, (WA i j * a j + WI i j * y j)`
  `a i' = x i * ∑ j, (WA i j * a j + WI i j * y j) - (α i + κ i + μ i) * a i`
  `y i' = α i * a i - (γ i + μ i) * y i`
  `z i' = κ i * a i + γ i * y i + ν i * x i - (δ i + μ i) * z i`

For one city this is the model of `SIRS/VaccinatedStages/Statement.lean` (Conjecture 15 of
arXiv 2109.05122).

`NetworkTheorem` is the theorem of `verallgemeinerung/impfung-netz-langsam/SATZ.md`, section 2, for
cities that satisfy (d) or (e). The older conditions of `verallgemeinerung/impfung-netz/SATZ.md`, which
section 2 also admits, are **not** included. `RatesTheorem` is the version in which the conditions
involve only the rates, (d) or (e').

**The conditions are needed for the proof.** Therefore these statements do not contain two older theorems
as special cases: `TwoStage.thresholdTheorem` (no vaccination, `κ ≤ γ`, immunity of any duration) and
`VaccinatedStages.conjecture15` (one city, all rates). Newborns are not vaccinated in this model.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

/-- The rates of `SIRS/TwoStage/Statement.lean` and the vaccination rates. -/
structure Params (ι : Type*) extends TwoStage.Params ι where
  /-- Vaccination rates of the susceptible. -/
  ν : ι → ℝ

/-- A state `(a, y, z)`; `s.x i = 1 - s.a i - s.y i - s.z i`. -/
abbrev State (ι : Type*) := Latency.State ι

variable {ι : Type*}

namespace Params

/-- The basic assumptions: `α i`, `γ i + μ i` and `δ i + μ i` are positive, all other rates nonnegative, and the
network is irreducible. For one city, irreducible means that `WA + WI` is positive. Lifelong immunity,
`δ i = 0`, is allowed if there are births. -/
structure Basic (P : Params ι) : Prop where
  WA_nonneg : ∀ i j, 0 ≤ P.WA i j
  WI_nonneg : ∀ i j, 0 ≤ P.WI i j
  irreducible : (P.WA + P.WI).IsIrreducible
  α_pos : ∀ i, 0 < P.α i
  κ_nonneg : ∀ i, 0 ≤ P.κ i
  γ_nonneg : ∀ i, 0 ≤ P.γ i
  δ_nonneg : ∀ i, 0 ≤ P.δ i
  ν_nonneg : ∀ i, 0 ≤ P.ν i
  μ_nonneg : ∀ i, 0 ≤ P.μ i
  γμ_pos : ∀ i, 0 < P.γ i + P.μ i
  δμ_pos : ∀ i, 0 < P.δ i + P.μ i

/-- The standing assumptions of the first theorems: in addition, `δ i` is positive, so immunity does not last
for life. -/
structure Valid (P : Params ι) : Prop extends Basic P where
  δ_pos : ∀ i, 0 < P.δ i
  δ_nonneg := fun i => (δ_pos i).le
  δμ_pos := fun i => add_pos_of_pos_of_nonneg (δ_pos i) (μ_nonneg i)

/-- The fraction of susceptible people in city `i` without infection. -/
noncomputable def x₀ (P : Params ι) (i : ι) : ℝ := (P.δ i + P.μ i) / (P.δ i + P.μ i + P.ν i)

/-- The next-generation matrix: the infections in city `i`, where the fraction `x₀ i` is susceptible,
caused by one newly infected person of city `j`. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.x₀ i * (P.WA i j / (P.α j + P.κ j + P.μ j)
    + P.WI i j * P.α j / ((P.α j + P.κ j + P.μ j) * (P.γ j + P.μ j)))

/-- The rate of recovery from the whole infection: `1 / Γ i` is the mean duration of an infection. -/
noncomputable def Γ (P : Params ι) (i : ι) : ℝ :=
  (P.γ i + P.μ i) * (P.α i + P.κ i + P.μ i) / (P.α i + P.γ i + P.μ i)

/-- The number `Λ i`. -/
noncomputable def Λ (P : Params ι) (i : ι) : ℝ :=
  P.δ i * (P.γ i - P.κ i) / (P.Γ i * min (P.α i + P.κ i + P.μ i) (P.γ i + P.μ i))

/-- **Condition (d).** Recovery from the second stage is at least as fast as from the first one, and
immunity does not last too short. -/
def CondD (P : Params ι) (i : ι) : Prop :=
  P.κ i ≤ P.γ i ∧
  P.δ i * (P.γ i - P.κ i) ≤ P.Γ i * min (P.α i + P.κ i + P.μ i) (P.γ i + P.μ i) ∧
  (P.Γ i < P.ν i + P.μ i → P.δ i ≤ P.Γ i)

/-- The number `n` of condition (e). -/
noncomputable def nE (P : Params ι) (i : ι) (ξ : ℝ) : ℝ :=
  (P.ν i + P.μ i) * (P.Γ i + P.δ i) * ξ / (P.Γ i * (P.ν i + P.μ i + P.δ i) * (1 - ξ))

/-- The number `Ξ` of condition (e). -/
noncomputable def ΞE (P : Params ι) (i : ι) (ξ : ℝ) : ℝ :=
  P.Λ i ^ 2 * (1 - ξ) / (1 + P.δ i / P.Γ i) ^ 2

/-- **Condition (e)**, for vaccination that is not faster than recovery. Here `ξ` is the fraction of
susceptible people at the equilibrium with infection, divided by the one without infection. -/
def CondE (P : Params ι) (i : ι) (ξ : ℝ) : Prop :=
  P.κ i ≤ P.γ i ∧ P.ν i + P.μ i ≤ P.Γ i ∧
  P.ΞE i ξ ≤ 2 - (1 + P.nE i ξ) * (1 - ξ) ∧
  P.Λ i * P.δ i * ξ / (P.ν i + P.μ i + P.δ i)
    ≤ P.δ i / P.Γ i * ((1 + P.nE i ξ) * (1 - ξ)) + √((1 + 2 * P.nE i ξ) * (1 - P.ΞE i ξ / 2))

/-- **Condition (e')**, which involves only the rates. -/
def CondE' (P : Params ι) (i : ι) : Prop :=
  P.κ i ≤ P.γ i ∧ P.ν i + P.μ i ≤ P.Γ i ∧ P.Λ i ≤ 1 + P.δ i / P.Γ i ∧
  P.δ i ^ 2 * (P.Γ i + P.δ i)
    ≤ 4 * P.Γ i * (P.ν i + P.μ i) * (P.ν i + P.μ i + P.δ i)

variable [Fintype ι]

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.κ i * s.a i + P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μ i) * s.z i

/-- The vector field of the model. Vaccination does not change the equations for `a` and `y`. -/
def field (P : Params ι) (s : State ι) : State ι :=
  (P.toParams.da s, P.toParams.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

/-- Check of the definitions: the equation for `x i = 1 - a i - y i - z i` is the intended one. -/
theorem dx_eq (P : Params ι) (s : State ι) (i : ι) :
    -(P.toParams.da s i + P.toParams.dy s i + P.dz s i)
      = P.μ i * (1 - s.x i) + P.δ i * s.z i - P.ν i * s.x i - s.x i * P.toParams.force s i := by
  simp only [TwoStage.Params.da, TwoStage.Params.dy, dz, Latency.State.x]; ring

/-- Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible. -/
def HasSolutions (P : Params ι) : Prop :=
  ∀ s ∈ admissible ι, ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧
    (∀ t, 0 ≤ t → u t ∈ admissible ι) ∧
    ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t

/-- `e` is an admissible equilibrium with infection. "With infection" is `TwoStage.Params.infected`:
somebody can still infect others. -/
def IsEndemic (P : Params ι) (e : State ι) : Prop :=
  e ∈ admissible ι ∧ e ∈ P.toParams.infected ∧ P.field e = 0

/-- `e` is the only admissible equilibrium with infection, it is stable, and every solution that starts
in an admissible state with infection converges to it. -/
def GloballyStable (P : Params ι) (e : State ι) : Prop :=
  (∀ e', P.IsEndemic e' → e' = e) ∧ StableIn P.field (admissible ι) e ∧
    ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ P.toParams.infected →
      Tendsto u atTop (𝓝 e)

end Params

/-- **The target.** Any number of cities, all rates may differ between the cities. If `1 < R0`, there is
an equilibrium with infection, and if every city satisfies (d) or (e) there, it is globally stable.
Different cities may satisfy different conditions. -/
def NetworkTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → P.HasSolutions ∧
    (1 < P.R0 → (∃ e, P.IsEndemic e) ∧
      ∀ e, P.IsEndemic e → (∀ i, P.CondD i ∨ P.CondE i (e.x i / P.x₀ i)) → P.GloballyStable e)

/-- **The target, with conditions on the rates alone.** -/
def RatesTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → (∀ i, P.CondD i ∨ P.CondE' i) → 1 < P.R0 →
    ∃ e, P.IsEndemic e ∧ P.GloballyStable e

end SIRS.VaccinatedNetwork
