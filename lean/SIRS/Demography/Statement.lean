module

public import SIRS.Model

@[expose] public section

/-!
# The threshold statement with births and deaths

This file contains definitions and one statement, no proofs of substance. It has two parts.

* `ThresholdLaw`: what "the whole threshold behaviour" means, for any model `s' = F s`.
* `Demography`: the network SIRS model with a birth and death rate `μ i ≥ 0` in every city,

    `x i' = μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j`
    `y i' = x i * ∑ j, W i j * y j - (γ i + μ i) * y i`
    `z i' = γ i * y i - (δ i + μ i) * z i`

  Everybody is born susceptible, and the disease does not kill. For `μ = 0` this is the model of
  `SIRS/Model.lean`.

As there, a state stores `y` and `z`, and `x` is defined as `1 - y - z`. The proof is
`Demography.thresholdTheorem` in `SIRS/Demography/Main.lean`.
-/

open Set Filter Topology

namespace SIRS

/-! ### Threshold behaviour of a model `s' = F s` -/

section ThresholdLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u` solves `u' = F u` for all times `t ≥ 0` (one-sided derivative at `t = 0`). -/
def Solves (F : E → E) (u : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt u (F (u t)) (Ici 0) t

/-- **Lyapunov stability** of the state `e` among the admissible states `Adm`: solutions that start
close enough to `e` stay as close to `e` as desired for all times `t ≥ 0`. -/
def StableIn (F : E → E) (Adm : Set E) (e : E) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → dist (u 0) e < η →
    ∀ t, 0 ≤ t → dist (u t) e < ε

/-- **The full threshold behaviour** of the model `s' = F s` with admissible states `Adm`, states
with infection `Inf`, disease-free state `free` and basic reproduction number `R0`.

* Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
* If `R0 ≤ 1`, there is no admissible equilibrium with infection, the disease-free state is stable,
  and every admissible solution converges to it.
* If `1 < R0`, there is exactly one admissible equilibrium `e` with infection; it is stable, and
  every admissible solution with infection at time `0` converges to it. The disease-free state is
  not stable, and only the solutions without infection at time `0` converge to it. -/
def ThresholdLaw (F : E → E) (Adm Inf : Set E) (free : E) (R0 : ENNReal) : Prop :=
  (∀ s ∈ Adm, ∃ u : ℝ → E, u 0 = s ∧ Solves F u ∧ (∀ t, 0 ≤ t → u t ∈ Adm) ∧
    ∀ v : ℝ → E, v 0 = s → Solves F v → ∀ t, 0 ≤ t → v t = u t) ∧
  (R0 ≤ 1 →
    (∀ e ∈ Adm, e ∈ Inf → F e ≠ 0) ∧ StableIn F Adm free ∧
      ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → Tendsto u atTop (𝓝 free)) ∧
  (1 < R0 →
    ¬ StableIn F Adm free ∧
    (∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∉ Inf → Tendsto u atTop (𝓝 free)) ∧
    ∃ e ∈ Adm, e ∈ Inf ∧ F e = 0 ∧ (∀ e' ∈ Adm, e' ∈ Inf → F e' = 0 → e' = e) ∧
      StableIn F Adm e ∧
      ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∈ Inf → Tendsto u atTop (𝓝 e))

end ThresholdLaw

/-! ### The SIRS model with births and deaths -/

namespace Demography

/-- The rates: those of the SIRS model (`W`, `γ`, `δ`) and the birth and death rates `μ`. -/
structure Params (ι : Type*) extends SIRS.Params ι where
  /-- Birth rate, equal to the death rate. -/
  μ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ i` are positive, all
`μ i` are nonnegative. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  rates : P.toParams.Valid
  μ_nonneg : ∀ i, 0 ≤ P.μ i

variable {ι : Type*}

/-- Admissible states: all fractions `x i`, `y i`, `z i` are nonnegative (their sum is `1`). -/
def admissible (ι : Type*) : Set (State ι) := {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i}

/-- States with infection in at least one city. -/
def infected (ι : Type*) : Set (State ι) := {s | ∃ i, s.y i ≠ 0}

/-- The disease-free state: nobody is infected or immune, so `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0)

namespace Params

/-- The next-generation matrix: `W i j` times the mean duration `1 / (γ j + μ j)` of an infection.
-/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.W i j / (P.γ j + P.μ j)

variable [Fintype ι]

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - (P.γ i + P.μ i) * s.y i

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - (P.δ i + P.μ i) * s.z i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

/-- Check of the definitions: the equation for `x i = 1 - y i - z i` is the intended one. -/
theorem dx_eq (P : Params ι) (s : State ι) (i : ι) :
    -(P.dy s i + P.dz s i)
      = P.μ i * (1 - s.x i) + P.δ i * s.z i - s.x i * ∑ j, P.W i j * s.y j := by
  simp only [dy, dz, State.x]; ring

end Params

/-- **The threshold theorem with births and deaths**: any number of cities, `W` nonnegative and
irreducible, `γ i, δ i > 0`, `μ i ≥ 0`, no further condition. -/
def ThresholdTheorem : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid →
    ThresholdLaw P.field (admissible (Fin n)) (infected (Fin n)) (diseaseFree (Fin n)) P.R0

end Demography

end SIRS
