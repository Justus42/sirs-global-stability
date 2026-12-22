module

public import Mathlib

/-!
# The threshold theorem for the network SIRS epidemic model

**The model.** There are `n` cities. In city `i`, `x i` is the fraction of people who can be infected
(susceptible), `y i` the fraction who are infected, and `z i` the fraction who are immune, so
`x i + y i + z i = 1`. People recover at rate `γ i` and lose their immunity at rate `δ i`. The number
`W i j ≥ 0` says how strongly infected people in city `j` infect people in city `i`:

  `x i' = δ i * z i - x i * ∑ j, W i j * y j`
  `y i' = x i * ∑ j, W i j * y j - γ i * y i`
  `z i' = γ i * y i - δ i * z i`

**The assumptions.** All rates `γ i`, `δ i` are positive, and `W` is irreducible: the infection can
travel from every city to every other one, possibly through other cities. `W` need not be symmetric.

**The results.** `R0` is the spectral radius of `diag(γ)⁻¹ * W`.

* `SIRS.threshold`: if `R0 ≤ 1`, the disease dies out from every start. If `1 < R0`, there is exactly
  one state in which the disease persists, and every start with at least one infected city converges
  to it. In both cases the limit is also stable: a small disturbance stays small.
* `SIRS.lyapunov_function`: for `1 < R0` the convergence is explained by one explicit function `V`,
  which is positive away from the equilibrium and strictly decreases along every solution.

**What was known.** The model in this form is due to Gatti and Como (arXiv:2604.21065v2). They prove the
case `R0 ≤ 1` (their Theorem 2) and, for `1 < R0`, that the endemic equilibrium exists, is unique and is
locally stable (Corollary 1, Theorem 3). That *every* start with an infection converges to it is what
they conjecture from simulations, and prove for `W` of rank one with equal recovery rates.

**How the state is stored.** A state consists of `y` and `z`. The fraction `x` is defined as `1 - y - z`,
so that `x + y + z = 1` holds by definition, and the equation for `x` follows from the other two.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS

/-! ## The model -/

/-- The rates of a network SIRS model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i`. -/
  W : Matrix ι ι ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ i` are positive.

Mathlib's `Matrix.IsIrreducible` contains nonnegativity and asks for a path of positive length between
any two cities. For a single city it means `0 < W`. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i

/-- A state `(y, z)`: infected and immune fractions of every city. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ)

namespace State

variable {ι : Type*}

/-- Infected fractions. -/
def y (s : State ι) : ι → ℝ := s.1

/-- Immune fractions. -/
def z (s : State ι) : ι → ℝ := s.2

/-- Susceptible fractions: everybody who is neither infected nor immune. -/
def x (s : State ι) (i : ι) : ℝ := 1 - s.y i - s.z i

/-- All fractions are nonnegative. Since `x + y + z = 1`, they then lie between `0` and `1`. -/
structure Admissible (s : State ι) : Prop where
  x_nonneg : ∀ i, 0 ≤ s.x i
  y_nonneg : ∀ i, 0 ≤ s.y i
  z_nonneg : ∀ i, 0 ≤ s.z i

end State

variable {ι : Type*}

/-- The disease-free state: nobody is infected or immune, so `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0)

variable [Fintype ι]

namespace Params

/-- Right-hand side of the equation for `y i`: new infections minus recoveries. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - P.γ i * s.y i

/-- Right-hand side of the equation for `z i`: recoveries minus losses of immunity. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - P.δ i * s.z i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of `diag(γ)⁻¹ * W`, the largest absolute value
of a complex eigenvalue. Its type `ENNReal` is the interval `[0, ∞]`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ ((Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map (algebraMap ℝ ℂ))

/-- `u` solves the model for all times `t ≥ 0` (one-sided derivative at `t = 0`). -/
def IsSolution (P : Params ι) (u : ℝ → State ι) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt u (P.field (u t)) (Ici 0) t

/-- An endemic equilibrium: an admissible state that does not change in time and in which at least one
city is infected. -/
structure IsEndemic (P : Params ι) (e : State ι) : Prop where
  admissible : e.Admissible
  y_ne_zero : e.y ≠ 0
  stationary : P.field e = 0

end Params

/-- **Stability** of the state `e` in the sense of Lyapunov, among admissible states: solutions that
start close enough to `e` stay as close to `e` as desired for all times `t ≥ 0`. The distance of two
states is the largest difference of a fraction `y i` or `z i`. -/
def LyapunovStable (P : Params ι) (e : State ι) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ u : ℝ → State ι, P.IsSolution u → (u 0).Admissible → dist (u 0) e < η →
    ∀ t, 0 ≤ t → dist (u t) e < ε

/-! ## The function `V` -/

/-- With weights `c` and equilibrium `e = (x*, y*, z*)`, the function is

  `V = ∑ i, c i * [ (x i - x* i - x* i * log (x i / x* i)) + (y i - y* i - y* i * log (y i / y* i))
                    + y* i * (z i * log (z i / z* i) - z i + z* i) ]`.

It is used only where all `x i`, `y i`, `z i` are positive. -/
noncomputable def entropyV (c : ι → ℝ) (e s : State ι) : ℝ :=
  ∑ i, c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
    + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
    + e.y i * (s.z i * Real.log (s.z i / e.z i) - s.z i + e.z i))

/-! ## The results -/

/-- **The threshold theorem.** Any number `n` of cities, `W` nonnegative and irreducible, all recovery
rates and all rates of immunity loss positive, no further condition.

1. Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
2. If `R0 ≤ 1`, there is no endemic equilibrium, the disease-free state is stable, and every solution
   converges to it.
3. If `1 < R0`, the disease-free state is not stable, and the solutions without any infection at time
   `0` converge to it. There is exactly one endemic equilibrium `e`. It is stable, and every solution
   with at least one infected city at time `0` converges to it.

"Solution" means a solution with an admissible start. For `n = 0` the statement is trivial. -/
theorem threshold (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) :
    (∀ s : State (Fin n), s.Admissible →
      ∃ u : ℝ → State (Fin n), u 0 = s ∧ P.IsSolution u ∧ (∀ t, 0 ≤ t → (u t).Admissible) ∧
        ∀ v : ℝ → State (Fin n), v 0 = s → P.IsSolution v → ∀ t, 0 ≤ t → v t = u t) ∧
    (P.R0 ≤ 1 →
      (∀ e, ¬ P.IsEndemic e) ∧ LyapunovStable P (diseaseFree (Fin n)) ∧
        ∀ u : ℝ → State (Fin n), P.IsSolution u → (u 0).Admissible →
          Tendsto u atTop (𝓝 (diseaseFree (Fin n)))) ∧
    (1 < P.R0 →
      ¬ LyapunovStable P (diseaseFree (Fin n)) ∧
      (∀ u : ℝ → State (Fin n), P.IsSolution u → (u 0).Admissible → (u 0).y = 0 →
        Tendsto u atTop (𝓝 (diseaseFree (Fin n)))) ∧
      ∃ e : State (Fin n), P.IsEndemic e ∧ (∀ e', P.IsEndemic e' → e' = e) ∧ LyapunovStable P e ∧
        ∀ u : ℝ → State (Fin n), P.IsSolution u → (u 0).Admissible → (u 0).y ≠ 0 →
          Tendsto u atTop (𝓝 e)) := by
  sorry

/-- **The function `V` strictly decreases.** For every endemic equilibrium `e` there are positive
weights `c`, which depend on the rates and on `e` but not on the solution, such that

* `V` is zero at `e` and positive at every other state with positive fractions;
* along every solution with at least one infected city at time `0`, all fractions are positive at every
  time `t > 0`, and the derivative of `V` is negative whenever the solution is not at `e`. -/
theorem lyapunov_function (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) (e : State (Fin n))
    (he : P.IsEndemic e) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ entropyV c e e = 0 ∧
      (∀ s : State (Fin n), (∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i) → s ≠ e → 0 < entropyV c e s) ∧
      ∀ u : ℝ → State (Fin n), P.IsSolution u → (u 0).Admissible → (u 0).y ≠ 0 →
        ∀ t, 0 < t → (∀ i, 0 < (u t).x i ∧ 0 < (u t).y i ∧ 0 < (u t).z i) ∧
          (u t ≠ e → ∃ d < 0, HasDerivAt (fun τ => entropyV c e (u τ)) d t) := by
  sorry

end SIRS
