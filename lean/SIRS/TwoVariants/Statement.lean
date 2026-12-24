module

public import SIRS.Threshold.Statement
public import SIRS.Demography.Statement

@[expose] public section

/-!
# Two variants on a network of cities: the model and one example with three cities

Definitions and one statement, no proof except a check of the definitions (`dx_eq`). Two
variants of an infection spread in the same cities. Whoever has recovered from one variant is immune
to both until this immunity is lost. For cities `i` with
fractions `x i` (susceptible), `u i`, `v i` (infected with variant 1, 2), `p i`, `q i` (immune after
variant 1, 2), all with sum `1`:

  `u i' = x i * ∑ j, W i j * u j - γ₁ i * u i`,   `p i' = γ₁ i * u i - δ₁ i * p i`
  `v i' = x i * ∑ j, M i j * v j - γ₂ i * v i`,   `q i' = γ₂ i * v i - δ₂ i * q i`

A state stores `u`, `v`, `p`, `q`, and `x` is defined as `1 - u - v - p - q`. Nobody is infected
with both variants at once, and there are no births and deaths.

`ThreeCityStatement` is about one choice of rates for three cities, `threeCities`. The proof is
`threeCityTheorem` in `SIRS/TwoVariants/Main.lean`. Nothing is claimed about what solutions do in
the long run if both variants are present. In particular no periodic solution is claimed.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

/-! ### The model -/

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate of variant 1 from city `j` to city `i`. -/
  W : Matrix ι ι ℝ
  /-- `M i j` is the infection rate of variant 2 from city `j` to city `i`. -/
  M : Matrix ι ι ℝ
  /-- Recovery rates of variant 1. -/
  γ₁ : ι → ℝ
  /-- Recovery rates of variant 2. -/
  γ₂ : ι → ℝ
  /-- Rates at which immunity after variant 1 is lost. -/
  δ₁ : ι → ℝ
  /-- Rates at which immunity after variant 2 is lost. -/
  δ₂ : ι → ℝ

/-- A state `(u, v, p, q)`. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

namespace State

/-- Fractions infected with variant 1. -/
def u (s : State ι) : ι → ℝ := s.1

/-- Fractions infected with variant 2. -/
def v (s : State ι) : ι → ℝ := s.2.1

/-- Fractions immune after variant 1. -/
def p (s : State ι) : ι → ℝ := s.2.2.1

/-- Fractions immune after variant 2. -/
def q (s : State ι) : ι → ℝ := s.2.2.2

/-- Susceptible fractions. -/
def x (s : State ι) (i : ι) : ℝ := 1 - s.u i - s.v i - s.p i - s.q i

end State

/-- Admissible states: all fractions are nonnegative (their sum is `1`). -/
def admissible (ι : Type*) : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.u i ∧ 0 ≤ s.v i ∧ 0 ≤ s.p i ∧ 0 ≤ s.q i}

namespace Params

/-- Variant 1 alone: a network SIRS model as in `SIRS/Model.lean`. -/
def single₁ (P : Params ι) : SIRS.Params ι := ⟨P.W, P.γ₁, P.δ₁⟩

/-- Variant 2 alone. -/
def single₂ (P : Params ι) : SIRS.Params ι := ⟨P.M, P.γ₂, P.δ₂⟩

variable [Fintype ι]

/-- Right-hand side of the equation for `u i`. -/
def du (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.u j - P.γ₁ i * s.u i

/-- Right-hand side of the equation for `v i`. -/
def dv (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.M i j * s.v j - P.γ₂ i * s.v i

/-- Right-hand side of the equation for `p i`. -/
def dp (P : Params ι) (s : State ι) (i : ι) : ℝ := P.γ₁ i * s.u i - P.δ₁ i * s.p i

/-- Right-hand side of the equation for `q i`. -/
def dq (P : Params ι) (s : State ι) (i : ι) : ℝ := P.γ₂ i * s.v i - P.δ₂ i * s.q i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.du s, P.dv s, P.dp s, P.dq s)

/-- Check of the definitions: the equation for `x i = 1 - u i - v i - p i - q i` is the intended
one. -/
theorem dx_eq (P : Params ι) (s : State ι) (i : ι) :
    -(P.du s i + P.dv s i + P.dp s i + P.dq s i)
      = P.δ₁ i * s.p i + P.δ₂ i * s.q i - s.x i * ∑ j, P.W i j * s.u j
        - s.x i * ∑ j, P.M i j * s.v j := by
  simp only [du, dv, dp, dq]; ring

/-! ### What is said about a model -/

/-- `s` is an admissible equilibrium at which both variants are present. -/
structure IsCoexistence (P : Params ι) (s : State ι) : Prop where
  admissible : s ∈ admissible ι
  u_ne_zero : s.u ≠ 0
  v_ne_zero : s.v ≠ 0
  stationary : P.field s = 0

/-- `e` is an admissible equilibrium at which variant 1 is present and variant 2 is not. -/
structure IsOnly₁ (P : Params ι) (e : State ι) : Prop where
  admissible : e ∈ admissible ι
  u_ne_zero : e.u ≠ 0
  v_eq_zero : e.v = 0
  stationary : P.field e = 0

/-- `e` is an admissible equilibrium at which variant 2 is present and variant 1 is not. -/
structure IsOnly₂ (P : Params ι) (e : State ι) : Prop where
  admissible : e ∈ admissible ι
  u_eq_zero : e.u = 0
  v_ne_zero : e.v ≠ 0
  stationary : P.field e = 0

/-- **Variant 1 alone settles at `e`.** `e` is the only equilibrium with variant 1 and without
variant 2. Every admissible solution that starts with variant 1 and without infections by variant 2
converges to `e`, and among the states without infections by variant 2 the equilibrium `e` is
stable. People who are still immune after variant 2 may be present at the start. -/
structure SettlesAlone₁ (P : Params ι) (e : State ι) : Prop where
  equilibrium : P.IsOnly₁ e
  unique : ∀ e', P.IsOnly₁ e' → e' = e
  stable : StableIn P.field {s | s ∈ TwoVariants.admissible ι ∧ s.v = 0} e
  tendsto : ∀ s : ℝ → State ι, Solves P.field s → s 0 ∈ TwoVariants.admissible ι →
    (s 0).u ≠ 0 → (s 0).v = 0 → Tendsto s atTop (𝓝 e)

/-- **Variant 2 alone settles at `e`.** The same with the variants exchanged. -/
structure SettlesAlone₂ (P : Params ι) (e : State ι) : Prop where
  equilibrium : P.IsOnly₂ e
  unique : ∀ e', P.IsOnly₂ e' → e' = e
  stable : StableIn P.field {s | s ∈ TwoVariants.admissible ι ∧ s.u = 0} e
  tendsto : ∀ s : ℝ → State ι, Solves P.field s → s 0 ∈ TwoVariants.admissible ι →
    (s 0).v ≠ 0 → (s 0).u = 0 → Tendsto s atTop (𝓝 e)

/-- **Variant 2 can invade the state `e`** (meant for an equilibrium with variant 1 only).

There are positive weights `w i`, a rate `k > 0` and a distance `ε > 0` with the following property:
as long as a solution stays closer than `ε` to `e`, the weighted number `∑ i, w i * v i` of
infections by variant 2 has grown at least by the factor `exp (k * T)` at time `T`. The numbers
`w`, `k`, `ε` are the same for all solutions, however few infections by variant 2 there are at the
start.

This is a statement about the model itself, not about its linearization. It says nothing about the
time after the solution has left the neighbourhood of `e`: not that variant 2 persists, and not that
it displaces variant 1. -/
def Invades₂ (P : Params ι) (e : State ι) : Prop :=
  ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∃ k > 0, ∃ ε > 0, ∀ s : ℝ → State ι, Solves P.field s →
    s 0 ∈ TwoVariants.admissible ι → ∀ T, 0 ≤ T → (∀ t ∈ Icc 0 T, dist (s t) e < ε) →
      Real.exp (k * T) * ∑ i, w i * (s 0).v i ≤ ∑ i, w i * (s T).v i

/-- **Variant 1 can invade the state `e`** (meant for an equilibrium with variant 2 only): the same
with the variants exchanged. -/
def Invades₁ (P : Params ι) (e : State ι) : Prop :=
  ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∃ k > 0, ∃ ε > 0, ∀ s : ℝ → State ι, Solves P.field s →
    s 0 ∈ TwoVariants.admissible ι → ∀ T, 0 ≤ T → (∀ t ∈ Icc 0 T, dist (s t) e < ε) →
      Real.exp (k * T) * ∑ i, w i * (s 0).u i ≤ ∑ i, w i * (s T).u i

/-- The invasion number of variant 2 at `e`, as usual in the literature: the basic reproduction
number of variant 2 if the susceptible fractions are held at those of `e`, that is the spectral
radius of `diag(γ₂)⁻¹ * diag(x) * M`. -/
noncomputable def invasionNumber₂ [DecidableEq ι] (P : Params ι) (e : State ι) : ENNReal :=
  SIRS.Params.R0 ⟨Matrix.of fun i j => e.x i * P.M i j, P.γ₂, P.δ₂⟩

/-- The invasion number of variant 1 at `e`. -/
noncomputable def invasionNumber₁ [DecidableEq ι] (P : Params ι) (e : State ι) : ENNReal :=
  SIRS.Params.R0 ⟨Matrix.of fun i j => e.x i * P.W i j, P.γ₁, P.δ₁⟩

end Params

/-! ### Three cities -/

/-- The example. Both variants have recovery rate `1` and rate `1 / 100` of losing immunity in every
city; they differ only in the infection rates. -/
noncomputable def threeCities : Params (Fin 3) where
  W := !![3, 1, 1; 0, 2, 4; 3, 0, 1]
  M := !![2, 6, 0; 0, 5, 2; 1, 0, 0]
  γ₁ := fun _ => 1
  γ₂ := fun _ => 1
  δ₁ := fun _ => 1 / 100
  δ₂ := fun _ => 1 / 100

/-- The state with both variants: `x = (1/6, 1/6, 1/3)`, `u = (4, 6, 6) / 1212`,
`v = (6, 4, 2) / 1212`, `p = 100 * u`, `q = 100 * v`. -/
noncomputable def coexistence : State (Fin 3) :=
  (![4 / 1212, 6 / 1212, 6 / 1212], ![6 / 1212, 4 / 1212, 2 / 1212],
    ![400 / 1212, 600 / 1212, 600 / 1212], ![600 / 1212, 400 / 1212, 200 / 1212])

/-- **The statement about the example `threeCities`.**

1. Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
2. `coexistence` is an equilibrium with both variants, it is the only one, and it is not stable.
3. There are equilibria `e₁` with variant 1 only and `e₂` with variant 2 only such that each variant
   alone settles at its equilibrium.
4. Each variant can invade the equilibrium of the other one, and both invasion numbers are larger
   than `1`. -/
def ThreeCityStatement : Prop :=
  (∀ s ∈ admissible (Fin 3), ∃ z : ℝ → State (Fin 3), z 0 = s ∧ Solves threeCities.field z ∧
    (∀ t, 0 ≤ t → z t ∈ admissible (Fin 3)) ∧
    ∀ z' : ℝ → State (Fin 3), z' 0 = s → Solves threeCities.field z' → ∀ t, 0 ≤ t → z' t = z t) ∧
  (threeCities.IsCoexistence coexistence ∧
    (∀ c, threeCities.IsCoexistence c → c = coexistence) ∧
    ¬ StableIn threeCities.field (admissible (Fin 3)) coexistence) ∧
  ∃ e₁ e₂ : State (Fin 3), threeCities.SettlesAlone₁ e₁ ∧ threeCities.SettlesAlone₂ e₂ ∧
    (threeCities.Invades₂ e₁ ∧ 1 < threeCities.invasionNumber₂ e₁) ∧
    (threeCities.Invades₁ e₂ ∧ 1 < threeCities.invasionNumber₁ e₂)

end SIRS.TwoVariants
