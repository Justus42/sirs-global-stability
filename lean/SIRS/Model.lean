module

public import Mathlib

@[expose] public section

/-!
# The network SIRS model and the global stability conjecture

For cities `i : ι` with fractions `x i` (susceptible), `y i` (infected), `z i` (immune) and
`x i + y i + z i = 1`:

  `y i' = x i * ∑ j, W i j * y j - γ i * y i`
  `z i' = γ i * y i - δ i * z i`

A state stores `y` and `z` only; `x` is *defined* as `1 - y - z`, so the constraint
`x + y + z = 1` is built in.

The conjecture is due to Gatti and Como (arXiv:2604.21065). In this file it is only stated:
`GlobalStabilityConjecture` is a definition of type `Prop`, not a theorem and not an axiom. The proof
is `globalStabilityConjecture` in `SIRS/Global/Main.lean`; see `pruefungen/pr-026.md` for the review.
-/

open Set Filter Topology

namespace SIRS

/-- The rates of a network SIRS model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i`. -/
  W : Matrix ι ι ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ i` are positive.

`Matrix.IsIrreducible` contains nonnegativity and asks for a path of *positive* length between any
two cities. For a single city it therefore means `0 < W`, which `1 < R0` would force anyway. -/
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

/-- Susceptible fractions. -/
def x (s : State ι) (i : ι) : ℝ := 1 - s.y i - s.z i

/-- All fractions are nonnegative. Together with `x_add_y_add_z` they then lie in `[0, 1]`. -/
structure Admissible (s : State ι) : Prop where
  x_nonneg : ∀ i, 0 ≤ s.x i
  y_nonneg : ∀ i, 0 ≤ s.y i
  z_nonneg : ∀ i, 0 ≤ s.z i

theorem x_add_y_add_z (s : State ι) (i : ι) : s.x i + s.y i + s.z i = 1 := by
  simp only [x]; ring

end State

variable {ι : Type*} [Fintype ι]

namespace Params

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - P.γ i * s.y i

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - P.δ i * s.z i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of `diag(γ)⁻¹ * W`. It is taken over `ℂ`,
so that all eigenvalues count, and has values in `[0, ∞]`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ ((Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map (algebraMap ℝ ℂ))

/-- `u` solves the model for all times `t ≥ 0` (one-sided derivative at `t = 0`). -/
def IsSolution (P : Params ι) (u : ℝ → State ι) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt u (P.field (u t)) (Ici 0) t

/-- An endemic equilibrium: an admissible stationary state in which the infection is present.
That it is present in *every* city is a theorem, `IsEndemic.y_pos`, not part of the definition. -/
structure IsEndemic (P : Params ι) (e : State ι) : Prop where
  admissible : e.Admissible
  y_ne_zero : e.y ≠ 0
  stationary : P.field e = 0

end Params

/-- For the rates `P`: there is exactly one endemic equilibrium, and every solution that starts
admissible with `y ≠ 0` converges to it. -/
def GloballyStable (P : Params ι) : Prop :=
  ∃ e : State ι, P.IsEndemic e ∧ (∀ e', P.IsEndemic e' → e' = e) ∧
    ∀ u : ℝ → State ι, P.IsSolution u → (u 0).Admissible → (u 0).y ≠ 0 →
      Tendsto u atTop (𝓝 e)

/-- **The conjecture of Gatti and Como** for `n` cities. This is the statement; for the proof
see `globalStabilityConjecture` in `SIRS/Global/Main.lean`. -/
def GlobalStabilityConjectureFor (n : ℕ) : Prop :=
  ∀ P : Params (Fin n), P.Valid → 1 < P.R0 → GloballyStable P

/-- **The conjecture of Gatti and Como** for any number of cities. -/
def GlobalStabilityConjecture : Prop := ∀ n, GlobalStabilityConjectureFor n

/-- Every admissible start has a solution for all times `t ≥ 0` that stays admissible. This is
only the statement; the proof is `Params.globalExistence` in `SIRS/Dynamics/Existence.lean`.
`GloballyStable` speaks about *given* solutions, so it does not contain this statement. -/
def GlobalExistence (P : Params ι) : Prop :=
  ∀ s : State ι, s.Admissible →
    ∃ u : ℝ → State ι, u 0 = s ∧ P.IsSolution u ∧ ∀ t, 0 ≤ t → (u t).Admissible

/-! ### Basic facts that check the definitions -/

namespace Params

variable {P : Params ι} {e : State ι}

/-- A stationary state is a constant solution. -/
theorem isSolution_const (h : P.field e = 0) : P.IsSolution fun _ => e := by
  intro t _
  simpa only [h] using hasDerivWithinAt_const t (Ici (0 : ℝ)) e

theorem IsEndemic.dy_eq_zero (h : P.IsEndemic e) (i : ι) : P.dy e i = 0 :=
  congrFun (congrArg Prod.fst h.stationary) i

theorem IsEndemic.dz_eq_zero (h : P.IsEndemic e) (i : ι) : P.dz e i = 0 :=
  congrFun (congrArg Prod.snd h.stationary) i

/-- At an endemic equilibrium the infection is present in every city. -/
theorem IsEndemic.y_pos (hP : P.Valid) (h : P.IsEndemic e) (i : ι) : 0 < e.y i := by
  -- If `y i = 0`, then `y j = 0` for every `j` with `0 < W i j`; now follow paths.
  have step : ∀ i j, 0 < P.W i j → e.y i = 0 → e.y j = 0 := by
    intro i j hW hi
    have hdz := h.dz_eq_zero i
    have hdy := h.dy_eq_zero i
    have hz : e.z i = 0 := by
      simp only [dz, hi, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hdz
      exact hdz.resolve_left (hP.δ_pos i).ne'
    have hsum : ∑ k, P.W i k * e.y k = 0 := by
      simpa [dy, State.x, hi, hz] using hdy
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hP.irreducible.nonneg i k) (h.admissible.y_nonneg k)).1 hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.1 this).resolve_left hW.ne'
  refine (h.admissible.y_nonneg i).lt_of_ne' fun hi => h.y_ne_zero (funext fun j => ?_)
  let _ := Matrix.toQuiver P.W
  obtain ⟨p, -⟩ := hP.irreducible.connected i j
  induction p with
  | nil => exact hi
  | cons _ a ih => exact step _ _ a.down ih

/-- At an endemic equilibrium some immune people are left in every city. -/
theorem IsEndemic.z_pos (hP : P.Valid) (h : P.IsEndemic e) (i : ι) : 0 < e.z i := by
  have h1 := h.dz_eq_zero i
  have h2 := mul_pos (hP.γ_pos i) (h.y_pos hP i)
  have h3 : 0 < P.δ i * e.z i := by simp only [dz] at h1; linarith
  exact pos_of_mul_pos_right h3 (hP.δ_pos i).le

/-- At an endemic equilibrium some susceptible people are left in every city. -/
theorem IsEndemic.x_pos (hP : P.Valid) (h : P.IsEndemic e) (i : ι) : 0 < e.x i := by
  refine (h.admissible.x_nonneg i).lt_of_ne' fun hx => ?_
  have h1 := h.dy_eq_zero i
  have h2 := mul_pos (hP.γ_pos i) (h.y_pos hP i)
  simp only [dy, hx, zero_mul] at h1
  linarith

end Params

end SIRS
