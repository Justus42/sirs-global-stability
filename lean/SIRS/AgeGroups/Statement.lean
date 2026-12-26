module

public import SIRS.Demography.Statement
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

@[expose] public section

/-!
# SIR with age groups: the conjecture of Tudor 1985 (statement)

D. W. Tudor, *An age-dependent epidemic model with application to measles*, Math. Biosci. 73 (1985) 131-147,
doi 10.1016/0025-5564(85)90081-1. Equation numbers and pages refer to this paper.

On page 143 Tudor writes about the case of lifelong immunity: "Based on numerous numerical calculations, we
conjecture that in the case `S(A) > 0` the interior equilibrium point is unique and an asymptotic stability
region for this equilibrium point is `B - M`." This is `TudorConjecture n`, for `n` age groups.

* `AtMostThreeTheorem`: with at most three groups there is at most one interior equilibrium.
* `FourGroupsTheorem`: with four groups there can be three. So uniqueness fails in general.
* `ThreeGroupsTheorem`: with three groups the only interior equilibrium can be unstable. So the other half of
  the conjecture fails as well.
* `ThreeGroupsMissTheorem`: in the same example there are, close to every state, starts whose solution does not
  tend to the interior equilibrium.

In both examples all rates and contacts are positive, except those that the model or lifelong immunity sets to
zero (`Positive`). The rates are artificial. For the special contacts `λ_ij = b_i a_j` of Section IV of the
paper nothing is said about stability.
-/

open Set Filter Topology

namespace SIRS.AgeGroups

/-- The value for the group before group `i`, and `a` for the first group. -/
def before {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val = 0 then a else x ⟨i.val - 1, by omega⟩

/-- The rates of the model with `n` age groups. The groups are numbered from `0` to `n - 1`. -/
structure Params (n : ℕ) where
  /-- Number of people in each group, constant in time. -/
  N : Fin n → ℝ
  /-- Fertility rate of each group. -/
  η : Fin n → ℝ
  /-- Rate of moving on to the next group. -/
  ρ : Fin n → ℝ
  /-- Death rate. -/
  μ : Fin n → ℝ
  /-- Immunization rate of the susceptible. -/
  θ : Fin n → ℝ
  /-- Recovery rate. -/
  γ : Fin n → ℝ
  /-- Rate of losing immunity. -/
  ε : Fin n → ℝ
  /-- Fraction of the newborn that is immunized. -/
  φ : ℝ
  /-- `lam i j`: contacts, sufficient for transmission, of one infective of group `j` with people of group `i`
  per unit of time. -/
  lam : Fin n → Fin n → ℝ

/-- A state `(S, I)`: the susceptible and the infective fraction of each group. The rest is immune. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- The states that make sense, the set `B` of the paper. -/
def box (n : ℕ) : Set (State n) := {s | ∀ i, 0 ≤ s.1 i ∧ 0 ≤ s.2 i ∧ s.1 i + s.2 i ≤ 1}

/-- The interior of `B`: in each group there are susceptible, infective and immune people. -/
def inside (n : ℕ) : Set (State n) := {s | ∀ i, 0 < s.1 i ∧ 0 < s.2 i ∧ s.1 i + s.2 i < 1}

/-- The states without infection, the set `M` of the paper. -/
def healthy (n : ℕ) : Set (State n) := {s | s ∈ box n ∧ ∀ i, s.2 i = 0}

namespace Params

variable {n : ℕ} (P : Params n)

/-- Births per unit of time. -/
def births : ℝ := ∑ i, P.η i * P.N i

/-- The rate at which a susceptible person of group `i` is infected. -/
noncomputable def force (I : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, P.lam i j * (P.N j / P.N i) * I j

/-- The right-hand side of the model, equations (2.4a) and (2.4b). -/
noncomputable def field (s : State n) : State n :=
  (fun i => -P.force s.2 i * s.1 i
      + before ((1 - P.φ) * P.births) (fun j => P.ρ j * P.N j * s.1 j) i / P.N i
      - (P.ρ i + P.μ i + P.θ i + P.ε i) * s.1 i - P.ε i * s.2 i + P.ε i,
    fun i => P.force s.2 i * s.1 i + before 0 (fun j => P.ρ j * P.N j * s.2 j) i / P.N i
      - (P.ρ i + P.μ i + P.γ i) * s.2 i)

/-- The general assumptions of the paper. `balance` is (2.3a) for the first group and (2.3b) for the others:
the size of each group is constant. Only from the last group nobody moves on. -/
structure Valid : Prop where
  N_pos : ∀ i, 0 < P.N i
  births_pos : 0 < P.births
  η_nonneg : ∀ i, 0 ≤ P.η i
  ρ_pos : ∀ i : Fin n, i.val + 1 < n → 0 < P.ρ i
  ρ_last : ∀ i : Fin n, i.val + 1 = n → P.ρ i = 0
  μ_nonneg : ∀ i, 0 ≤ P.μ i
  θ_nonneg : ∀ i, 0 ≤ P.θ i
  γ_nonneg : ∀ i, 0 ≤ P.γ i
  ε_nonneg : ∀ i, 0 ≤ P.ε i
  φ_mem : P.φ ∈ Icc 0 1
  lam_nonneg : ∀ i j, 0 ≤ P.lam i j
  balance : ∀ i, before P.births (fun j => P.ρ j * P.N j) i / P.N i = P.ρ i + P.μ i

/-- Immunity lasts for life. -/
def Lifelong : Prop := ∀ i, P.ε i = 0

/-- Everything that the model and lifelong immunity do not set to zero is positive. -/
structure Positive : Prop where
  η_pos : ∀ i, 0 < P.η i
  μ_pos : ∀ i, 0 < P.μ i
  θ_pos : ∀ i, 0 < P.θ i
  γ_pos : ∀ i, 0 < P.γ i
  φ_pos : 0 < P.φ
  φ_lt : P.φ < 1
  lam_pos : ∀ i j, 0 < P.lam i j

/-- `s` does not change in time. -/
def IsEquilibrium (s : State n) : Prop := P.field s = 0

/-- The matrix `A` of the paper (page 139), if `S` are the susceptible fractions of the equilibrium without
infection. It belongs to the linearized equations for the infective. -/
noncomputable def matrixA (S : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  P.lam i j * (P.N j / P.N i) * S i - (if i = j then P.ρ i + P.μ i + P.γ i else 0)
    + if j.val + 1 = i.val then P.ρ j * (P.N j / P.N i) else 0

/-- `S(A) > 0`: the matrix `A` at the equilibrium without infection has an eigenvalue with positive real part.
Then an introduced infection can spread. -/
def SAPositive : Prop :=
  ∃ S : Fin n → ℝ, P.IsEquilibrium (S, 0) ∧
    ∃ z ∈ spectrum ℂ ((P.matrixA S).map Complex.ofReal), 0 < z.re

/-- The assumptions of the conjecture: those of Theorem 3.8 (page 141). -/
structure Assumptions : Prop where
  valid : P.Valid
  lifelong : P.Lifelong
  recovery : ∀ i, P.θ i < P.γ i
  spreads : P.SAPositive

/-- The equilibria in the interior of `B`. -/
def interiorEquilibria : Set (State n) := {s | s ∈ inside n ∧ P.IsEquilibrium s}

end Params

/-- The first half of the conjecture: there are never two interior equilibria. -/
def UniqueHalf (n : ℕ) : Prop := ∀ P : Params n, P.Assumptions → P.interiorEquilibria.Subsingleton

/-- The second half of the conjecture: `B - M` is an asymptotic stability region of every interior
equilibrium `e`. That is, `e` is stable, and every solution that starts in `B - M` tends to `e`. -/
def StableHalf (n : ℕ) : Prop := ∀ P : Params n, P.Assumptions → ∀ e ∈ P.interiorEquilibria,
  StableIn P.field (box n) e ∧
    ∀ u : ℝ → State n, Solves P.field u → u 0 ∈ box n \ healthy n → Tendsto u atTop (𝓝 e)

/-- **Tudor's conjecture** for `n` age groups. -/
def TudorConjecture (n : ℕ) : Prop := UniqueHalf n ∧ StableHalf n

/-- What "not stable" means: there is a distance `r` such that arbitrarily close to `e` solutions start that at
some later time are at least `r` away from `e`. -/
theorem not_stableIn_iff {n : ℕ} (P : Params n) (e : State n) :
    ¬ StableIn P.field (box n) e ↔ ∃ r > 0, ∀ η > 0, ∃ u : ℝ → State n,
      Solves P.field u ∧ u 0 ∈ box n ∧ dist (u 0) e < η ∧ ∃ t, 0 ≤ t ∧ r ≤ dist (u t) e := by
  simp only [StableIn]
  push Not
  rfl

/-- **(a) At most three groups: at most one equilibrium** with infection in every group. Neither `S(A) > 0` nor
`θ < γ` is needed, and zero rates and contacts are allowed. -/
def AtMostThreeTheorem : Prop :=
  ∀ n ≤ 3, ∀ P : Params n, P.Valid → P.Lifelong →
    ∀ s s' : State n, P.IsEquilibrium s → P.IsEquilibrium s' →
      (∀ i, 0 < s.2 i) → (∀ i, 0 < s'.2 i) → s = s'

/-! ### The examples

The unit of time is the mean time in an age group. If it is 20 years, the infection lasts 20 years / 500, about
two weeks. In each group but the last, 5 percent die before they move on. About 5 percent of the newborn are
immunized, and later about 5 percent of the susceptible in each group. -/

/-- The example with four groups. The contacts are chosen such that three equilibria are rational. -/
noncomputable def fourGroups : Params 4 where
  N := ![1, 19 / 20, 361 / 400, 6859 / 8000]
  η _ := 8000 / 29679
  ρ := ![19 / 20, 19 / 20, 19 / 20, 0]
  μ := ![1 / 20, 1 / 20, 1 / 20, 1]
  θ _ := 1 / 19
  γ _ := 499
  ε _ := 0
  φ := 1 / 20
  lam := ![
    ![222415730898700857 / 1130868022400000, 25226677898428627 / 2551520975540000,
      658839753862784 / 60598623169075, 3700],
    ![1459751640377282307 / 212333130176000000, 545997454646630944577 / 479076624959600000,
      27377249163491296 / 2844517460697625, 5],
    ![5333343931903 / 93510400000, 5860689337114131 / 1476879880000, 448408506176 / 17537948575, 50],
    ![4651965805807567 / 46693680000000, 147070557259479 / 35117538500000,
      3517285072768 / 834041539375, 3796]]

/-- The example with three groups. The infective of the last group have the most contacts. -/
noncomputable def threeGroups : Params 3 where
  N := ![1, 19 / 20, 361 / 400]
  η _ := 400 / 1141
  ρ := ![19 / 20, 19 / 20, 0]
  μ := ![1 / 20, 1 / 20, 1]
  θ _ := 1 / 19
  γ _ := 499
  ε _ := 0
  φ := 1 / 20
  lam := ![
    ![100, 100, 7081951000000 / 8277502931],
    ![100, 100, 1055629000000 / 435658049],
    ![100, 100, 315004000000 / 435658049]]

/-- **(b) Four groups: three equilibria.** The rates `fourGroups` satisfy all assumptions of the conjecture and
are positive, and there are three different interior equilibria. Whether there are more is not stated. -/
def FourGroupsTheorem : Prop :=
  fourGroups.Assumptions ∧ fourGroups.Positive ∧
    ∃ s₁ ∈ fourGroups.interiorEquilibria, ∃ s₂ ∈ fourGroups.interiorEquilibria,
      ∃ s₃ ∈ fourGroups.interiorEquilibria, s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃

/-- **(c) Three groups: an unstable equilibrium.** The rates `threeGroups` satisfy all assumptions of the
conjecture and are positive. There is exactly one interior equilibrium, and it is not stable, in the sense of
`not_stableIn_iff`. -/
def ThreeGroupsTheorem : Prop :=
  threeGroups.Assumptions ∧ threeGroups.Positive ∧
    ∃ e, threeGroups.interiorEquilibria = {e} ∧ ¬ StableIn threeGroups.field (box 3) e

/-- **(c), stronger version.** In the same example, close to every state of `B` there are starts whose solution
does not tend to the interior equilibrium. So `B - M` is not even a region of attraction. -/
def ThreeGroupsMissTheorem : Prop :=
  ∀ e ∈ threeGroups.interiorEquilibria, ∀ s ∈ box 3, ∀ η > 0, ∃ u : ℝ → State 3,
    Solves threeGroups.field u ∧ u 0 ∈ box 3 \ healthy 3 ∧ dist (u 0) s < η ∧ ¬ Tendsto u atTop (𝓝 e)

/-- **The conjecture fails**: its first half with four groups, its second half with three. -/
def ConjectureFailsTheorem : Prop := ¬ UniqueHalf 4 ∧ ¬ StableHalf 3

end SIRS.AgeGroups
