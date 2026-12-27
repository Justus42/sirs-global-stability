module

public import Mathlib

@[expose] public section

/-!
# SIRS with an arbitrary course of infectivity, one population (statement)

One closed population of size 1 (`m = 0`), or one in which everybody dies at the same rate `m` and every death is
replaced by a susceptible newborn.

**Immunity** is that of the ordinary SIRS model. After an infection a person passes through two stages of exponential
duration, with rates `c` and `d`, and cannot be infected in either of them. After the second stage the person is fully
susceptible again.

**Infectivity** is arbitrary. `lam a` is the mean infectivity of a person at time `a` after the infection, the mean taken
over all people infected at the same moment and still alive, including those who are susceptible again and do not infect
anybody. There may be latency, peaks and jumps; `lam` need not be related to the first stage. The only restriction is that
nobody infects others after the end of their own protection, and that the infectivity of a person is bounded. This
gives `lam a ≤ C * P.stillProtected a`, where `P.stillProtected a` is the probability of being still protected at time `a`.

**Course.** `y`, `z` are the fractions of the population in the first and the second stage, `1 - y - z` is the susceptible
fraction and `F` the force of infection:

`y' = (1 - y - z) * F - (c + m) * y`,   `z' = c * y - (d + m) * z`,
`F t = F₀ t + ∫ s in 0..t, exp (-m * (t - s)) * lam (t - s) * (1 - y s - z s) * F s`.

`lam` and `F₀` are only measurable, so `F` may jump and the equations for `y` and `z` are written as integral equations.

**Start.** `y₀`, `z₀` are the fractions in the two stages at time `0`, and `F₀ t` is the force of infection that those infected
before time `0` exert at time `t`. So people who are already in the second stage are allowed. How `F₀` arises from
the past does not matter, it only has to be bounded, integrable, and to tend to `0`.

**Statements.**

* `ExactlyOneCourse`: every start has exactly one course, and in it no fraction is negative.
* `EndemicLevel`: for `1 < R0` there is exactly one equilibrium with infection.
* `Settling`: for `1 < R0` every course whose start contains infection (`F₀` is not zero at almost every time) tends to it.
* `MeanDuration`: `P.duration` is the mean time from infection to the end of protection or death.
* `ProtectedFraction`: the equations for `y` and `z` describe the protection that `P.stillProtected` describes.
* `ConstantCourse`: the equilibrium is a constant course, if the past was at the equilibrium as well.
* `ExampleTheorem`: the assumptions can be satisfied, also with latency.

Nothing is said about `R0 ≤ 1`, about the speed of convergence, about gradual loss of immunity, about other distributions of
the time of protection, about deaths caused by the disease, or about more than one population.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

/-! ## The model -/

/-- The data of the model. Only the values of `lam` at times `0 ≤ a` matter. -/
structure Params where
  /-- The rate at which people leave the first stage of protection. -/
  c : ℝ
  /-- The rate at which people leave the second stage of protection and are susceptible again. -/
  d : ℝ
  /-- The death rate, the same for all. Every death is replaced by a susceptible newborn. -/
  m : ℝ
  /-- The mean infectivity at time `a` after the infection, among those still alive. -/
  lam : ℝ → ℝ

namespace Params

/-- The probability of being still protected at time `a` after the infection, if one does not die: either the first
stage still lasts, or it ended at a time `s` and the second one still lasts. -/
noncomputable def stillProtected (P : Params) (a : ℝ) : ℝ :=
  Real.exp (-P.c * a) + ∫ s in 0..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s))

/-- The assumptions on the data. -/
structure Valid (P : Params) : Prop where
  c_pos : 0 < P.c
  d_pos : 0 < P.d
  m_nonneg : 0 ≤ P.m
  lam_measurable : Measurable P.lam
  lam_nonneg : ∀ a, 0 ≤ a → 0 ≤ P.lam a
  /-- Infectivity is bounded and ends with the protection at the latest. -/
  lam_le : ∃ C, ∀ a, 0 ≤ a → P.lam a ≤ C * P.stillProtected a

/-- The infectivity at time `a` after the infection, with the dead counted as not infectious. -/
noncomputable def kernel (P : Params) (a : ℝ) : ℝ := Real.exp (-P.m * a) * P.lam a

/-- The basic reproduction number: the number of people that one person infects if everybody else is susceptible. -/
noncomputable def R0 (P : Params) : ℝ := ∫ a in Ioi 0, P.kernel a

/-- The mean time from the infection to the end of the protection or death, see `MeanDuration`. -/
noncomputable def duration (P : Params) : ℝ := (P.c + P.d + P.m) / ((P.c + P.m) * (P.d + P.m))

end Params

/-- The state of the population at time `0`, and the influence of those infected before. -/
structure Start where
  /-- The fraction in the first stage at time `0`. -/
  y₀ : ℝ
  /-- The fraction in the second stage at time `0`. -/
  z₀ : ℝ
  /-- The force of infection that those infected before time `0` exert at time `t`. -/
  F₀ : ℝ → ℝ

namespace Start

/-- The admissible starts. Only the values of `F₀` at times `0 ≤ t` matter. -/
structure Valid (A : Start) : Prop where
  y₀_nonneg : 0 ≤ A.y₀
  z₀_nonneg : 0 ≤ A.z₀
  sum_le_one : A.y₀ + A.z₀ ≤ 1
  F₀_measurable : Measurable A.F₀
  F₀_nonneg : ∀ t, 0 ≤ t → 0 ≤ A.F₀ t
  F₀_bounded : ∃ C, ∀ t, 0 ≤ t → A.F₀ t ≤ C
  F₀_integrable : IntegrableOn A.F₀ (Ioi 0)
  F₀_tendsto : Tendsto A.F₀ atTop (𝓝 0)

/-- The start contains infection: `F₀` is not zero at almost every time. If it is, nobody is ever infected. -/
def Infected (A : Start) : Prop := ¬ ∀ᵐ t ∂volume.restrict (Ioi 0), A.F₀ t = 0

end Start

/-- `y`, `z`, `F` are the two protected fractions and the force of infection from time `0` on, with start `A`. -/
structure IsCourse (P : Params) (A : Start) (y z F : ℝ → ℝ) : Prop where
  y_continuous : ContinuousOn y (Ici 0)
  z_continuous : ContinuousOn z (Ici 0)
  F_measurable : Measurable F
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, |F t| ≤ C
  /-- `y' = (1 - y - z) * F - (c + m) * y` -/
  y_eq : ∀ t, 0 ≤ t → y t = A.y₀ + ∫ s in 0..t, ((1 - y s - z s) * F s - (P.c + P.m) * y s)
  /-- `z' = c * y - (d + m) * z` -/
  z_eq : ∀ t, 0 ≤ t → z t = A.z₀ + ∫ s in 0..t, (P.c * y s - (P.d + P.m) * z s)
  /-- Those infected at time `s` contribute `kernel (t - s)` at time `t`. -/
  F_eq : ∀ t, 0 ≤ t → F t = A.F₀ t + ∫ s in 0..t, P.kernel (t - s) * ((1 - y s - z s) * F s)

/-- A constant state of the population: everything flows in as fast as it flows out, and `F` is the force of infection
of a constant number `(1 - y - z) * F` of infections per unit of time. -/
structure IsEquilibrium (P : Params) (y z F : ℝ) : Prop where
  y_eq : (1 - y - z) * F = (P.c + P.m) * y
  z_eq : P.c * y = (P.d + P.m) * z
  F_eq : F = P.R0 * ((1 - y - z) * F)

namespace Params

/-- The number of infections per unit of time at the equilibrium with infection. -/
noncomputable def endemicRate (P : Params) : ℝ := (1 - 1 / P.R0) / P.duration

/-- The fraction in the first stage at the equilibrium with infection. -/
noncomputable def endemicY (P : Params) : ℝ := P.endemicRate / (P.c + P.m)

/-- The fraction in the second stage at the equilibrium with infection. -/
noncomputable def endemicZ (P : Params) : ℝ := P.c * P.endemicRate / ((P.c + P.m) * (P.d + P.m))

/-- The force of infection at the equilibrium with infection. -/
noncomputable def endemicF (P : Params) : ℝ := (P.R0 - 1) / P.duration

end Params

/-! ## The statements -/

/-- **Every start has exactly one course.** In it the three fractions and the force of infection are never negative. -/
def ExactlyOneCourse : Prop :=
  ∀ P : Params, P.Valid → ∀ A : Start, A.Valid → ∃ y z F : ℝ → ℝ, IsCourse P A y z F ∧
    (∀ t, 0 ≤ t → 0 ≤ y t ∧ 0 ≤ z t ∧ 0 ≤ 1 - y t - z t ∧ 0 ≤ F t) ∧
    ∀ y' z' F' : ℝ → ℝ, IsCourse P A y' z' F' → EqOn y' y (Ici 0) ∧ EqOn z' z (Ici 0) ∧ EqOn F' F (Ici 0)

/-- **Exactly one equilibrium with infection.** For `1 < R0` it is `endemicY`, `endemicZ`, `endemicF`, all three are
positive, and the susceptible fraction is `1 / R0`. -/
def EndemicLevel : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 →
    IsEquilibrium P P.endemicY P.endemicZ P.endemicF ∧ 0 < P.endemicY ∧ 0 < P.endemicZ ∧ 0 < P.endemicF ∧
    1 - P.endemicY - P.endemicZ = 1 / P.R0 ∧
    ∀ y z F : ℝ, IsEquilibrium P y z F → F ≠ 0 → y = P.endemicY ∧ z = P.endemicZ ∧ F = P.endemicF

/-- **The infection always settles.** Let `1 < R0`. Whatever the course of infectivity, every course whose start contains
infection tends to the equilibrium with infection. -/
def Settling : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 → ∀ A : Start, A.Valid → A.Infected → ∀ y z F : ℝ → ℝ, IsCourse P A y z F →
    Tendsto y atTop (𝓝 P.endemicY) ∧ Tendsto z atTop (𝓝 P.endemicZ) ∧
    Tendsto (fun t => 1 - y t - z t) atTop (𝓝 (1 / P.R0)) ∧ Tendsto F atTop (𝓝 P.endemicF)

/-- `duration` is the mean time from the infection to the end of the protection or death, the integral of the probability
of being alive and protected. -/
def MeanDuration : Prop :=
  ∀ P : Params, P.Valid → IntegrableOn (fun a => Real.exp (-P.m * a) * P.stillProtected a) (Ioi 0) ∧
    ∫ a in Ioi 0, Real.exp (-P.m * a) * P.stillProtected a = P.duration

/-- The protected fraction, counted by the time since the infection: those in the first stage at time `0`, those in the
second stage at time `0`, and those infected at a time `s` between `0` and `t`, each if still alive and protected. So
`stillProtected` in the assumption on `lam` is the protection of the equations for `y` and `z`. -/
def ProtectedFraction : Prop :=
  ∀ P : Params, P.Valid → ∀ A : Start, A.Valid → ∀ y z F : ℝ → ℝ, IsCourse P A y z F → ∀ t, 0 ≤ t →
    y t + z t = A.y₀ * (Real.exp (-P.m * t) * P.stillProtected t) + A.z₀ * Real.exp (-(P.d + P.m) * t) +
      ∫ s in 0..t, Real.exp (-P.m * (t - s)) * P.stillProtected (t - s) * ((1 - y s - z s) * F s)

/-- If before time `0` people were infected at the constant rate `endemicRate`, the start is admissible and contains
infection, and its course is constant. -/
def ConstantCourse : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 →
    let A : Start := ⟨P.endemicY, P.endemicZ, fun t => P.endemicRate * ∫ a in Ioi t, P.kernel a⟩
    A.Valid ∧ A.Infected ∧ IsCourse P A (fun _ => P.endemicY) (fun _ => P.endemicZ) (fun _ => P.endemicF)

/-- The assumptions of `Settling` can be satisfied together, for all rates `0 < c`, `0 < d`, `0 ≤ m` and every `1 < r` as
`R0`, by an infectivity that is zero up to any given time `τ` after the infection and jumps there, and by a start with
people in both stages. -/
def ExampleTheorem : Prop :=
  ∀ c > 0, ∀ d > 0, ∀ m ≥ 0, ∀ r > 1, ∀ τ ≥ 0, ∃ P : Params, P.Valid ∧ P.c = c ∧ P.d = d ∧ P.m = m ∧ P.R0 = r ∧
    (∀ a ∈ Ico 0 τ, P.lam a = 0) ∧ ∃ A : Start, A.Valid ∧ A.Infected ∧ 0 < A.y₀ ∧ 0 < A.z₀

end SIRS.InfectionAge
