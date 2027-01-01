module

public import Mathlib

@[expose] public section

/-!
# Protection that is lost in two steps, one population (statement)

One closed population of size 1, without births and deaths.

**Protection.** After an infection a person is fully protected for an exponentially distributed time, with rate `c`, and
cannot be infected. Then the person is partially protected for an exponentially distributed time, with rate `d`, and is
infected at `σ` times the rate of a fully susceptible person, `0 < σ < 1`. After that the person is fully susceptible.
Every infection, also one of a partially protected person, leads back to the beginning of full protection.

**Infectivity** is arbitrary. `lam a` is the mean infectivity of a person at time `a` after the infection, the mean taken
over all people infected at the same moment, including those who do not infect anybody any more. There may be latency,
peaks and jumps. The only restriction is that only fully protected people infect others, and that the infectivity of a
person is bounded. This gives `lam a ≤ C * exp (-c * a)`, where `exp (-c * a)` is the probability of being still fully
protected at time `a`. So nobody is infected a second time while infecting others.

**Course.** `z` and `p` are the fully and the partially protected fraction, `1 - p - z` is the fully susceptible fraction,
and `F` is the force of infection. With `susceptibility P p z = 1 - p - z + σ * p`, the number of infections per unit of time
is `susceptibility P p z * F`, and

`z' = susceptibility P p z * F - c * z`,   `p' = c * z - d * p - σ * F * p`,
`F t = F₀ t + ∫ s in 0..t, lam (t - s) * (susceptibility P (p s) (z s) * F s)`.

`lam` and `F₀` are only measurable. `F` may jump (where `F₀` does), so the equations for `z` and `p` are written as integral
equations.

**Start.** `z₀`, `p₀` are the fully and the partially protected fraction at time `0`, and `F₀ t` is the force of infection
that those infected before time `0` exert at time `t`. How `F₀` arises from the past does not matter, it only has to be
bounded, integrable, and to tend to `0`.

**Statements.**

* `ExactlyOneCourse`: every start has exactly one course, and in it no fraction is negative.
* `EndemicLevel`: for `1 < R0` there is exactly one equilibrium with infection.
* `Settling`: for `1 < R0` every course whose start contains infection (`F₀` is not zero at almost every time) tends to it.
* `WaningAlone`: without infection, `z` and `p` are the probabilities of the two stages of protection.
* `ConstantCourse`: the equilibrium is a constant course, if the past was at the equilibrium as well.
* `ExampleTheorem`: the assumptions can be satisfied, also with latency.

Nothing is said about `R0 ≤ 1`, about the speed of convergence, about births and deaths, about `σ = 0` (which would be the
ordinary SIRS model with two stages, see `SIRS.InfectionAge`) or `1 ≤ σ`, about people who infect others while partially
protected, about a milder course of repeated infections, about more steps or other distributions of the time of protection,
or about more than one population.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtection

/-! ## The model -/

/-- The data of the model. Only the values of `lam` at times `0 ≤ a` matter. -/
structure Params where
  /-- The rate at which full protection ends and partial protection begins. -/
  c : ℝ
  /-- The rate at which partial protection ends and people are fully susceptible again. -/
  d : ℝ
  /-- The susceptibility of partially protected people, relative to fully susceptible people. -/
  σ : ℝ
  /-- The mean infectivity at time `a` after the infection. -/
  lam : ℝ → ℝ

namespace Params

/-- The assumptions on the data. -/
structure Valid (P : Params) : Prop where
  c_pos : 0 < P.c
  d_pos : 0 < P.d
  σ_pos : 0 < P.σ
  σ_lt_one : P.σ < 1
  lam_measurable : Measurable P.lam
  lam_nonneg : ∀ a, 0 ≤ a → 0 ≤ P.lam a
  /-- Infectivity is bounded and ends with full protection at the latest. -/
  lam_le : ∃ C, ∀ a, 0 ≤ a → P.lam a ≤ C * Real.exp (-P.c * a)

/-- The basic reproduction number: the number of people that one person infects if everybody else is fully susceptible. -/
noncomputable def R0 (P : Params) : ℝ := ∫ a in Ioi 0, P.lam a

/-- The mean susceptibility of the population, if the fraction `p` is partially and the fraction `z` fully protected. -/
def susceptibility (P : Params) (p z : ℝ) : ℝ := 1 - p - z + P.σ * p

end Params

/-- The state of the population at time `0`, and the influence of those infected before. -/
structure Start where
  /-- The partially protected fraction at time `0`. -/
  p₀ : ℝ
  /-- The fully protected fraction at time `0`. -/
  z₀ : ℝ
  /-- The force of infection that those infected before time `0` exert at time `t`. -/
  F₀ : ℝ → ℝ

namespace Start

/-- The admissible starts. Only the values of `F₀` at times `0 ≤ t` matter. -/
structure Valid (A : Start) : Prop where
  p₀_nonneg : 0 ≤ A.p₀
  z₀_nonneg : 0 ≤ A.z₀
  sum_le_one : A.p₀ + A.z₀ ≤ 1
  F₀_measurable : Measurable A.F₀
  F₀_nonneg : ∀ t, 0 ≤ t → 0 ≤ A.F₀ t
  F₀_bounded : ∃ C, ∀ t, 0 ≤ t → A.F₀ t ≤ C
  F₀_integrable : IntegrableOn A.F₀ (Ioi 0)
  F₀_tendsto : Tendsto A.F₀ atTop (𝓝 0)

/-- The start contains infection: `F₀` is not zero at almost every time. If it is, nobody is ever infected. -/
def Infected (A : Start) : Prop := ¬ ∀ᵐ t ∂volume.restrict (Ioi 0), A.F₀ t = 0

end Start

/-- `p`, `z`, `F` are the partially and the fully protected fraction and the force of infection from time `0` on, with
start `A`. -/
structure IsCourse (P : Params) (A : Start) (p z F : ℝ → ℝ) : Prop where
  p_continuous : ContinuousOn p (Ici 0)
  z_continuous : ContinuousOn z (Ici 0)
  F_measurable : Measurable F
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, |F t| ≤ C
  /-- `p' = c * z - d * p - σ * F * p` -/
  p_eq : ∀ t, 0 ≤ t → p t = A.p₀ + ∫ s in 0..t, (P.c * z s - P.d * p s - P.σ * F s * p s)
  /-- `z' = (1 - p - z + σ * p) * F - c * z` -/
  z_eq : ∀ t, 0 ≤ t → z t = A.z₀ + ∫ s in 0..t, (P.susceptibility (p s) (z s) * F s - P.c * z s)
  /-- Those infected at time `s` contribute `lam (t - s)` at time `t`. -/
  F_eq : ∀ t, 0 ≤ t → F t = A.F₀ t + ∫ s in 0..t, P.lam (t - s) * (P.susceptibility (p s) (z s) * F s)

/-- A constant state of the population: everything flows in as fast as it flows out, and `F` is the force of infection
of a constant number `P.susceptibility p z * F` of infections per unit of time. -/
structure IsEquilibrium (P : Params) (p z F : ℝ) : Prop where
  p_eq : P.c * z = P.d * p + P.σ * F * p
  z_eq : P.susceptibility p z * F = P.c * z
  F_eq : F = P.R0 * (P.susceptibility p z * F)

/-! ## The statements -/

/-- **Every start has exactly one course.** In it the three fractions and the force of infection are never negative. -/
def ExactlyOneCourse : Prop :=
  ∀ P : Params, P.Valid → ∀ A : Start, A.Valid → ∃ p z F : ℝ → ℝ, IsCourse P A p z F ∧
    (∀ t, 0 ≤ t → 0 ≤ p t ∧ 0 ≤ z t ∧ 0 ≤ 1 - p t - z t ∧ 0 ≤ F t) ∧
    ∀ p' z' F' : ℝ → ℝ, IsCourse P A p' z' F' → EqOn p' p (Ici 0) ∧ EqOn z' z (Ici 0) ∧ EqOn F' F (Ici 0)

/-- **Exactly one equilibrium with infection.** For `1 < R0` there is exactly one equilibrium with `0 < F`. In it all three
fractions are positive, and the mean susceptibility is `1 / R0`. (The equations also have a solution with `F < 0`, without
a meaning for the model.) -/
def EndemicLevel : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 → ∃ p z F : ℝ, IsEquilibrium P p z F ∧
    0 < p ∧ 0 < z ∧ 0 < 1 - p - z ∧ 0 < F ∧ P.susceptibility p z = 1 / P.R0 ∧
    ∀ p' z' F' : ℝ, IsEquilibrium P p' z' F' → 0 < F' → p' = p ∧ z' = z ∧ F' = F

/-- **The infection always settles.** Let `1 < R0`. Whatever the course of infectivity, every course whose start contains
infection tends to the equilibrium with infection. -/
def Settling : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 → ∀ pE zE FE : ℝ, IsEquilibrium P pE zE FE → 0 < FE →
    ∀ A : Start, A.Valid → A.Infected → ∀ p z F : ℝ → ℝ, IsCourse P A p z F →
    Tendsto p atTop (𝓝 pE) ∧ Tendsto z atTop (𝓝 zE) ∧ Tendsto F atTop (𝓝 FE)

/-- If everybody is infected at time `0` and nobody infects others, the fully protected fraction at time `t` is the
probability that full protection still lasts, and the partially protected fraction is the probability that it ended at a
time `s` and partial protection still lasts. So `c` and `d` are the rates of the two steps. -/
def WaningAlone : Prop :=
  ∀ P : Params, P.Valid → IsCourse P ⟨0, 1, fun _ => 0⟩
    (fun t => ∫ s in 0..t, P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (t - s))) (fun t => Real.exp (-P.c * t))
    (fun _ => 0)

/-- If before time `0` people were infected at the constant rate of the equilibrium, the start is admissible and contains
infection, and its course is constant. -/
def ConstantCourse : Prop :=
  ∀ P : Params, P.Valid → 1 < P.R0 → ∀ pE zE FE : ℝ, IsEquilibrium P pE zE FE → 0 < FE →
    let A : Start := ⟨pE, zE, fun t => P.susceptibility pE zE * FE * ∫ a in Ioi t, P.lam a⟩
    A.Valid ∧ A.Infected ∧ IsCourse P A (fun _ => pE) (fun _ => zE) (fun _ => FE)

/-- The assumptions of `Settling` can be satisfied together, for all rates `0 < c`, `0 < d`, every `0 < σ < 1` and every
`1 < r` as `R0`, by an infectivity that is zero up to any given time `τ` after the infection, and by a start with people in
all three groups. -/
def ExampleTheorem : Prop :=
  ∀ c > 0, ∀ d > 0, ∀ σ > 0, σ < 1 → ∀ r > 1, ∀ τ ≥ 0, ∃ P : Params, P.Valid ∧ P.c = c ∧ P.d = d ∧ P.σ = σ ∧
    P.R0 = r ∧ (∀ a ∈ Ico 0 τ, P.lam a = 0) ∧
    ∃ A : Start, A.Valid ∧ A.Infected ∧ 0 < A.p₀ ∧ 0 < A.z₀ ∧ A.p₀ + A.z₀ < 1

end SIRS.PartialProtection
