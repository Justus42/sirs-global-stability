module

public import SIRS.GammaProtection.Statement

@[expose] public section

/-!
# SIRS with mixed times of protection, lifelong protection and deaths from the disease (statement)

One closed population, or one with births and natural deaths. Every infection goes the same way, independently of everything
before: The infectious stage ends with rate `c`. After it, with probability `w i`, the person gets the protection of type `i`,
which ends with rate `γ i`; with the remaining probability there is no protection after the infectious stage. So the time of
protection is drawn anew at every infection, there are no fixed groups of people. `γ i = 0` is allowed if `0 < m`: this type is
protected for life.

The infectious stage is only a name for the time in which everybody is protected; `lam`, see below, says who infects others when.

**Births and deaths.** Everybody dies of natural causes with rate `m`. Newborns are susceptible and arrive at a constant rate, so
many that without the disease the population stays constant. All numbers are relative to this constant population.

**Deaths from the disease.** Let `w i` be the probability to die of the disease at the end of the infectious stage, and `γ i = 0`.
Somebody who has died of the disease is missing in the population, and this gap closes with rate `m`, like the group of those
protected for life: If `M` is the number missing, then the number of the living `1 - M` satisfies
`(1 - M)' = m - m * (1 - M) - (deaths from the disease)`, so `M' = (deaths from the disease) - m * M`. So deaths from the disease
are a type `i` with `γ i = 0`. This needs `0 < m`, and that the number of births does not depend on the number of the living. Infection
then is by numbers, `S * F` and not `S * F / (1 - M)`. Recovery with rate `r` and death from the disease with rate `α` during the whole
infectious stage is the same as `c = r + α` and `w i = α / (r + α)`.

**`stillProtected a`** is the share of those infected at some time who are not susceptible time `a` later and not replaced by a
susceptible newborn. With it, courses are those of `SIRS/FixedProtection/Statement.lean`: after a past `J₀` of infections per unit of time,
`S t = 1 - (those still protected at time t)` and `F t` is the sum of the infectivities `lam (t - s)` over all infections.
The infectivity `lam a` is the mean over all who have been infected time `a` ago, including those who have died. It is arbitrary,
except that it is measurable, bounded, and not more than a multiple of `stillProtected a` (`ProtectionSpread.IsInfectivity`).

**The condition.** Let `T` be the mean time of protection (`duration`), and `τ i` the mean time for type `i` (`groupDuration`), in
both cases from the infection on. `LongestBounded R` says: `(τ i / T - 1) * (R - 1) ≤ 9` for every type `i` that occurs. So no type is
protected much longer than the average. By `ShareSuffices` this holds if at least the share `(R - 1) / (R + 8)` of all infections leads to
a type with the longest protection, for instance one half for `R = 10` and one tenth for `R = 2`. All types with the longest protection
count together, so deaths from the disease and lifelong protection do. The share for type `i` is `c / (c + m) * w i`, because some die of
natural causes before.

**Statements.**

* `ExactlyOneCourse`: every admissible past has exactly one course; in it `0 ≤ S ≤ 1` and `0 ≤ F`. No condition is needed.
* `Settling`: if `1 < R0 ≤ 10` and the condition holds, every course whose past contains infection tends to the equilibrium
  `S = 1 / R0`, `F = (R0 - 1) / T`, whatever the infectivity.
* `OneEquilibrium`: this is the only constant state with infection, and the course after a past at this state is constant.
* `MeanDurations`: `duration` is the integral of the probability of being still protected, and the mean of `groupDuration` over all that
  can happen after an infection.
* `OrdinaryEquations`: the numbers in the infectious stage and with protection of each type satisfy the usual differential equations.
* `ShareSuffices`, `ExampleInNumbers`, `ExampleTheorem`: the condition in words, in numbers, and that all assumptions can be
  satisfied together.

Nothing is said about `R0 ≤ 1`, about `R0 > 10`, about rare types with very long protection, about infinitely many types, about several
cities, about infection by shares instead of numbers, or about the speed of convergence.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.FixedProtection SIRS.ProtectionSpread

/-- What can happen after an infection: `n` types of protection. -/
structure Params (n : ℕ) where
  /-- The infectious stage ends with this rate. -/
  c : ℝ
  /-- The rate of births and of natural deaths. -/
  m : ℝ
  /-- The probability that protection of type `i` follows the infectious stage. -/
  w : Fin n → ℝ
  /-- The rate at which protection of type `i` ends. -/
  γ : Fin n → ℝ

namespace Params

variable {n : ℕ}

/-- The admissible parameters. -/
structure Valid (P : Params n) : Prop where
  c_pos : 0 < P.c
  m_nonneg : 0 ≤ P.m
  w_nonneg : ∀ i, 0 ≤ P.w i
  w_sum : ∑ i, P.w i ≤ 1
  γ_nonneg : ∀ i, 0 ≤ P.γ i
  /-- Without births and deaths nobody is protected for life. -/
  ends : ∀ i, 0 < P.γ i + P.m

/-- Without natural deaths: the probability to be protected time `a` after the infection for somebody who gets protection of type
`i`. Either the infectious stage is not over, or it was over at a time `s < a` and the protection of type `i` has not ended
since then. -/
noncomputable def groupProtected (P : Params n) (i : Fin n) (a : ℝ) : ℝ :=
  Real.exp (-P.c * a) + ∫ s in 0..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.γ i * (a - s))

/-- The share of those infected time `a` ago who are protected or, after death from the disease, not yet replaced. Who gets no
protection after the infectious stage is protected during this stage only. -/
noncomputable def stillProtected (P : Params n) (a : ℝ) : ℝ :=
  Real.exp (-P.m * a) * ((1 - ∑ i, P.w i) * Real.exp (-P.c * a) + ∑ i, P.w i * P.groupProtected i a)

/-- The mean time of protection, from the infection on, for somebody who survives the infectious stage and gets protection of type
`i`. Those who survive the infectious stage had one of mean length `1 / (c + m)`, because long stages are survived less often.
After it, the protection or natural death ends the time. -/
noncomputable def groupDuration (P : Params n) (i : Fin n) : ℝ := 1 / (P.c + P.m) + 1 / (P.γ i + P.m)

/-- The share of those infected time `a` ago who have protection of type `i` after the infectious stage, or who are missing after death
from the disease, if all who survive the infectious stage get this type. -/
noncomputable def laterProtected (P : Params n) (i : Fin n) (a : ℝ) : ℝ :=
  Real.exp (-P.m * a) * ∫ s in 0..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.γ i * (a - s))

/-- The mean time of protection from the infection on. `P.c / (P.c + P.m)` is the probability to survive the infectious stage
if only natural deaths count. -/
noncomputable def duration (P : Params n) : ℝ := 1 / (P.c + P.m) + ∑ i, P.c / (P.c + P.m) * P.w i * (1 / (P.γ i + P.m))

/-- **The condition** for the basic reproduction number `R`: no type that occurs is protected much longer than the average. -/
def LongestBounded (P : Params n) (R : ℝ) : Prop :=
  ∀ i, 0 < P.w i → (P.groupDuration i / P.duration - 1) * (R - 1) ≤ 9

end Params

/-! ## The statements -/

/-- **Every admissible past has exactly one course.** -/
def ExactlyOneCourse : Prop :=
  ∀ (n : ℕ) (P : Params n), P.Valid → ∀ lam : ℝ → ℝ, IsInfectivity P.stillProtected lam →
    ∀ J₀ : ℝ → ℝ, IsPast P.stillProtected J₀ →
      ∃ S F : ℝ → ℝ, IsCourse P.stillProtected lam J₀ S F ∧ (∀ t, 0 ≤ t → 0 ≤ S t ∧ S t ≤ 1 ∧ 0 ≤ F t) ∧
        ∀ S' F' : ℝ → ℝ, IsCourse P.stillProtected lam J₀ S' F' → EqOn S' S (Ici 0) ∧ EqOn F' F (Ici 0)

/-- **The infection always settles** for `1 < R0 ≤ 10`, if no type of protection lasts much longer than the average. Whatever the
infectivity, every course whose past contains infection tends to the equilibrium. -/
def Settling : Prop :=
  ∀ (n : ℕ) (P : Params n), P.Valid → ∀ lam : ℝ → ℝ, IsInfectivity P.stillProtected lam →
    1 < GammaProtection.R0 lam → GammaProtection.R0 lam ≤ 10 → P.LongestBounded (GammaProtection.R0 lam) →
      ∀ J₀ : ℝ → ℝ, IsPast P.stillProtected J₀ → GammaProtection.Infected lam J₀ →
        ∀ S F : ℝ → ℝ, IsCourse P.stillProtected lam J₀ S F →
          Tendsto S atTop (𝓝 (1 / GammaProtection.R0 lam)) ∧
            Tendsto F atTop (𝓝 ((GammaProtection.R0 lam - 1) / P.duration))

/-- **The equilibrium.** For `1 < R0` let `S₁ = 1 / R0` and `F₁ = (R0 - 1) / T`, where `T` is the mean time of protection. A
constant state with infection satisfies `S = 1 - T * (S * F)` and `F = R0 * (S * F)`, and `S₁`, `F₁` is the only one. The constant past
`J₀ = S₁ * F₁` is admissible and contains infection, and the course after it is constant. -/
def OneEquilibrium : Prop :=
  ∀ (n : ℕ) (P : Params n), P.Valid → ∀ lam : ℝ → ℝ, IsInfectivity P.stillProtected lam → 1 < GammaProtection.R0 lam →
    let R := GammaProtection.R0 lam
    let S₁ := 1 / R
    let F₁ := (R - 1) / P.duration
    0 < S₁ ∧ 0 < F₁ ∧
      (∀ S F : ℝ, (S = 1 - P.duration * (S * F) ∧ F = R * (S * F) ∧ F ≠ 0) ↔ S = S₁ ∧ F = F₁) ∧
      IsPast P.stillProtected (fun _ => S₁ * F₁) ∧ GammaProtection.Infected lam (fun _ => S₁ * F₁) ∧
      IsCourse P.stillProtected lam (fun _ => S₁ * F₁) (fun _ => S₁) (fun _ => F₁)

/-- `duration` is the mean time of protection: the integral of the probability of being still protected. It is also the mean of the
durations of all that can happen after an infection, where those without protection after the infectious stage, or dead of natural
causes before its end, have the mean `1 / (c + m)`. The integral for type `i` alone counts also those who die of natural causes in
the infectious stage; `groupDuration` does not. -/
def MeanDurations : Prop :=
  ∀ (n : ℕ) (P : Params n), P.Valid →
    IntegrableOn P.stillProtected (Ioi 0) ∧ ∫ a in Ioi 0, P.stillProtected a = P.duration ∧
    P.stillProtected 0 = 1 ∧ AntitoneOn P.stillProtected (Ici 0) ∧
    (∀ i, ∫ a in Ioi 0, Real.exp (-P.m * a) * P.groupProtected i a =
      1 / (P.c + P.m) + P.c / (P.c + P.m) * (1 / (P.γ i + P.m))) ∧
    P.duration = (1 - ∑ i, P.c / (P.c + P.m) * P.w i) * (1 / (P.c + P.m)) +
      ∑ i, P.c / (P.c + P.m) * P.w i * P.groupDuration i

/-- The sum over all infections before time `t`, those of the past `J₀` and those of the course `S`, `F`. Each counts with the share `q a`
of those to whom something applies time `a` after the infection. -/
noncomputable def sumOver (q J₀ S F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ u in Iio 0, q (t - u) * J₀ u) + ∫ s in 0..t, q (t - s) * (S s * F s)

/-- **The usual equations.** Along every course let `y` be the number of those in the infectious stage and `z i` the number of those with
protection of type `i`, or missing after death from the disease. They are never negative, everybody else is susceptible, and at all
times `t > 0`

`y' = S F - (c + m) y`, `z i' = c (w i) y - (γ i + m) (z i)`, `S' = m - m S - S F + c (1 - ∑ i, w i) y + ∑ i, γ i (z i)`. -/
def OrdinaryEquations : Prop :=
  ∀ (n : ℕ) (P : Params n), P.Valid → ∀ lam : ℝ → ℝ, IsInfectivity P.stillProtected lam →
    ∀ J₀ : ℝ → ℝ, IsPast P.stillProtected J₀ → ∀ S F : ℝ → ℝ, IsCourse P.stillProtected lam J₀ S F →
      let y : ℝ → ℝ := sumOver (fun a => Real.exp (-(P.c + P.m) * a)) J₀ S F
      let z : Fin n → ℝ → ℝ := fun i => sumOver (fun a => P.w i * P.laterProtected i a) J₀ S F
      ∀ t > 0, 0 ≤ y t ∧ (∀ i, 0 ≤ z i t) ∧ S t = 1 - y t - ∑ i, z i t ∧
        HasDerivAt y (S t * F t - (P.c + P.m) * y t) t ∧
        (∀ i, HasDerivAt (z i) (P.c * P.w i * y t - (P.γ i + P.m) * z i t) t) ∧
        HasDerivAt S (P.m - P.m * S t - S t * F t + P.c * (1 - ∑ i, P.w i) * y t + ∑ i, P.γ i * z i t) t

/-- **The condition in words.** If at least the share `(R - 1) / (R + 8)` of all infections leads to types of protection that last as long
as type `k`, and no other type that occurs lasts longer, the condition holds. -/
def ShareSuffices : Prop :=
  ∀ (n : ℕ) (P : Params n), P.Valid → ∀ R > 1, ∀ k, (∀ i, 0 < P.w i → P.γ k ≤ P.γ i) →
    (R - 1) / (R + 8) ≤ ∑ i with P.γ i = P.γ k, P.c / (P.c + P.m) * P.w i → P.LongestBounded R

/-- Time in weeks: the infectious stage has mean one week, people live for `3900` weeks on average. After the infection a third
is protected for life, the others for one year on average. -/
noncomputable def example₁ : Params 2 := ⟨1, 1 / 3900, ![1 / 3, 2 / 3], ![0, 1 / 52]⟩

/-- **An example in numbers**: `example₁` is admissible, and the condition holds for every `R0` up to `5`. -/
def ExampleInNumbers : Prop := example₁.Valid ∧ ∀ R, 1 < R → R ≤ 5 → example₁.LongestBounded R

/-- The assumptions on the infectivity and the past can be satisfied together, for all admissible parameters and every `R > 0`,
also if nobody is infectious before a given time `τ`, and with a past after which not everybody is protected at time `0`. -/
def ExampleTheorem : Prop :=
  ∀ (n : ℕ) (P : Params n), P.Valid → ∀ R > 0, ∀ τ ≥ 0, ∃ lam : ℝ → ℝ, IsInfectivity P.stillProtected lam ∧
    GammaProtection.R0 lam = R ∧ (∀ a ∈ Ico 0 τ, lam a = 0) ∧
    ∃ J₀ : ℝ → ℝ, IsPast P.stillProtected J₀ ∧ GammaProtection.Infected lam J₀ ∧
      ∫ u in Iio 0, P.stillProtected (-u) * J₀ u < 1

end SIRS.MixedProtection
