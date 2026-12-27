module

public import SIRS.InfectionAge.Statement

@[expose] public section

/-!
# SIRS with a fixed time of protection: permanent waves (statement)

The proofs are in `Main.lean` and `Compare.lean`.

One closed population of size 1, without births and deaths. The course of an infection is given by two functions of the
time `a` since the infection:

* `Q a` is the probability of being still protected at time `a`,
* `lam a` is the mean infectivity at time `a`.

`J₀ u`, for `u < 0`, is the number of infections per unit of time at the time `u` before the start. From time `0` on, the
susceptible fraction `S` and the force of infection `F` satisfy

`S t = 1 - ∫ u in Iio 0, Q (t - u) * J₀ u - ∫ s in 0..t, Q (t - s) * (S s * F s)`,
`F t = ∫ u in Iio 0, lam (t - u) * J₀ u + ∫ s in 0..t, lam (t - s) * (S s * F s)`.

The first line says that everybody is susceptible who is not protected by an earlier infection.

**Two choices of `Q`.** For `Q = P.stillProtected` these are the equations of `SIRS.InfectionAge` with `m = 0`: the protection
of the ordinary SIRS model, two stages of random, exponential duration (`OrdinaryCase`). There `Settling` holds: for
`1 < R0` every course that contains infection tends to the equilibrium. Here the other choice is `Q = fixedTime r`:
everybody is protected for exactly the time `r`.

**Infectivity.** The mean infectivity is `R` during the first unit of time after the infection and `0` afterwards (`oneUnit R`),
so `R` is the basic reproduction number. With `Q = fixedTime r` and `1 < r` this is the model in which everybody is infectious
for exactly one unit of time, at the constant rate `R`, and then immune for the time `r - 1`: the unit of time is the duration
of the infectious period. With `Q = P.stillProtected` the protection of some ends before the time `1`. Nobody infects
others beyond the own protection, so there the others have to infect more. Only the mean `lam a` enters the equations.

**Statements.**

* `WavesExist`: with a fixed time of protection there are permanent waves, with arbitrarily large swings, and also with
  arbitrarily long protection.
* `WaveInNumbers`: one of them has protection between 2.2 and 2.4 times as long as the infectious period and `R0` between
  3.2 and 3.6; the largest force of infection is at least 1.5 times the smallest one.
* `OnlyTheDistributionMatters`: the same mean infectivity at every time since the infection, the same number of infections at
  every earlier time and the same mean time of protection as in any such wave, but with the protection of the ordinary SIRS
  model: the course tends to the equilibrium. Who infects how many necessarily changes with the protection, and so does the
  susceptible fraction at time `0`.
* `UniqueCourse`: the past determines the course, so the wave is the only course with its past.
* `OrdinaryCase`: for `Q = P.stillProtected` every course in the sense of `SIRS.InfectionAge` whose start comes from a past `J₀`
  satisfies the equations above. `SIRS.InfectionAge` also admits starts that come from no past.

It is not stated that waves are stable, that other pasts lead to waves, or for which `r` and `R` there are waves. That there
are waves in models with a fixed time of protection has long been known, and so has the elliptic function used in the proof,
as a travelling wave of the Volterra lattice; see `literatur/2026-12-27_feste-schutzdauer-wellen.md`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.FixedProtection

/-! ## The model -/

/-- The admissible pasts for the protection `Q`. Only the values of `J₀` at times `u < 0` matter. -/
structure IsPast (Q J₀ : ℝ → ℝ) : Prop where
  measurable : Measurable J₀
  nonneg : ∀ u < 0, 0 ≤ J₀ u
  bounded : ∃ C, ∀ u < 0, J₀ u ≤ C
  /-- At time `0` at most everybody is protected. -/
  protected_le_one : ∫ u in Iio 0, Q (-u) * J₀ u ≤ 1

/-- `S` and `F` are the susceptible fraction and the force of infection from time `0` on, after the past `J₀`. -/
structure IsCourse (Q lam J₀ S F : ℝ → ℝ) : Prop where
  S_continuous : ContinuousOn S (Ici 0)
  F_measurable : Measurable F
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, |F t| ≤ C
  /-- Everybody is susceptible who is not protected by an earlier infection. -/
  S_eq : ∀ t, 0 ≤ t → S t = 1 - (∫ u in Iio 0, Q (t - u) * J₀ u) - ∫ s in 0..t, Q (t - s) * (S s * F s)
  /-- Those infected at time `s` contribute `lam (t - s)` at time `t`. -/
  F_eq : ∀ t, 0 ≤ t → F t = (∫ u in Iio 0, lam (t - u) * J₀ u) + ∫ s in 0..t, lam (t - s) * (S s * F s)

/-- Everybody is protected for exactly the time `r`. -/
noncomputable def fixedTime (r a : ℝ) : ℝ := if a < r then 1 else 0

/-- Everybody is infectious for exactly one unit of time, at the constant rate `R`. -/
noncomputable def oneUnit (R a : ℝ) : ℝ := if a < 1 then R else 0

/-- After the past `J₀`, in which there were infections only during the last time `r`, the infection with a fixed time `r` of
protection and basic reproduction number `R` goes through the same wave again and again, with period `p`. The largest
values of `S` and `F` are at least `q` times the smallest ones. -/
structure IsWave (r R p q : ℝ) (J₀ S F : ℝ → ℝ) : Prop where
  past : IsPast (fixedTime r) J₀
  past_eq_zero : ∀ u ≤ -r, J₀ u = 0
  course : IsCourse (fixedTime r) (oneUnit R) J₀ S F
  S_pos : ∀ t, 0 ≤ t → 0 < S t
  S_lt_one : ∀ t, 0 ≤ t → S t < 1
  F_pos : ∀ t, 0 ≤ t → 0 < F t
  period_pos : 0 < p
  S_periodic : ∀ t, 0 ≤ t → S (t + p) = S t
  F_periodic : ∀ t, 0 ≤ t → F (t + p) = F t
  /-- The past belongs to the same wave: moved by whole periods to times from `0` on, the infections in it are those of the
  course. Before `-r` there are none, see `past_eq_zero`. -/
  past_fits : ∀ u ∈ Ioo (-r) 0, ∀ k : ℕ, 0 ≤ u + k * p → J₀ u = S (u + k * p) * F (u + k * p)
  S_swing : ∃ t₁ ≥ 0, ∃ t₂ ≥ 0, q * S t₂ ≤ S t₁
  F_swing : ∃ t₁ ≥ 0, ∃ t₂ ≥ 0, q * F t₂ ≤ F t₁
  /-- The course does not settle, neither at an equilibrium nor anywhere else. -/
  S_no_limit : ¬ ∃ s, Tendsto S atTop (𝓝 s)
  F_no_limit : ¬ ∃ f, Tendsto F atTop (𝓝 f)

/-! ## The statements -/

/-- **Permanent waves.** For every `n ≥ 1` and every `q` there are a time `r > 2 * n - 1` of protection, an `R > 1` and a wave with
swing at least `q` that has the period `(r + 1) / n`. It is not stated that this is the smallest period. -/
def WavesExist : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ q : ℝ, ∃ r > 2 * (n : ℝ) - 1, ∃ R > 1, ∃ J₀ S F : ℝ → ℝ, IsWave r R ((r + 1) / n) q J₀ S F

/-- **A wave in numbers**, all in units of the infectious period. -/
def WaveInNumbers : Prop :=
  ∃ r ∈ Icc (2.2 : ℝ) 2.4, ∃ R ∈ Icc (3.2 : ℝ) 3.6, ∃ J₀ S F : ℝ → ℝ, IsWave r R (r + 1) 1.5 J₀ S F

/-- **Only the distribution of the time of protection matters.** Take the mean infectivity and the past of any wave, and replace
the fixed time `r` of protection by the protection of the ordinary SIRS model with the same mean `r`, two exponential stages
of mean `r / 2`. Then the past is still admissible, there is a course, and it tends to the equilibrium with infection.

"The same past" means: the same number `J₀ u` of infections at every earlier time `u`, none before `-r`. These infections
protect for other times now, so `S' 0` differs from `S 0`, while `F' 0 = F 0`. "The same infectivity" means: the same mean
infectivity at every time since the infection. Who infects how many necessarily changes with the protection. -/
def OnlyTheDistributionMatters : Prop :=
  ∀ r > 1, ∀ R > 1, ∀ p q : ℝ, ∀ J₀ S F : ℝ → ℝ, IsWave r R p q J₀ S F →
    let P : InfectionAge.Params := ⟨2 / r, 2 / r, 0, oneUnit R⟩
    P.Valid ∧ P.R0 = R ∧ P.duration = r ∧ (∫ a in Ioi 0, fixedTime r a) = r ∧ IsPast P.stillProtected J₀ ∧
    (∃ S' F' : ℝ → ℝ, IsCourse P.stillProtected (oneUnit R) J₀ S' F') ∧
    ∀ S' F' : ℝ → ℝ, IsCourse P.stillProtected (oneUnit R) J₀ S' F' →
      Tendsto S' atTop (𝓝 (1 / R)) ∧ Tendsto F' atTop (𝓝 ((R - 1) / r))

/-- **The past determines the course**, for all bounded measurable `Q` and `lam`. -/
def UniqueCourse : Prop :=
  ∀ Q lam : ℝ → ℝ, Measurable Q → Measurable lam → (∃ C, ∀ a, 0 ≤ a → |Q a| ≤ C) → (∃ C, ∀ a, 0 ≤ a → |lam a| ≤ C) →
    ∀ J₀ S F S' F' : ℝ → ℝ, IsCourse Q lam J₀ S F → IsCourse Q lam J₀ S' F' →
      EqOn S' S (Ici 0) ∧ EqOn F' F (Ici 0)

/-- The start in the sense of `SIRS.InfectionAge` that belongs to the past `J₀`: those still in the first stage, those still in
the second stage, and the force of infection that they exert. -/
noncomputable def startOf (P : InfectionAge.Params) (J₀ : ℝ → ℝ) : InfectionAge.Start where
  y₀ := ∫ u in Iio 0, Real.exp (-P.c * -u) * J₀ u
  z₀ := ∫ u in Iio 0, (P.stillProtected (-u) - Real.exp (-P.c * -u)) * J₀ u
  F₀ t := ∫ u in Iio 0, P.lam (t - u) * J₀ u

/-- **The ordinary SIRS model is a special case.** Without births and deaths, every admissible past gives an admissible start of
`SIRS.InfectionAge`, and every course there is a course in the sense of this file. -/
def OrdinaryCase : Prop :=
  ∀ P : InfectionAge.Params, P.Valid → P.m = 0 → ∀ J₀ : ℝ → ℝ, IsPast P.stillProtected J₀ →
    (startOf P J₀).Valid ∧ ∀ y z F : ℝ → ℝ, InfectionAge.IsCourse P (startOf P J₀) y z F →
      IsCourse P.stillProtected P.lam J₀ (fun t => 1 - y t - z t) F

end SIRS.FixedProtection
