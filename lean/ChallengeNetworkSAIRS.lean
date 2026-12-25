module

public import Mathlib

/-!
# Networks of cities, two infectious stages, vaccination, deaths: the epidemic threshold and global stability

**The question.** An infection runs through two stages, and people can infect others in both. Immunity comes from
recovery or from vaccination, and it may fade. The disease may kill. Many cities infect each other. Does such an
epidemic settle at one level in every city, or can it swing forever? Here it is proved that it settles in this model,
under conditions on the cities in which the disease kills. The main one: the immune have at most as high an additional
death rate as the infected. Without it the epidemic can fail to settle.

**The model** extends the multi-group SAIRS model of S. Ottaviano, M. Sensi and S. Sottile, *Global stability of
multi-group SAIRS epidemic models* (Math. Methods Appl. Sci. 2023, arXiv:2202.02993). `S i`, `A i`, `I i`, `R i` are the
numbers of people in city `i` who are susceptible, in the first stage (in the paper: asymptomatic), in the second
stage (symptomatic) and immune:

  `S i' = μ i * (1 - p i) - (∑ j, (βA i j * A j + βI i j * I j)) * S i - (μ i + ν i) * S i + γ i * R i`
  `A i' = (∑ j, (βA i j * A j + βI i j * I j)) * S i - (α i + δA i + μ i + mA i) * A i`
  `I i' = α i * A i - (δI i + μ i + mI i) * I i`
  `R i' = μ i * p i + δA i * A i + δI i * I i + ν i * S i - (γ i + μ i + mR i) * R i`

Added here are `mA`, `mI`, `mR`, additional death rates of the two infected stages and of the immune, and `p`, the
vaccinated fraction of the newborn. People are born at a constant rate, also if the disease kills. Numbers are counted
in units of the size that the city has without additional deaths. The size of a city may change, and infection depends
on the number of infected people, not on their fraction of the present population. A city with `μ i = 0` is closed:
nobody is born or dies there, and its size is `1`. Without additional deaths and with sizes `1`, `p = 0`, this is the
model of the paper.

**The assumptions** (`Rates.Valid`): no rate is negative, and `p ≤ 1`; `α` and `δI + μ` are positive in every city;
some people become susceptible in every city, `0 < γ + μ * (1 - p)`; and an infection can get from every city to every
city, directly or through others. All rates may differ between cities. One city is included, `n = 1`.

**The condition** (`Rates.Covered`) on every city, used only for stability and convergence if `1 < R0`. At least one of
three things holds: nobody dies from additional causes; or immunity lasts for life; or people recover from the second
stage, and either the susceptible are not vaccinated (the newborn may be), or the immune have at most as high an
additional death rate as the infected of each of the two stages and one of two inequalities holds. Different cities may
satisfy different parts.

**The basic reproduction number** `R0` is the spectral radius of the matrix `r.nextGen`. Its entry `(i, j)` is the
average number of people in city `i` whom one infected person from city `j` infects over both stages, as long as
nobody else is infected and vaccination has reached its steady state (counted in the units above, which does not
change `R0`).

**The results.**

* `solutions`: every admissible start has exactly one solution for `t ≥ 0`.
* `extinction`: if `R0 ≤ 1`, there is no equilibrium with infection. The infection dies out from every start. The last
  sentence is not proved if in some city three things come together: the susceptible are vaccinated, immunity fades, and
  the immune have a higher additional death rate than the infected of one of the two stages.
* `convergence`: if `1 < R0`, there is exactly one equilibrium with infection. If every city is `Covered`, it is stable,
  and every solution that starts with somebody who can still infect others converges to it. Solutions
  that start with nobody who can still infect others converge to the state without infection, which is not stable; this
  needs no condition on the cities.
* `not_every_solution_converges`: there is a network with `1 < R0`, not all cities `Covered`, in which some solution with
  infection converges to no state. So the condition cannot simply be dropped.

So if every city is `Covered`, **every solution converges to an equilibrium**, and with these constant rates no
solution has waves that go on forever. Waves that die down are not excluded.

**Not proved here.** What happens for `1 < R0` if some city is not `Covered`, except for the parts above. Such a city
has additional deaths and fading immunity, and at least one of three things holds: nobody recovers from the second
stage; or the susceptible are vaccinated and the immune have a higher additional death rate than the infected of one of
the two stages; or the susceptible are vaccinated and both inequalities fail. In the last case the first stage lasts
shorter on average than the second stage, and so does immunity (deaths included). For the first case we know one formal
proof by others in a special case, a malaria model; we have not checked it. In the second case convergence can fail, by
`not_every_solution_converges`; this is proved only for networks in which the infected have no additional deaths. If no
city is of this second kind, we know no counterexample. For `R0 ≤ 1` only the case named above at `extinction` is
missing.

**What was known.** The paper has no additional deaths and no vaccination of the newborn, and takes `α`, `δA`, `δI`, `γ`
equal in all groups. With `R0` as defined here, the statements contain its theorems on extinction, on the number of
equilibria and on global stability for rates allowed by `Rates.Valid`, and the case `δA ≠ δI` with fading immunity that
it leaves open. The formula for `R0` printed there differs from ours if death rates differ between groups. Earlier
formal proofs by others for one city, for the Ross-Macdonald malaria model with deaths and for the multi-group SIR model
overlap with the statements here. We have checked none of them. All of this is explained, with links, in
`palomar-netzsatz/formalization.yaml`.

**Not contained.** Infection that depends on the fraction of infected people in a changing population; rates that
change with time; travel; chance; and any statement on how long the convergence takes. Waves may come before it.

All proofs are gaps in this file, on purpose. They are in `SolutionNetworkSAIRS.lean`. Statements and proofs were
written by an AI model, and no mathematician has read them.
-/

@[expose] public section

open Set Filter Topology

namespace NetworkSAIRS

/-! ## The model -/

/-- The rates of the model with `n` cities. All of them may differ from city to city. -/
structure Rates (n : ℕ) where
  /-- `βA i j` is the infection rate from people in stage `A` in city `j` to people in city `i`. -/
  βA : Matrix (Fin n) (Fin n) ℝ
  /-- `βI i j` is the infection rate from people in stage `I` in city `j` to people in city `i`. -/
  βI : Matrix (Fin n) (Fin n) ℝ
  /-- Rates of the step from stage `A` to stage `I`. -/
  α : Fin n → ℝ
  /-- Recovery rates from stage `A`. -/
  δA : Fin n → ℝ
  /-- Recovery rates from stage `I`. -/
  δI : Fin n → ℝ
  /-- Rates at which immunity is lost. For `γ i = 0` it lasts for life. -/
  γ : Fin n → ℝ
  /-- Vaccination rates of the susceptible. -/
  ν : Fin n → ℝ
  /-- Birth rates, equal to the natural death rates. -/
  μ : Fin n → ℝ
  /-- The vaccinated fraction of the newborn. -/
  p : Fin n → ℝ
  /-- Additional death rates in stage `A`. -/
  mA : Fin n → ℝ
  /-- Additional death rates in stage `I`. -/
  mI : Fin n → ℝ
  /-- Additional death rates of the immune, the recovered and the vaccinated alike. -/
  mR : Fin n → ℝ

variable {n : ℕ}

namespace Rates

/-- The standing assumptions: no rate is negative, `p i ≤ 1`, `α i` and `δI i + μ i` are positive, and the network is
connected in the sense that an infection can get from every city to every city, directly or through others, by people
in either stage. For one city this means `0 < βA + βI`. `renewal` says that some people become susceptible: immunity
is lost, or there are births and not all newborn are vaccinated. `closed`: without births nobody dies. -/
structure Valid (r : Rates n) : Prop where
  βA_nonneg : ∀ i j, 0 ≤ r.βA i j
  βI_nonneg : ∀ i j, 0 ≤ r.βI i j
  irreducible : (r.βA + r.βI).IsIrreducible
  α_pos : ∀ i, 0 < r.α i
  δA_nonneg : ∀ i, 0 ≤ r.δA i
  δI_nonneg : ∀ i, 0 ≤ r.δI i
  γ_nonneg : ∀ i, 0 ≤ r.γ i
  ν_nonneg : ∀ i, 0 ≤ r.ν i
  μ_nonneg : ∀ i, 0 ≤ r.μ i
  p_nonneg : ∀ i, 0 ≤ r.p i
  p_le_one : ∀ i, r.p i ≤ 1
  mA_nonneg : ∀ i, 0 ≤ r.mA i
  mI_nonneg : ∀ i, 0 ≤ r.mI i
  mR_nonneg : ∀ i, 0 ≤ r.mR i
  leave_I : ∀ i, 0 < r.δI i + r.μ i
  renewal : ∀ i, 0 < r.γ i + r.μ i * (1 - r.p i)
  closed : ∀ i, r.μ i = 0 → r.mA i = 0 ∧ r.mI i = 0 ∧ r.mR i = 0

/-- **The condition on city `i`** for stability and convergence if `1 < R0`. One of three things holds.

* There are no additional deaths.
* Immunity lasts for life.
* People recover from stage `I`, and either the susceptible are not vaccinated, or the immune have at most as high an
  additional death rate as the infected of each of the two stages and one of two inequalities holds. The first one
  holds, for example, if stage `A` lasts on average at least as long as stage `I`, the second one if immunity does. Here
  deaths count as leaving, so this means `α i + δA i + mA i ≤ δI i + mI i` and `γ i + mR i ≤ δI i + mI i`. The first one
  also holds if `δA i ≤ δI i` and `mA i ≤ mI i`, or if `δA i = 0`. For the second one `γ i ≤ δI i` is enough, because
  `mR i ≤ mI i`. -/
def Covered (r : Rates n) (i : Fin n) : Prop :=
  (r.mA i = 0 ∧ r.mI i = 0 ∧ r.mR i = 0) ∨ r.γ i = 0 ∨
    (0 < r.δI i ∧ (r.ν i = 0 ∨ (r.mR i ≤ r.mA i ∧ r.mR i ≤ r.mI i ∧
      (r.δA i * (r.α i + r.δA i + r.mA i) ≤ r.δA i * (r.δI i + r.mI i) + r.α i * r.δI i ∨
        r.δA i * (r.γ i + r.mR i) ≤ r.δA i * (r.δI i + r.mI i) + r.α i * r.δI i))))

/-- The number of susceptible people in city `i` without infection. -/
noncomputable def S₀ (r : Rates n) (i : Fin n) : ℝ :=
  if r.μ i = 0 then r.γ i / (r.γ i + r.ν i)
  else r.μ i * (r.γ i + r.μ i + r.mR i - r.p i * (r.μ i + r.mR i))
    / (r.μ i * (r.γ i + r.μ i + r.mR i) + r.ν i * (r.μ i + r.mR i))

/-- The number of immune people in city `i` without infection, due to vaccination alone. -/
noncomputable def R₀ (r : Rates n) (i : Fin n) : ℝ :=
  (r.μ i * r.p i + r.ν i * r.S₀ i) / (r.γ i + r.μ i + r.mR i)

/-- The next-generation matrix: the expected number of infections in city `i`, where `S₀ i` people are susceptible,
caused by one newly infected person of city `j` during both stages, in the units of the two cities. -/
noncomputable def nextGen (r : Rates n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => r.S₀ i * (r.βA i j / (r.α j + r.δA j + r.μ j + r.mA j)
    + r.βI i j * r.α j / ((r.α j + r.δA j + r.μ j + r.mA j) * (r.δI j + r.μ j + r.mI j)))

/-- The basic reproduction number: the spectral radius of the next-generation matrix. -/
noncomputable def R0 (r : Rates n) : ENNReal :=
  spectralRadius ℂ (r.nextGen.map (algebraMap ℝ ℂ))

/-- New infections in city `i` per susceptible person and unit of time. -/
def force (r : Rates n) (A I : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (r.βA i j * A j + r.βI i j * I j)

/-- Right-hand side of the equation for `S i`, the susceptible of city `i`. -/
def dS (r : Rates n) (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.μ i * (1 - r.p i) - r.force A I i * S i - (r.μ i + r.ν i) * S i + r.γ i * R i

/-- Right-hand side of the equation for `A i`, the first stage of the infection. -/
def dA (r : Rates n) (S A I _R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.force A I i * S i - (r.α i + r.δA i + r.μ i + r.mA i) * A i

/-- Right-hand side of the equation for `I i`, the second stage of the infection. -/
def dI (r : Rates n) (_S A I _R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.α i * A i - (r.δI i + r.μ i + r.mI i) * I i

/-- Right-hand side of the equation for `R i`, the immune. -/
def dR (r : Rates n) (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.μ i * r.p i + r.δA i * A i + r.δI i * I i + r.ν i * S i - (r.γ i + r.μ i + r.mR i) * R i

/-- The functions of time `S A I R` solve the `4 n` equations for all `t ≥ 0`. At `t = 0` the derivative is
one-sided, and values at `t < 0` play no role. -/
def Solves (r : Rates n) (S A I R : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun t => S t i) (r.dS (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => A t i) (r.dA (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => I t i) (r.dI (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => R t i) (r.dR (S t) (A t) (I t) (R t) i) (Ici 0) t

/-- Somebody can still infect others: somebody is in stage `A`, or somebody is in stage `I` in a city whose
stage `I` infects people anywhere. -/
def Infectious (r : Rates n) (A I : Fin n → ℝ) : Prop :=
  ∃ i, 0 < A i ∨ (0 < I i ∧ ∃ k, 0 < r.βI k i)

/-- **Admissible states**: no number is negative, and a closed city has the size `1`. A city with births may start with
any size. -/
def Admissible (r : Rates n) (S A I R : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ S i ∧ 0 ≤ A i ∧ 0 ≤ I i ∧ 0 ≤ R i ∧ (r.μ i = 0 → S i + A i + I i + R i = 1)

/-- An equilibrium with infection: an admissible state in which nothing changes and somebody is infected. -/
def Endemic (r : Rates n) (S A I R : Fin n → ℝ) : Prop :=
  r.Admissible S A I R ∧
  (∀ i, r.dS S A I R i = 0 ∧ r.dA S A I R i = 0 ∧ r.dI S A I R i = 0 ∧ r.dR S A I R i = 0) ∧
  ∃ i, A i ≠ 0 ∨ I i ≠ 0

/-- **Stability** of the state `(Sₑ, Aₑ, Iₑ, Rₑ)`: a solution with an admissible start close enough to this state
stays as close to it as desired at all times `t ≥ 0`. -/
def Stable (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → r.Admissible (S 0) (A 0) (I 0) (R 0) →
    (∀ i, |S 0 i - Sₑ i| < η ∧ |A 0 i - Aₑ i| < η ∧ |I 0 i - Iₑ i| < η ∧ |R 0 i - Rₑ i| < η) →
    ∀ t, 0 ≤ t → ∀ i,
      |S t i - Sₑ i| < ε ∧ |A t i - Aₑ i| < ε ∧ |I t i - Iₑ i| < ε ∧ |R t i - Rₑ i| < ε

/-- **Attraction**: every solution with an admissible start and somebody who can still infect others converges to
the state `(Sₑ, Aₑ, Iₑ, Rₑ)`. All starts with only positive numbers are among them, if there is a city. -/
def Attracts (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → r.Admissible (S 0) (A 0) (I 0) (R 0) → r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ)

/-- **The other starts**: every solution with an admissible start and nobody who can still infect others converges to the
state without infection. The starts here and in `Attracts` are together all admissible starts. -/
def Fades (r : Rates n) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → r.Admissible (S 0) (A 0) (I 0) (R 0) → ¬ r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 r.S₀) ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 r.R₀)

/-- **Extinction**: every solution with an admissible start converges to the state without infection. -/
def DiesOut (r : Rates n) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ, r.Solves S A I R → r.Admissible (S 0) (A 0) (I 0) (R 0) →
    Tendsto S atTop (𝓝 r.S₀) ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 r.R₀)

end Rates

/-! ## The results -/

/-- **Solutions.** Every admissible start has a solution for all `t ≥ 0`. It stays admissible, and it is the only one,
among all solutions of the equations. -/
theorem solutions (r : Rates n) (hr : r.Valid) (s a i q : Fin n → ℝ) (h : r.Admissible s a i q) :
    ∃ S A I R : ℝ → Fin n → ℝ, (S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = q) ∧ r.Solves S A I R ∧
      (∀ t, 0 ≤ t → r.Admissible (S t) (A t) (I t) (R t)) ∧
      ∀ S' A' I' R' : ℝ → Fin n → ℝ, S' 0 = s ∧ A' 0 = a ∧ I' 0 = i ∧ R' 0 = q → r.Solves S' A' I' R' →
        ∀ t, 0 ≤ t → S' t = S t ∧ A' t = A t ∧ I' t = I t ∧ R' t = R t := by
  sorry

/-- **If `R0 ≤ 1`, the infection dies out.** There is no equilibrium with infection. If in every city the susceptible
are not vaccinated, or immunity lasts for life, or the immune have at most as high an additional death rate as the
infected of each of the two stages, then the state without infection is stable, and every solution converges to it.
Every city that is `Covered` is of this kind. -/
theorem extinction (r : Rates n) (hr : r.Valid) (hR0 : r.R0 ≤ 1) :
    (∀ S A I R : Fin n → ℝ, ¬ r.Endemic S A I R) ∧
      ((∀ i, r.ν i = 0 ∨ r.γ i = 0 ∨ (r.mR i ≤ r.mA i ∧ r.mR i ≤ r.mI i)) → r.Stable r.S₀ 0 0 r.R₀ ∧ r.DiesOut) := by
  sorry

/-- **If `1 < R0`, the infection settles.** The state without infection is not stable. All solutions that start with
nobody who can still infect others converge to it. There is exactly one equilibrium with infection. There all cities
have susceptible people, fewer than without infection, and people in both stages, and immune people if anybody there
ever becomes immune. If every city is `Covered`, this equilibrium is stable, and every solution that starts with
somebody who can still infect others converges to it. -/
theorem convergence (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0) :
    ¬ r.Stable r.S₀ 0 0 r.R₀ ∧ r.Fades ∧
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧
      (∀ S' A' I' R' : Fin n → ℝ, r.Endemic S' A' I' R' → S' = S ∧ A' = A ∧ I' = I ∧ R' = R) ∧
      (∀ i, 0 < S i ∧ S i < r.S₀ i ∧ 0 < A i ∧ 0 < I i ∧
        (0 < r.μ i * r.p i ∨ 0 < r.δA i ∨ 0 < r.δI i ∨ 0 < r.ν i → 0 < R i)) ∧
      ((∀ i, r.Covered i) → r.Stable S A I R ∧ r.Attracts S A I R) := by
  sorry

/-- **The condition cannot simply be dropped.** There is a network with `1 < R0` and a solution, starting with somebody
who can still infect others, that converges to no state at all. In every city that is not `Covered`, immunity fades, the
susceptible are vaccinated and the immune, but not the infected, die from additional causes. In every city people recover
equally fast from both stages, so the first inequality in `Covered` holds. The statement does not say how many starts
behave in this way. The network behind it has 400 cities and rates that no disease has. -/
theorem not_every_solution_converges : ∃ (n : ℕ) (r : Rates n), r.Valid ∧ 1 < r.R0 ∧
    (∀ i, r.p i = 0 ∧ r.mA i = 0 ∧ r.mI i = 0 ∧ 0 < r.δI i ∧ r.δA i = r.δI i) ∧
    (∀ i, r.Covered i ∨ (0 < r.γ i ∧ 0 < r.ν i ∧ 0 < r.mR i)) ∧
    ∃ S A I R : ℝ → Fin n → ℝ, r.Solves S A I R ∧ r.Admissible (S 0) (A 0) (I 0) (R 0) ∧
      r.Infectious (A 0) (I 0) ∧ ∀ Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ,
        ¬ (Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ)) := by
  sorry

end NetworkSAIRS
