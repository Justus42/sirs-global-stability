module

public import Mathlib

/-!
# Equilibria and their stability in an SIRS epidemic model with age structure

**The question.** People catch an infection, recover, are immune for a while and can catch it again. How easily they
are infected, how fast they recover, how fast immunity is lost and how strongly they infect others depends on their age.
Does such an infection always settle at the same level? K. Okuwa, H. Inaba and T. Kuniya, *Mathematical analysis for an
age-structured SIRS epidemic model* (Math. Biosci. Eng. 16(5), 2019, 6071–6102, doi 10.3934/mbe.2019304), write in
section 8 that they do not know whether the equilibrium with infection is unique, even for separable mixing.

**The model** is system (2.1) of that paper. Numbers in brackets below are those of the paper. `S t a`, `I t a`, `R t a`
are the densities of susceptible, infected and immune people of age `a` at time `t`:

`(∂/∂t + ∂/∂a) S = -(μ a + force) * S + δ a * R`
`(∂/∂t + ∂/∂a) I = force * S - (μ a + γ a) * I`
`(∂/∂t + ∂/∂a) R = γ a * I - (μ a + δ a) * R`

`S t 0 = ∫ m * (S + I + R)`, `I t 0 = R t 0 = 0`, `force = ∫ β a σ * I t σ dσ`, all integrals over the ages from `0` to
the maximal age `ω`. The disease does not kill, everybody is born susceptible, and the size and age distribution of the
population do not change.

**The assumptions** are those of the paper (`Params.Valid`: section 2 and Assumption 3.3) and separable mixing,
`β a σ = β₁ a * β₂ σ` (`Params.Separable`: Assumption 3.8). The bounds and the product form are required at every age, in
the paper at almost every age. `R0` is the spectral radius of the next generation operator (`Params.HasR0`).

**The results.**

* `exactly_one_equilibrium`: if at almost every age `γ ≤ 2 * δ`, so that, at the rates of that age, the mean duration `1 / δ`
  of immunity is at most twice the mean duration `1 / γ` of the infection, there is exactly one equilibrium with infection for `1 < R0`, and
  none for `R0 ≤ 1`.
* `every_start_settles`: if moreover `1 < R0`, every start with infected people has exactly one solution, and this
  solution tends to that equilibrium, uniformly in age.
* `factor_two_is_sharp`: for every `c > 2` there are parameters with `γ = c * δ` at every age, `1 < R0` and at least three
  equilibria with infection. The maximal age `ω` and the other rates may depend on `c` and `δ`. What matters is `ω * δ`,
  the maximal age measured in mean durations of immunity: 2 is the sharp factor if this number may be arbitrarily large. If
  it is bounded, a larger factor may still give uniqueness; nothing is said about that.
* `unique_iff_factor_le_two`: both sides together.
* `two_stable_levels`: an example with two equilibria with infection that are both stable and both attract every solution
  that is near them at some time. `level_between`: a third equilibrium lies between them. `starts_near_the_levels`: every
  start near one of the two has exactly one solution, and it tends to that equilibrium.
* `at_most_one_low_level`: for long immunity, if at almost every age `γ ≥ γ₀` and `δ ≤ δ₀` with `δ₀ ≤ γ₀`, there is at most
  one equilibrium with infection whose force of infection is at most `(√γ₀ - √δ₀) ^ 2` at almost every age.
  `low_level_in_numbers`: if the infection lasts on average at most 14 days and immunity at least half a year, this holds
  for a force of infection of at most 13 per year. `exactly_one_if_transmission_is_weak`: in this case there is exactly one
  equilibrium with infection if `1 < R0` and the force of infection could never exceed 1.5 times a lower bound of the
  recovery rate, not even if everybody were infected.

**What is not said.** The rates of the examples are artificial, and nothing follows for real diseases. Nothing is said
about how large `ω * δ` has to be, about the exact number of equilibria in the examples, about the stability of the
equilibria in `factor_two_is_sharp`, about the speed of convergence, and about starts far from both levels. For long
immunity nothing is said about equilibria with a larger force of infection, about stability and about solutions that
depend on time; 14 days and half a year are assumptions for every age, not measured values, and a bound for `R0` alone
is not claimed to suffice. That there is an equilibrium with infection for `1 < R0` and none for `R0 ≤ 1` is Theorem 3.7
of the paper, and that every start has exactly one solution is Proposition 2.2. Whether the other results were known is
not claimed either way; see `palomar-altersstruktur/EXPLAINER.md`.

Two notions of equilibrium occur. In `IsEquilibrium` finitely many ages are exempt from the equations, in
`IsEquilibriumAE` a null set of ages. For parameters that satisfy the assumptions every equilibrium of the first kind is
one of the second. So the examples of `factor_two_is_sharp` satisfy the stronger notion, and uniqueness in
`exactly_one_equilibrium` holds among the larger class.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace AgeSIRS

/-! ## The model and its assumptions -/

/-- The data of the model. Only the values for ages between `0` and `ω` matter. -/
structure Params where
  /-- The maximal age. -/
  ω : ℝ
  /-- The number of births per unit of time. -/
  B : ℝ
  /-- The birth rate at each age. -/
  m : ℝ → ℝ
  /-- The death rate at each age. -/
  μ : ℝ → ℝ
  /-- The recovery rate at each age. -/
  γ : ℝ → ℝ
  /-- The rate at which immunity is lost at each age. -/
  δ : ℝ → ℝ
  /-- `β a σ` is the transmission rate from infected people of age `σ` to susceptible people of age `a`. -/
  β : ℝ → ℝ → ℝ

namespace Params

/-- The probability of being alive at age `a`, (2.4). It is set to `0` from age `ω` on, because there the
integral of `μ` is infinite. -/
noncomputable def survival (P : Params) (a : ℝ) : ℝ :=
  if a < P.ω then Real.exp (-∫ σ in 0..a, P.μ σ) else 0

/-- The density of the population at age `a`, `N` in (2.6). -/
noncomputable def pop (P : Params) (a : ℝ) : ℝ := P.B * P.survival a

/-- `β`, set to `0` outside the ages between `0` and `ω`, as in Assumption 3.3.2. -/
noncomputable def βext (P : Params) (a σ : ℝ) : ℝ :=
  if a ∈ Ioo 0 P.ω ∧ σ ∈ Ioo 0 P.ω then P.β a σ else 0

/-- The assumptions of the paper in section 2 and Assumption 3.3. -/
structure Valid (P : Params) : Prop where
  ω_pos : 0 < P.ω
  B_pos : 0 < P.B
  m_measurable : Measurable P.m
  μ_measurable : Measurable P.μ
  γ_measurable : Measurable P.γ
  δ_measurable : Measurable P.δ
  β_measurable : Measurable (Function.uncurry P.β)
  /-- `m`, `γ`, `δ` and `β` are nonnegative and bounded. -/
  bounded : ∃ C, ∀ a ∈ Ioo 0 P.ω, P.m a ∈ Icc 0 C ∧ P.γ a ∈ Icc 0 C ∧ P.δ a ∈ Icc 0 C ∧
    ∀ σ ∈ Ioo 0 P.ω, P.β a σ ∈ Icc 0 C
  μ_nonneg : ∀ a ∈ Ioo 0 P.ω, 0 ≤ P.μ a
  /-- `μ` is integrable up to every age below `ω`. -/
  μ_integrable : ∀ a ∈ Ioo 0 P.ω, IntervalIntegrable P.μ volume 0 a
  /-- The integral of `μ` up to `ω` is infinite: nobody lives longer than `ω`. -/
  μ_infinite : Tendsto (fun a => ∫ σ in 0..a, P.μ σ) (𝓝[<] P.ω) atTop
  /-- (2.5): the population neither grows nor shrinks. -/
  net_reproduction : ∫ a in 0..P.ω, P.m a * P.survival a = 1
  /-- Assumption 3.3.1: the oldest can infect everybody. -/
  oldest_infect : ∃ d ∈ Ioo 0 P.ω, ∃ c > 0, ∀ a ∈ Ioo 0 P.ω, ∀ σ ∈ Ioo (P.ω - d) P.ω, c ≤ P.β a σ
  /-- Assumption 3.3.2: `β` is continuous in the mean with respect to `a`, uniformly in `σ`. -/
  continuous_in_mean : ∀ ε > 0, ∃ h₀ > 0, ∀ h, |h| < h₀ → ∀ σ,
    ∫ a in 0..P.ω, |P.βext (a + h) σ - P.βext a σ| ≤ ε

/-- Assumption 3.8, separable mixing: `β a σ = β₁ a * β₂ σ` with bounded nonnegative `β₁`, `β₂`. -/
def Separable (P : Params) : Prop :=
  ∃ β₁ β₂ : ℝ → ℝ, Measurable β₁ ∧ Measurable β₂ ∧
    (∃ C, ∀ a ∈ Ioo 0 P.ω, β₁ a ∈ Icc 0 C ∧ β₂ a ∈ Icc 0 C) ∧
    ∀ a ∈ Ioo 0 P.ω, ∀ σ ∈ Ioo 0 P.ω, P.β a σ = β₁ a * β₂ σ

/-- The force of infection on people of age `a`, (2.2), if `I σ` is the density of infected people of age
`σ`. -/
noncomputable def force (P : Params) (I : ℝ → ℝ) (a : ℝ) : ℝ := ∫ σ in 0..P.ω, P.β a σ * I σ

/-! ## The basic reproduction number -/

/-- The complex-valued integrable functions of the ages between `0` and `ω`. -/
noncomputable abbrev L1 (P : Params) := Lp ℂ 1 (volume.restrict (Ioo 0 P.ω))

/-- The next generation operator (3.14). A small force of infection `φ` acts on a population in which
everybody is susceptible. Then `pop σ * ∫ η in 0..σ, exp (-∫ γ from η to σ) * φ η` is the density of infected
people of age `σ`, and `nextGen φ a` is the force of infection that they exert on people of age `a`. The
paper writes the two integrals in the other order. -/
noncomputable def nextGen (P : Params) (φ : ℝ → ℂ) (a : ℝ) : ℂ :=
  ∫ σ in 0..P.ω, ((P.β a σ * P.pop σ : ℝ) : ℂ) *
    ∫ η in 0..σ, ((Real.exp (-∫ ξ in η..σ, P.γ ξ) : ℝ) : ℂ) * φ η

/-- `r` is the basic reproduction number `R0`: the next generation operator is a bounded operator on `L1`,
and `r` is its spectral radius. -/
def HasR0 (P : Params) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ K : P.L1 →L[ℂ] P.L1,
    (∀ φ : P.L1, K φ =ᵐ[volume.restrict (Ioo 0 P.ω)] P.nextGen φ) ∧
    spectralRadius ℂ K = ENNReal.ofReal r

/-! ## Equilibria -/

/-- `(S, I, R)` is an equilibrium of the model: the equations without `∂/∂t`. -/
structure IsEquilibrium (P : Params) (S I R : ℝ → ℝ) : Prop where
  continuous : ContinuousOn S (Icc 0 P.ω) ∧ ContinuousOn I (Icc 0 P.ω) ∧ ContinuousOn R (Icc 0 P.ω)
  nonneg : ∀ a ∈ Icc 0 P.ω, 0 ≤ S a ∧ 0 ≤ I a ∧ 0 ≤ R a
  total : ∀ a ∈ Icc 0 P.ω, S a + I a + R a = P.pop a
  births : S 0 = ∫ a in 0..P.ω, P.m a * (S a + I a + R a)
  newborn : I 0 = 0 ∧ R 0 = 0
  equations : ∃ F : Set ℝ, F.Finite ∧ ∀ a ∈ Ioo 0 P.ω, a ∉ F →
    HasDerivAt S (-(P.μ a + P.force I a) * S a + P.δ a * R a) a ∧
    HasDerivAt I (P.force I a * S a - (P.μ a + P.γ a) * I a) a ∧
    HasDerivAt R (P.γ a * I a - (P.μ a + P.δ a) * R a) a

/-- An equilibrium with infection: at some age there are infected people. -/
def IsEndemic (P : Params) (S I R : ℝ → ℝ) : Prop :=
  P.IsEquilibrium S I R ∧ ∃ a ∈ Ioo 0 P.ω, 0 < I a

/-- There are three equilibria with infection. They are different: at every age below `ω` the force of
infection of the first is smaller than that of the second, and that is smaller than that of the third. -/
def ThreeEndemic (P : Params) : Prop :=
  ∃ S₁ I₁ R₁ S₂ I₂ R₂ S₃ I₃ R₃ : ℝ → ℝ,
    P.IsEndemic S₁ I₁ R₁ ∧ P.IsEndemic S₂ I₂ R₂ ∧ P.IsEndemic S₃ I₃ R₃ ∧
    ∀ a ∈ Ico 0 P.ω, 0 < P.force I₁ a ∧ P.force I₁ a < P.force I₂ a ∧ P.force I₂ a < P.force I₃ a

/-- At almost every age the recovery rate is at most twice the rate at which immunity is lost. -/
def SlowRecovery (P : Params) : Prop := ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), P.γ a ≤ 2 * P.δ a

/-- At almost every age the recovery rate is at least `γ₀`, and the rate at which immunity is lost at most `δ₀`. -/
def RateBounds (P : Params) (γ₀ δ₀ : ℝ) : Prop :=
  ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), γ₀ ≤ P.γ a ∧ P.δ a ≤ δ₀

/-- `I σ` is the density of infected people of age `σ`. The force of infection that they exert is at most `x` at almost
every age. -/
def ForceAtMost (P : Params) (I : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), P.force I a ≤ x

/-- `(S, I, R)` is an equilibrium of the model, with the equations at almost every age. The functions are
absolutely continuous up to every age below `ω`, so that they are the integrals of their derivatives. All
other requirements are those of `IsEquilibrium`. -/
structure IsEquilibriumAE (P : Params) (S I R : ℝ → ℝ) : Prop where
  continuous : ContinuousOn S (Icc 0 P.ω) ∧ ContinuousOn I (Icc 0 P.ω) ∧ ContinuousOn R (Icc 0 P.ω)
  absolutelyContinuous : ∀ a ∈ Ioo 0 P.ω, AbsolutelyContinuousOnInterval S 0 a ∧
    AbsolutelyContinuousOnInterval I 0 a ∧ AbsolutelyContinuousOnInterval R 0 a
  nonneg : ∀ a ∈ Icc 0 P.ω, 0 ≤ S a ∧ 0 ≤ I a ∧ 0 ≤ R a
  total : ∀ a ∈ Icc 0 P.ω, S a + I a + R a = P.pop a
  births : S 0 = ∫ a in 0..P.ω, P.m a * (S a + I a + R a)
  newborn : I 0 = 0 ∧ R 0 = 0
  equations : ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω),
    HasDerivAt S (-(P.μ a + P.force I a) * S a + P.δ a * R a) a ∧
    HasDerivAt I (P.force I a * S a - (P.μ a + P.γ a) * I a) a ∧
    HasDerivAt R (P.γ a * I a - (P.μ a + P.δ a) * R a) a

/-- An equilibrium with infection, with the equations at almost every age. -/
def IsEndemicAE (P : Params) (S I R : ℝ → ℝ) : Prop :=
  P.IsEquilibriumAE S I R ∧ ∃ a ∈ Ioo 0 P.ω, 0 < I a

/-! ## Solutions that depend on time -/

/-- `(S, I, R)` is a solution of the model (2.1) for the times `t > 0`, in the demographic steady state (2.6),
with the equations at almost every age. The people born at time `c` have age `a` at time `c + a`, so
`a ↦ S (c + a) a` follows them while they grow older, and its derivative is `(∂/∂t + ∂/∂a) S`. These functions
are absolutely continuous between any two ages below `ω` that are reached after time `0`. For `c ≤ 0` the ages
start at `-c`, the age at time `0`. At a time `t < ω` the densities may jump at the age `a = t`, between the
people born before and after time `0`. So continuity in age is only required for `t ≥ ω`, when everybody was
born after time `0`, and measurability before. The other requirements are those of the paper. -/
structure IsSolutionAE (P : Params) (S I R : ℝ → ℝ → ℝ) : Prop where
  measurable : ∀ t > 0, AEMeasurable (S t) (volume.restrict (Ioo 0 P.ω)) ∧
    AEMeasurable (I t) (volume.restrict (Ioo 0 P.ω)) ∧ AEMeasurable (R t) (volume.restrict (Ioo 0 P.ω))
  continuous : ∀ t > 0, P.ω ≤ t → ContinuousOn (S t) (Icc 0 P.ω) ∧ ContinuousOn (I t) (Icc 0 P.ω) ∧
    ContinuousOn (R t) (Icc 0 P.ω)
  absolutelyContinuous : ∀ c a b : ℝ, 0 ≤ a → a ≤ b → b < P.ω → 0 < c + a →
    AbsolutelyContinuousOnInterval (fun x => S (c + x) x) a b ∧
    AbsolutelyContinuousOnInterval (fun x => I (c + x) x) a b ∧
    AbsolutelyContinuousOnInterval (fun x => R (c + x) x) a b
  nonneg : ∀ t > 0, ∀ a ∈ Icc 0 P.ω, 0 ≤ S t a ∧ 0 ≤ I t a ∧ 0 ≤ R t a
  total : ∀ t > 0, ∀ a ∈ Icc 0 P.ω, S t a + I t a + R t a = P.pop a
  births : ∀ t > 0, S t 0 = ∫ a in 0..P.ω, P.m a * (S t a + I t a + R t a)
  newborn : ∀ t > 0, I t 0 = 0 ∧ R t 0 = 0
  equations : ∀ c : ℝ, ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), 0 < c + a →
    HasDerivAt (fun x => S (c + x) x)
      (-(P.μ a + P.force (I (c + a)) a) * S (c + a) a + P.δ a * R (c + a) a) a ∧
    HasDerivAt (fun x => I (c + x) x)
      (P.force (I (c + a)) a * S (c + a) a - (P.μ a + P.γ a) * I (c + a) a) a ∧
    HasDerivAt (fun x => R (c + x) x)
      (P.γ a * I (c + a) a - (P.μ a + P.δ a) * R (c + a) a) a

/-- `(S₀, I₀, R₀)` is an admissible state at time `0`: densities that are measurable in age, not negative, and
add up to the population (2.6). They need not be continuous, and the values at age `0` need not be those of
newborns. Nothing is asked at the age `ω`, which nobody reaches. -/
structure IsStart (P : Params) (S₀ I₀ R₀ : ℝ → ℝ) : Prop where
  measurable : AEMeasurable S₀ (volume.restrict (Ioo 0 P.ω)) ∧
    AEMeasurable I₀ (volume.restrict (Ioo 0 P.ω)) ∧ AEMeasurable R₀ (volume.restrict (Ioo 0 P.ω))
  nonneg : ∀ a ∈ Ico 0 P.ω, 0 ≤ S₀ a ∧ 0 ≤ I₀ a ∧ 0 ≤ R₀ a
  total : ∀ a ∈ Ico 0 P.ω, S₀ a + I₀ a + R₀ a = P.pop a

/-- `(S, I, R)` starts in the state `(S₀, I₀, R₀)`: the people who have age `a` at time `0` have age `a + t` at
time `t`, and for `t → 0`, `t > 0`, their densities tend to the values of the state at age `a`. -/
def StartsAt (P : Params) (S I R : ℝ → ℝ → ℝ) (S₀ I₀ R₀ : ℝ → ℝ) : Prop :=
  ∀ a ∈ Ico 0 P.ω, Tendsto (fun t => S t (a + t)) (𝓝[>] 0) (𝓝 (S₀ a)) ∧
    Tendsto (fun t => I t (a + t)) (𝓝[>] 0) (𝓝 (I₀ a)) ∧
    Tendsto (fun t => R t (a + t)) (𝓝[>] 0) (𝓝 (R₀ a))

/-- At every age the densities `(S, I, R)` and `(S', I', R')` differ by at most the part `ε` of the
population of this age. -/
def Near (P : Params) (ε : ℝ) (S I R S' I' R' : ℝ → ℝ) : Prop :=
  ∀ a ∈ Icc 0 P.ω, |S a - S' a| ≤ ε * P.pop a ∧ |I a - I' a| ≤ ε * P.pop a ∧ |R a - R' a| ≤ ε * P.pop a

/-- The solution `(S, I, R)` tends to `(S', I', R')`, uniformly in age. -/
def TendsTo (P : Params) (S I R : ℝ → ℝ → ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  TendstoUniformlyOn S S' atTop (Icc 0 P.ω) ∧ TendstoUniformlyOn I I' atTop (Icc 0 P.ω) ∧
    TendstoUniformlyOn R R' atTop (Icc 0 P.ω)

/-- `(S', I', R')` is stable: a solution that is close enough to it at some time stays as close as desired
at all later times. -/
def IsStable (P : Params) (S' I' R' : ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ ε > 0, ∀ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R →
    ∀ t₀ > 0, P.Near ε (S t₀) (I t₀) (R t₀) S' I' R' → ∀ t ≥ t₀, P.Near η (S t) (I t) (R t) S' I' R'

/-- Every solution that at some time differs from `(S', I', R')` by at most the part `ε` of the population at
every age tends to `(S', I', R')`. -/
def AttractsNear (P : Params) (ε : ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  ∀ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R →
    (∃ t₀ > 0, P.Near ε (S t₀) (I t₀) (R t₀) S' I' R') → P.TendsTo S I R S' I' R'

/-- The states `(S₀, I₀, R₀)` and `(S', I', R')` differ at every age below `ω` by at most the part `ε` of the
population of this age. Unlike in `Near`, nothing is asked at the age `ω`, as in `IsStart`. -/
def NearStart (P : Params) (ε : ℝ) (S₀ I₀ R₀ S' I' R' : ℝ → ℝ) : Prop :=
  ∀ a ∈ Ico 0 P.ω, |S₀ a - S' a| ≤ ε * P.pop a ∧ |I₀ a - I' a| ≤ ε * P.pop a ∧ |R₀ a - R' a| ≤ ε * P.pop a

/-- For every admissible state at time `0` that differs from `(S', I', R')` by at most the part `ε` of the
population at every age, there is exactly one solution that starts there, and it tends to `(S', I', R')`,
uniformly in age. -/
def AttractsStarts (P : Params) (ε : ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  ∀ S₀ I₀ R₀ : ℝ → ℝ, P.IsStart S₀ I₀ R₀ → P.NearStart ε S₀ I₀ R₀ S' I' R' →
    ∃ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R ∧ P.StartsAt S I R S₀ I₀ R₀ ∧
      (∀ S₁ I₁ R₁ : ℝ → ℝ → ℝ, P.IsSolutionAE S₁ I₁ R₁ → P.StartsAt S₁ I₁ R₁ S₀ I₀ R₀ →
        ∀ t > 0, EqOn (S₁ t) (S t) (Icc 0 P.ω) ∧ EqOn (I₁ t) (I t) (Icc 0 P.ω) ∧
          EqOn (R₁ t) (R t) (Icc 0 P.ω)) ∧
      P.TendsTo S I R S' I' R'

/-- There is an admissible state at time `0` that differs from `(S', I', R')` by at most the part `ε` of the
population at every age, and in which the total number of infected people is not that of `(S', I', R')`. So the
two do not only differ on a null set of ages, which would not matter: the solutions would then agree at almost every age. -/
def HasOtherStart (P : Params) (ε : ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  ∃ S₀ I₀ R₀ : ℝ → ℝ, P.IsStart S₀ I₀ R₀ ∧ P.NearStart ε S₀ I₀ R₀ S' I' R' ∧
    ∫ a in 0..P.ω, I₀ a ≠ ∫ a in 0..P.ω, I' a

end Params

/-! ## The example with two stable levels -/

/-- The susceptibility at each age in `levelRates`. -/
noncomputable def levelSuscept (a : ℝ) : ℝ :=
  if a < 20 then 1 / 20 else if a < 21 then 1 / 10 ^ 8 else if a < 22 then 400
  else if a < 24 then 1 / 10 ^ 8 else if a < 44 then 1 / 20 else 1 / 10 ^ 8

/-- The infectivity at each age in `levelRates`, for `B` births per unit of time. -/
noncomputable def levelInfect (B σ : ℝ) : ℝ :=
  if 22 ≤ σ ∧ σ < 23 then 1 / (40 * B) else if 44 ≤ σ then 4 / (13 * B) else 0

/-- The example, for any number `B` of births per unit of time. The maximal age is `70`.

| age      | susceptibility | recovery `γ` | loss of immunity `δ` | death rate `μ` | infectivity  |
|----------|-----------|---|---|------------|--------------|
| 0 to 20  | 1/20      | 0 | 0 | 0          | 0            |
| 20 to 21 | 1/10 ^ 8  | 8 | 0 | 0          | 0            |
| 21 to 22 | 400       | 0 | 0 | 0          | 0            |
| 22 to 23 | 1/10 ^ 8  | 0 | 8 | 0          | 1/(40 * B)   |
| 23 to 24 | 1/10 ^ 8  | 8 | 0 | 0          | 0            |
| 24 to 44 | 1/20      | 0 | 0 | 0          | 0            |
| 44 to 70 | 1/10 ^ 8  | 0 | 0 | 1/(70 - a) | 4/(13 * B)   |

`β a σ` is the susceptibility at age `a` times the infectivity at age `σ`. -/
noncomputable def levelRates (B : ℝ) : Params where
  ω := 70
  B := B
  m _ := 1 / 57
  μ a := if a < 44 then 0 else 1 / (70 - a)
  γ a := if (20 ≤ a ∧ a < 21) ∨ (23 ≤ a ∧ a < 24) then 8 else 0
  δ a := if 22 ≤ a ∧ a < 23 then 8 else 0
  β a σ := levelSuscept a * levelInfect B σ

/-- The level of infection: the infected people `I σ` of all ages, weighted with their infectivity. The force
of infection on people of age `a` is `levelSuscept a * level B I`. -/
noncomputable def level (B : ℝ) (I : ℝ → ℝ) : ℝ := ∫ σ in 0..70, levelInfect B σ * I σ

/-- Every solution whose level stays between `x` and `y` for one maximal life span, from some time `t₀ > 0` to
`t₀ + 70`, tends to `(S', I', R')`. -/
def AttractsLevel (B x y : ℝ) (S' I' R' : ℝ → ℝ) : Prop :=
  ∀ S I R : ℝ → ℝ → ℝ, (levelRates B).IsSolutionAE S I R →
    (∃ t₀ > 0, ∀ t ∈ Icc t₀ (t₀ + 70), level B (I t) ∈ Icc x y) →
      (levelRates B).TendsTo S I R S' I' R'

/-! ## The theorems -/

/-- **Exactly one equilibrium.** Under the assumptions of the paper, with separable mixing and `γ ≤ 2 * δ` at almost
every age, `R0` exists. If `R0 ≤ 1`, there is no equilibrium with infection. If `1 < R0`, there is one, and every
equilibrium with infection agrees with it at all ages from `0` to `ω`. -/
theorem exactly_one_equilibrium (P : Params) (valid : P.Valid) (separable : P.Separable) (slow : P.SlowRecovery) :
    ∃ r, P.HasR0 r ∧
      (r ≤ 1 → ∀ S I R : ℝ → ℝ, ¬ P.IsEndemicAE S I R) ∧
      (1 < r → ∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R ∧
        ∀ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' →
          EqOn S' S (Icc 0 P.ω) ∧ EqOn I' I (Icc 0 P.ω) ∧ EqOn R' R (Icc 0 P.ω)) := by
  sorry

/-- **Every start with infection settles.** Under the same assumptions and `1 < R0` there is an equilibrium with infection
such that every admissible state at time `0` with infected people is the start of exactly one solution, and this solution
tends to the equilibrium, uniformly in age. By `exactly_one_equilibrium` it is the only equilibrium with infection. -/
theorem every_start_settles (P : Params) (valid : P.Valid) (separable : P.Separable) (slow : P.SlowRecovery)
    (above : ∃ r, P.HasR0 r ∧ 1 < r) :
    ∃ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' ∧
      ∀ S₀ I₀ R₀ : ℝ → ℝ, P.IsStart S₀ I₀ R₀ → 0 < ∫ a in 0..P.ω, I₀ a →
        ∃ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R ∧ P.StartsAt S I R S₀ I₀ R₀ ∧
          (∀ S₁ I₁ R₁ : ℝ → ℝ → ℝ, P.IsSolutionAE S₁ I₁ R₁ → P.StartsAt S₁ I₁ R₁ S₀ I₀ R₀ →
            ∀ t > 0, EqOn (S₁ t) (S t) (Icc 0 P.ω) ∧ EqOn (I₁ t) (I t) (Icc 0 P.ω) ∧
              EqOn (R₁ t) (R t) (Icc 0 P.ω)) ∧
          P.TendsTo S I R S' I' R' := by
  sorry

/-- **The factor 2 is sharp.** For every `c > 2`, every rate `δ₀ > 0` of loss of immunity and every number `B > 0` of
births per unit of time there are parameters that satisfy the assumptions of the paper, with separable mixing, with loss
of immunity at rate `δ₀` and recovery at rate `c * δ₀` at every age, with `1 < R0`, and with at least three equilibria
with infection. The maximal age and the birth, death and transmission rates may depend on `c`, `δ₀` and `B`. -/
theorem factor_two_is_sharp (c : ℝ) (hc : 2 < c) (δ₀ : ℝ) (hδ : 0 < δ₀) (B : ℝ) (hB : 0 < B) :
    ∃ P : Params, P.Valid ∧ P.Separable ∧ P.B = B ∧ (∀ a, P.δ a = δ₀ ∧ P.γ a = c * δ₀) ∧
      (∃ r, P.HasR0 r ∧ 1 < r) ∧ P.ThreeEndemic := by
  sorry

/-- **Both sides.** The claim "for all parameters that satisfy the assumptions of the paper, with separable mixing,
`γ ≤ c * δ` at almost every age and `1 < R0`, any two equilibria with infection are equal" is true exactly if `c ≤ 2`. -/
theorem unique_iff_factor_le_two (c : ℝ) :
    (∀ P : Params, P.Valid → P.Separable → (∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), P.γ a ≤ c * P.δ a) →
      (∃ r, P.HasR0 r ∧ 1 < r) →
      ∀ S I R S' I' R' : ℝ → ℝ, P.IsEndemic S I R → P.IsEndemic S' I' R' →
        EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω)) ↔ c ≤ 2 := by
  sorry

/-- **Two stable levels.** The rates `levelRates B` satisfy all assumptions of the paper, mixing is separable, and `R0`
is between 14.5 and 14.6. There are two equilibria with infection, a low one with a level between 1/50 and 1/20 and a high
one with a level between 3 and 5. Both are stable. The low one attracts every solution that at some time differs from it by
at most 1/1100 of the population at every age, the high one every solution that at some time differs from it by at most 1/7
of the population at every age. Each also attracts every solution whose level stays between its two bounds for one maximal
life span. -/
theorem two_stable_levels (B : ℝ) (hB : 0 < B) :
    (levelRates B).Valid ∧ (levelRates B).Separable ∧
    (∃ r, (levelRates B).HasR0 r ∧ 14.5 < r ∧ r < 14.6) ∧
    ∃ S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ,
      ((levelRates B).IsEndemicAE S₁ I₁ R₁ ∧ level B I₁ ∈ Ioo (1 / 50) (1 / 20) ∧
        (levelRates B).IsStable S₁ I₁ R₁ ∧ (levelRates B).AttractsNear (1 / 1100) S₁ I₁ R₁ ∧
        AttractsLevel B (1 / 50) (1 / 20) S₁ I₁ R₁) ∧
      ((levelRates B).IsEndemicAE S₂ I₂ R₂ ∧ level B I₂ ∈ Ioo 3 5 ∧
        (levelRates B).IsStable S₂ I₂ R₂ ∧ (levelRates B).AttractsNear (1 / 7) S₂ I₂ R₂ ∧
        AttractsLevel B 3 5 S₂ I₂ R₂) := by
  sorry

/-- In the same example there is a third equilibrium with infection, with a level between the other two. Whether there are
more, and whether this one is stable, is not stated. -/
theorem level_between (B : ℝ) (hB : 0 < B) :
    ∃ S I R : ℝ → ℝ, (levelRates B).IsEndemicAE S I R ∧ level B I ∈ Ioo (1 / 20) 3 := by
  sorry

/-- **Starts near the two levels.** In the same example there are two equilibria with infection with levels as in
`two_stable_levels`, such that the following holds for every positive `ε`, less than 1/1100 for the low one and less than
1/7 for the high one. Every admissible state at time `0` that differs from the equilibrium by at most the part `ε` of the
population at every age is the start of exactly one solution, this solution tends to the equilibrium, and there is such a
state with another total number of infected people. -/
theorem starts_near_the_levels (B : ℝ) (hB : 0 < B) :
    ∃ S₁ I₁ R₁ S₂ I₂ R₂ : ℝ → ℝ,
      ((levelRates B).IsEndemicAE S₁ I₁ R₁ ∧ level B I₁ ∈ Ioo (1 / 50) (1 / 20) ∧
        ∀ ε > 0, ε < 1 / 1100 →
          (levelRates B).AttractsStarts ε S₁ I₁ R₁ ∧ (levelRates B).HasOtherStart ε S₁ I₁ R₁) ∧
      ((levelRates B).IsEndemicAE S₂ I₂ R₂ ∧ level B I₂ ∈ Ioo 3 5 ∧
        ∀ ε > 0, ε < 1 / 7 →
          (levelRates B).AttractsStarts ε S₂ I₂ R₂ ∧ (levelRates B).HasOtherStart ε S₂ I₂ R₂) := by
  sorry

/-- **Long immunity: at most one low level.** Under the assumptions of the paper, with separable mixing, let recovery be at
least as fast as `γ₀` and loss of immunity at most as fast as `δ₀ ≤ γ₀` at almost every age. Two equilibria with infection
agree at all ages if at both the force of infection is at most `(√γ₀ - √δ₀) ^ 2` at almost every age. Nothing is said about
equilibria above this bound. -/
theorem at_most_one_low_level (P : Params) (valid : P.Valid) (separable : P.Separable) (γ₀ δ₀ : ℝ) (order : δ₀ ≤ γ₀)
    (rates : P.RateBounds γ₀ δ₀) (S I R S' I' R' : ℝ → ℝ) (level : P.IsEndemicAE S I R) (level' : P.IsEndemicAE S' I' R')
    (low : P.ForceAtMost I ((√γ₀ - √δ₀) ^ 2)) (low' : P.ForceAtMost I' ((√γ₀ - √δ₀) ^ 2)) :
    EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω) := by
  sorry

/-- **The same in numbers**, for rates per year: if at almost every age the infection lasts on average at most 14 days,
`γ ≥ 365 / 14`, and immunity at least half a year, `δ ≤ 2`, there is at most one equilibrium with infection whose force of
infection is at most 13 per year at almost every age. -/
theorem low_level_in_numbers (P : Params) (valid : P.Valid) (separable : P.Separable) (rates : P.RateBounds (365 / 14) 2)
    (S I R S' I' R' : ℝ → ℝ) (level : P.IsEndemicAE S I R) (level' : P.IsEndemicAE S' I' R')
    (low : P.ForceAtMost I 13) (low' : P.ForceAtMost I' 13) :
    EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω) := by
  sorry

/-- **Exactly one level if transmission is weak**, for rates per year. At almost every age let the recovery rate be at least
`γ₀`, where `γ₀ ≥ 365 / 14`, and `δ ≤ 2`. `P.force P.pop a` is the force of infection on people of age `a` if the whole
population were infected. If it is at most `1.5 * γ₀` at almost every age and `1 < R0`, there is an equilibrium with
infection, and every equilibrium with infection agrees with it at all ages. -/
theorem exactly_one_if_transmission_is_weak (P : Params) (valid : P.Valid) (separable : P.Separable) (γ₀ : ℝ)
    (fast : 365 / 14 ≤ γ₀) (rates : P.RateBounds γ₀ 2) (weak : P.ForceAtMost P.pop (3 / 2 * γ₀))
    (above : ∃ r, P.HasR0 r ∧ 1 < r) :
    ∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R ∧ ∀ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' →
      EqOn S' S (Icc 0 P.ω) ∧ EqOn I' I (Icc 0 P.ω) ∧ EqOn R' R (Icc 0 P.ω) := by
  sorry

end AgeSIRS
