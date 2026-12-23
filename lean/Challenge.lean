module

public import Mathlib

/-!
# When does an epidemic with fading immunity settle?

**The question.** An infection leaves immunity that fades. In several cities that infect each other, does
the number of infected people settle, or can it swing forever? For the models below it settles, and one
number, the basic reproduction number `R0`, decides where. The last theorem shows that this can fail, and
`threshold_any_deaths` leaves one case open.

**The main model** (`SIRS.Unified.Params`). There are `n` cities. In city `i`, `x i`, `y i`, `z i` are the
numbers of susceptible, infected and immune people, measured in units of the normal size of the city:

  `x i' = μS i * (1 - x i) - ν i * x i + δ i * z i - x i * ∑ j, W i j * g i j (y j)`
  `y i' = x i * ∑ j, W i j * g i j (y j) - (γ i + μI i) * y i`
  `z i' = γ i * y i + ν i * x i - (δ i + μR i) * z i`

* `W i j ≥ 0`: how strongly city `j` infects city `i`. It need not be symmetric.
* `g i j`: how this infection saturates when many people are infected (`IsSaturating`), for example
  `g y = y` or `g y = y / (1 + y)`.
* `γ i`, `δ i`, `ν i`: rates of recovery, of the loss of immunity, and of vaccination.
* `μS i`, `μI i`, `μR i`: death rates of susceptible, infected and immune people, so the disease may kill
  and the size of a city may change. People are born susceptible at the constant rate `μS i`.

**The assumptions** (`Params.Valid`). The infection can travel from every city to every other one, possibly
through other cities (`W` is irreducible). `γ i, δ i > 0`, `ν i, μS i ≥ 0`. The infected and the immune die
at least as fast as the susceptible. Where vaccination is faster than recovery, the immune die at most as
fast as the infected. A city without births has no deaths either. Each `g i j` starts at `0` with slope `1`
and never falls, and `g i j y / y` never rises. All rates may differ between the cities.

**The results.**

* `threshold`: the main model has the behaviour `ThresholdLaw`. If `R0 ≤ 1`, the disease dies out from every
  start. If `1 < R0`, there is exactly one state in which the disease persists, and every start with an
  infection converges to it. The limit is stable.
* `lyapunov`: for `1 < R0` a function `V`, a sum of simple terms, falls along every solution that starts
  with an infection, at every time `t > 0` until the equilibrium is reached.
* `threshold_any_deaths`: the main model with arbitrary positive death rates in every open city. The case
  `R0 ≤ 1` is as before, and for `1 < R0` there is still exactly one equilibrium with infection, and it is
  stable. That every infected start converges to it is proved **if each city satisfies one of two
  conditions**, (K) or (B).
* `threshold_basic`, `lyapunov_basic`: the same as `threshold` and `lyapunov` for the basic model without
  births, deaths, vaccination and saturation, in the form of the literature and with an explicit weight for
  the immune term in `V`.
* `threshold_stages`: the same behaviour if an infection runs through any number of stages, with any
  infectiousness in each stage, **as long as the recovery rate is the same in all stages of a city**.
* `threshold_two_stages`: two stages, one after the other, with different recovery rates `κ i ≤ γ i`. With
  no infection from the first stage and `κ i = 0` this is the model with a latent period.
* `vaccinated_two_stages`: one city, two stages, vaccination, and the opposite order `γ ≤ κ`. For `1 < R0`
  this is **a part of** Conjecture 15 of Ottaviano, Sensi and Sottile (arXiv:2109.05122).
* `threshold_immune_stages`: immunity is lost in two steps, one after the other.
* `three_stages_unstable`: with three such steps the behaviour can fail, already in one city.

**How they are related.** `threshold` is a special case of `threshold_any_deaths`, because its order of the
death rates implies (K). `threshold_basic` is a special case of `threshold`. So is the model with births and
equal death rates `μS i = μI i = μR i`. The theorems on stages are separate: they allow stages, but no
saturation and no deaths from the disease, vaccination only in `vaccinated_two_stages`, and
`threshold_immune_stages` also no births.

**What no model contains.** Nobody moves between cities, rates do not change with time, and there is no
chance. Nothing is said about how long the convergence takes.

**What was known.** The basic model is stated in the form of Gatti and Como (arXiv:2604.21065v2). They prove
existence and uniqueness of solutions (Lemma 1), the case `R0 ≤ 1` (Theorem 2) and, for `1 < R0`, that the
endemic equilibrium exists, is unique (Corollary 1) and is locally stable (Theorem 3). That *every* start
with an infection converges to it is what they conjecture from simulations, and prove for `W` of rank one
with equal recovery rates (Proposition 2).

For one population, corresponding theorems are known. Thieme and van den Driessche (1999, doi
10.1090/fic/021/38) prove global stability with births and deaths from the disease, and with births also for
two stages of immunity, and Tang, Teng and Abdurahman (2017, doi 10.1007/s40840-016-0315-5) with three
arbitrary death rates and vaccination below a bound. Thieme and van den Driessche describe the cases of one
and two stages without births as known (Hethcote 1976; Stech and Williams 1981, doi 10.1007/BF00275827).

**`three_stages_unstable` is not a new discovery.** That the equilibrium can be unstable and oscillations
can arise from three stages of immunity on has been known since Hethcote, Stech and van den Driessche (1981,
doi 10.1137/0140001). The theorem here is a formal proof for one concrete choice of the rates.

For several cities ("groups" in the literature) we know proofs only under additional conditions. Luo, Zhang,
Teng and Zheng (2021, doi 10.1016/j.matcom.2020.11.002) study a model with several groups, diffusion,
nonlinear incidence and temporary immunity. According to the abstract, the endemic steady state is globally
asymptotically stable when `1 < R0`; the abstract states no further condition. We could not obtain the full
text and do not know the exact hypotheses. The paper may therefore anticipate `threshold`, in whole or in
part. The stability in `threshold_any_deaths` may be contained in Thieme (1985, Lect. Notes Biomath. 57,
185-189), which we could not read. Conjecture 15 is proved in its source for `δ = 0` and for `βA = βI`,
`κ = γ` (Theorems 11 and 12), and Theorem 14 there states it for `βA < γ`; we use none of these. For one city and
a special case of two stages of infection (`κ = 0`), global stability is stated by Nyamoradi, Allali and
Ahmad (2026, doi 10.22034/cmde.2025.64267.2901). Their printed hypotheses do not cover infection
proportional to `x * y`, and convergence is taken over from a paper on a different model.

A search found, for networks, neither `threshold` without additional conditions nor
`threshold_immune_stages` nor the convergence statements of `threshold_any_deaths`. It also found no proof of
`vaccinated_two_stages` beyond the cases just named. The search had gaps, and not finding a result does not
make it new. Whether anything stated here is new is unknown.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS

/-! ## What is claimed about a model `s' = F s` -/

section ThresholdLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u` solves `u' = F u` for all times `t ≥ 0` (one-sided derivative at `t = 0`). -/
def Solves (F : E → E) (u : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt u (F (u t)) (Ici 0) t

/-- **Stability** of the state `e` in the sense of Lyapunov, among the admissible states `Adm`: solutions
that start close enough to `e` stay as close to `e` as desired for all times `t ≥ 0`. In the models below,
the distance of two states is the largest difference of a stored number. -/
def StableIn (F : E → E) (Adm : Set E) (e : E) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → dist (u 0) e < η →
    ∀ t, 0 ≤ t → dist (u t) e < ε

/-- **The full threshold behaviour** of the model `s' = F s` with admissible states `Adm`, states with
infection `Inf`, disease-free state `free` and basic reproduction number `R0`.

1. Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
2. If `R0 ≤ 1`, there is no admissible equilibrium with infection, the disease-free state is stable, and
   every admissible solution converges to it.
3. If `1 < R0`, the disease-free state is not stable, and the solutions without infection at time `0`
   converge to it. There is exactly one admissible equilibrium `e` with infection. It is stable, and every
   admissible solution with infection at time `0` converges to it. -/
def ThresholdLaw (F : E → E) (Adm Inf : Set E) (free : E) (R0 : ENNReal) : Prop :=
  (∀ s ∈ Adm, ∃ u : ℝ → E, u 0 = s ∧ Solves F u ∧ (∀ t, 0 ≤ t → u t ∈ Adm) ∧
    ∀ v : ℝ → E, v 0 = s → Solves F v → ∀ t, 0 ≤ t → v t = u t) ∧
  (R0 ≤ 1 →
    (∀ e ∈ Adm, e ∈ Inf → F e ≠ 0) ∧ StableIn F Adm free ∧
      ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → Tendsto u atTop (𝓝 free)) ∧
  (1 < R0 →
    ¬ StableIn F Adm free ∧
    (∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∉ Inf → Tendsto u atTop (𝓝 free)) ∧
    ∃ e ∈ Adm, e ∈ Inf ∧ F e = 0 ∧ (∀ e' ∈ Adm, e' ∈ Inf → F e' = 0 → e' = e) ∧
      StableIn F Adm e ∧
      ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∈ Inf → Tendsto u atTop (𝓝 e))

end ThresholdLaw

section Lyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The building block of `V`: `G q₀ q = q - q₀ - q₀ * log (q / q₀)`. For `q, q₀ > 0` it is `≥ 0`, it is `0`
only for `q = q₀`, and it grows without bound as `q` approaches `0`. -/
noncomputable def G (q₀ q : ℝ) : ℝ := q - q₀ - q₀ * Real.log (q / q₀)

/-- **`V` is a strict Lyapunov function** for the equilibrium `e` of the model `s' = F s`, on the set `Pos`
of states in which every city has susceptible, infected and immune people:

* `V` is `0` at `e` and positive at every other state in `Pos`;
* every admissible solution with infection at time `0` is in `Pos` at every time `t > 0`, and there the
  derivative of `V` along the solution is negative whenever the solution is not at `e`. -/
def StrictLyapunov (F : E → E) (Adm Inf Pos : Set E) (e : E) (V : E → ℝ) : Prop :=
  V e = 0 ∧ (∀ s ∈ Pos, s ≠ e → 0 < V s) ∧
    ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∈ Inf → ∀ t, 0 < t →
      u t ∈ Pos ∧ (u t ≠ e → ∃ d < 0, HasDerivAt (fun τ => V (u τ)) d t)

end Lyapunov

/-! ## 1. The main model: births, deaths, vaccination, saturation

The equations are at the top of this file. -/
namespace Unified

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i` while few people are infected. -/
  W : Matrix ι ι ℝ
  /-- `g i j y` is the infectiousness of city `j` for city `i` when `y` people are infected in `j`. -/
  g : ι → ι → ℝ → ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ
  /-- Vaccination rates of the susceptible. -/
  ν : ι → ℝ
  /-- Death rates of the susceptible; also the birth rates. -/
  μS : ι → ℝ
  /-- Death rates of the infected. -/
  μI : ι → ℝ
  /-- Death rates of the immune. -/
  μR : ι → ℝ

/-- **Saturation.** The infectiousness `g y` grows with the number `y` of infected people, but at most
in proportion to it: `g` increases and `g y / y` decreases (both need not be strict). `slope` says
that the initial slope is finite and positive, so `√y` is excluded; the value `1` only fixes the unit.
Examples are `g y = y` and `g y = y / (1 + |y|)`.

`lipschitz` matters only for `y < 0`, which never occurs in the model; for `y ≥ 0` it follows from the
other conditions. -/
structure IsSaturating (g : ℝ → ℝ) : Prop where
  zero : g 0 = 0
  increasing : MonotoneOn g (Ici 0)
  ratio_decreasing : AntitoneOn (fun y => g y / y) (Ioi 0)
  slope : Tendsto (fun y => g y / y) (𝓝[>] 0) (𝓝 1)
  lipschitz : LocallyLipschitz g

/-- The standing assumptions. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  saturating : ∀ i j, IsSaturating (P.g i j)
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i
  ν_nonneg : ∀ i, 0 ≤ P.ν i
  μS_nonneg : ∀ i, 0 ≤ P.μS i
  /-- The infected and the immune die at least as fast as the susceptible. -/
  μS_le_μI : ∀ i, P.μS i ≤ P.μI i
  μS_le_μR : ∀ i, P.μS i ≤ P.μR i
  /-- Only where vaccination is faster than recovery: the immune die at most as fast as the infected. -/
  μR_le_μI : ∀ i, P.γ i < P.ν i → P.μR i ≤ P.μI i
  /-- A city without births is closed: nobody dies there either. -/
  closed : ∀ i, P.μS i = 0 → P.μI i = 0 ∧ P.μR i = 0

/-- A state `(x, y, z)`: susceptible, infected and immune people of every city. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

/-- Susceptible people. -/
def State.x (s : State ι) : ι → ℝ := s.1

/-- Infected people. -/
def State.y (s : State ι) : ι → ℝ := s.2.1

/-- Immune people. -/
def State.z (s : State ι) : ι → ℝ := s.2.2

/-- States with infection in at least one city. -/
def infected (ι : Type*) : Set (State ι) := {s | ∃ i, s.y i ≠ 0}

namespace Params

/-- Admissible states: no number is negative, and a closed city has its normal size `1`. -/
def admissible (P : Params ι) : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i ∧ (P.μS i = 0 → s.x i + s.y i + s.z i = 1)}

/-- The number of susceptible people in city `i` without infection (vaccination keeps it below `1`). -/
noncomputable def x₀ (P : Params ι) (i : ι) : ℝ :=
  if P.μS i = 0 then P.δ i / (P.δ i + P.ν i)
  else P.μS i * (P.δ i + P.μR i) / (P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i)

/-- The disease-free state: nobody is infected, and the immune are the vaccinated. -/
noncomputable def diseaseFree (P : Params ι) : State ι :=
  (P.x₀, 0, fun i => P.ν i * P.x₀ i / (P.δ i + P.μR i))

/-- The next-generation matrix: the number of people in city `i` infected by one infected person of city
`j` during the mean duration `1 / (γ j + μI j)` of an infection. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.x₀ i * P.W i j / (P.γ j + P.μI j)

variable [Fintype ι]

/-- New infections in city `i` per unit of time. -/
def newInfections (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * P.g i j (s.y j)

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι :=
  (fun i => P.μS i * (1 - s.x i) - P.ν i * s.x i + P.δ i * s.z i - P.newInfections s i,
    fun i => P.newInfections s i - (P.γ i + P.μI i) * s.y i,
    fun i => P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μR i) * s.z i)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

end Params

end Unified

/-- **The threshold theorem for the main model.** Any number `n` of cities, all rates may differ between
the cities, no condition beyond `Params.Valid`. For `n = 0` the statement is trivial. -/
theorem threshold (n : ℕ) (P : Unified.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field P.admissible (Unified.infected (Fin n)) P.diseaseFree P.R0 := by
  sorry

/-- **The function `V` for the main model.** Let `e = (x*, y*, z*)` be an admissible equilibrium with
infection. There are positive weights `c i`, `t i`, `w i`, `κ i`, which depend on the rates and on `e` but
not on the solution, such that `V = ∑ i, c i * (G (x* i) (x i) + G (y* i) (y i) + w i * G (p* i) (p i)
+ κ i * G (z* i) (z i))` with `p i = x i + y i + t i * z i` is a strict Lyapunov function. -/
theorem lyapunov (n : ℕ) (P : Unified.Params (Fin n)) (hP : P.Valid) (e : Unified.State (Fin n))
    (he : e ∈ P.admissible) (hI : e ∈ Unified.infected (Fin n)) (hF : P.field e = 0) :
    ∃ c t w κ : Fin n → ℝ, (∀ i, 0 < c i ∧ 0 < t i ∧ 0 < w i ∧ 0 < κ i) ∧
      StrictLyapunov P.field P.admissible (Unified.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i)
          + w i * G (e.x i + e.y i + t i * e.z i) (s.x i + s.y i + t i * s.z i)
          + κ i * G (e.z i) (s.z i)) := by
  sorry

/-! ## 2. The main model with arbitrary death rates

The model is that of section 1. Here the infected and the immune may also die more slowly than the
susceptible: the three death rates of an open city are arbitrary positive numbers. -/
namespace Unified.Unordered

variable {ι : Type*}

/-- The standing assumptions: those of `Unified.Params.Valid` without any order between the death rates.
A city is open, with three positive death rates, or closed, without births and deaths. -/
structure Valid (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  saturating : ∀ i j, IsSaturating (P.g i j)
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i
  ν_nonneg : ∀ i, 0 ≤ P.ν i
  deaths : ∀ i, (0 < P.μS i ∧ 0 < P.μI i ∧ 0 < P.μR i) ∨ (P.μS i = 0 ∧ P.μI i = 0 ∧ P.μR i = 0)

/-- **Condition (K)** on the rates of city `i`. The quadratic equation has exactly one positive solution
`τ`. (K) holds in closed cities and in every city that satisfies the order in `Unified.Params.Valid`. -/
def ConditionK (P : Params ι) (i : ι) : Prop :=
  ∀ τ, 0 < τ → P.γ i * τ ^ 2 - ((P.γ i + P.μI i) - (P.δ i + P.μR i)) * τ - P.δ i = 0 →
    (P.γ i - P.ν i) * τ ≤ P.γ i - P.ν i + P.μI i - P.μS i

/-- The number `ε` in condition (B), for `a = μS + ν`, `r = γ + μI`, `e = δ + μR`. It is positive in an
open city. -/
noncomputable def margin (a r e γ δ ν : ℝ) : ℝ :=
  min a (min (r * (a * e - δ * ν) / (r * e - γ * δ))
    ((e * (a * e - δ * ν) + a * r ^ 2 + γ * δ * (r + a + e)) / (r ^ 2 + e ^ 2 + 2 * γ * δ)))

/-- Condition (B) for numbers: `F` is the force of infection at the equilibrium, `p = μS / (a x*)`. -/
def BoundB (ε a p F : ℝ) : Prop :=
  (1 ≤ p → F < ε * (1 + p) ∧ F < 2 * (ε - a + a * p)) ∧ (p < 1 → F < 2 * ε * p)

/-- **Condition (B)** on city `i` at the equilibrium `s`: the city is open, and the force of infection (new
infections per susceptible person) is small compared with the rates at which the susceptible are replaced. -/
def ConditionB [Fintype ι] (P : Params ι) (s : State ι) (i : ι) : Prop :=
  0 < P.μS i ∧
    BoundB (margin (P.μS i + P.ν i) (P.γ i + P.μI i) (P.δ i + P.μR i) (P.γ i) (P.δ i) (P.ν i))
      (P.μS i + P.ν i) (P.μS i / ((P.μS i + P.ν i) * s.x i)) (∑ j, P.W i j * P.g i j (s.y j))

end Unified.Unordered

/-- **The threshold theorem without an order between the death rates**, for any number of cities.

* Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
* If `R0 ≤ 1`, there is no equilibrium with infection, and the disease dies out from every start.
* If `1 < R0`, there is exactly one equilibrium `e` with infection, and it is stable. **If every city
  satisfies (K) or (B)**, every solution with infection at time `0` converges to `e`. Otherwise the theorem
  leaves open whether all of them do. -/
theorem threshold_any_deaths (n : ℕ) (P : Unified.Params (Fin n)) (hP : Unified.Unordered.Valid P) :
    (∀ s ∈ P.admissible, ∃ u : ℝ → Unified.State (Fin n), u 0 = s ∧ Solves P.field u ∧
      (∀ t, 0 ≤ t → u t ∈ P.admissible) ∧
      ∀ v : ℝ → Unified.State (Fin n), v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t) ∧
    (P.R0 ≤ 1 →
      (∀ e ∈ P.admissible, e ∈ Unified.infected (Fin n) → P.field e ≠ 0) ∧
      StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u, Solves P.field u → u 0 ∈ P.admissible → Tendsto u atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.R0 →
      ¬ StableIn P.field P.admissible P.diseaseFree ∧
      (∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∉ Unified.infected (Fin n) →
        Tendsto u atTop (𝓝 P.diseaseFree)) ∧
      ∃ e ∈ P.admissible, e ∈ Unified.infected (Fin n) ∧ P.field e = 0 ∧
        (∀ e' ∈ P.admissible, e' ∈ Unified.infected (Fin n) → P.field e' = 0 → e' = e) ∧
        StableIn P.field P.admissible e ∧
        ((∀ i, Unified.Unordered.ConditionK P i ∨ Unified.Unordered.ConditionB P e i) →
          ∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ Unified.infected (Fin n) →
            Tendsto u atTop (𝓝 e))) := by
  sorry

/-! ## 3. The basic model

  `x i' = δ i * z i - x i * ∑ j, W i j * y j`
  `y i' = x i * ∑ j, W i j * y j - γ i * y i`
  `z i' = γ i * y i - δ i * z i`

Every city keeps its size, so `x i + y i + z i = 1`. In this and all following models a state stores the
other fractions, `x` is defined as `1` minus their sum, and the equation for `x` follows from the others. -/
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

end State

namespace Params

variable {ι : Type*} [Fintype ι]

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

end Params

namespace Demography

/-! Admissible states, infection and the disease-free state of the basic model. -/

variable {ι : Type*}

/-- Admissible states: all fractions `x i`, `y i`, `z i` are nonnegative (their sum is `1`). -/
def admissible (ι : Type*) : Set (State ι) := {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i}

/-- States with infection in at least one city. -/
def infected (ι : Type*) : Set (State ι) := {s | ∃ i, s.y i ≠ 0}

/-- The disease-free state: nobody is infected or immune, so `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0)

end Demography

/-- **The threshold theorem for the basic model.** Any number of cities, `W` nonnegative and irreducible, all
rates positive, no further condition. For `1 < R0` it contains the conjecture of Gatti and Como. -/
theorem threshold_basic (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
      (Demography.diseaseFree (Fin n)) P.R0 := by
  sorry

/-- **The function `V` for the basic model.** Here only the weights `c i > 0` between the cities have to be
found, and the combination `x i + y i + t i * z i` is not needed. -/
theorem lyapunov_basic (n : ℕ) (P : Params (Fin n)) (hP : P.Valid) (e : State (Fin n))
    (he : e ∈ Demography.admissible (Fin n)) (hI : e ∈ Demography.infected (Fin n))
    (hF : P.field e = 0) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      StrictLyapunov P.field (Demography.admissible (Fin n)) (Demography.infected (Fin n))
        {s | ∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i} e
        fun s => ∑ i, c i * (G (e.x i) (s.x i) + G (e.y i) (s.y i) + e.y i * G (e.z i) (s.z i)) := by
  sorry

/-! ## 4. Any number of stages of infection, with the same recovery rate in all stages of a city

City `i` has the set `κ i` of stages. With `J i = x i * ∑ j, ∑ q, W i j q * I j q`:

  `x i'   = μ i * (1 - x i) + δ i * z i - J i`
  `I i q' = b i q * J i + ∑ p, T i p q * I i p - (r i + μ i + ∑ p, T i q p) * I i q`
  `z i'   = r i * ∑ q, I i q - (δ i + μ i) * z i`

The stages may branch, and people may return to earlier ones. Birth and death rates agree. -/
namespace Stages

/-- The rates of the model. City `i` has the set `κ i` of stages. -/
structure Params {ι : Type*} (κ : ι → Type*) where
  /-- `W i j q` is the infection rate from stage `q` of city `j` to city `i`. -/
  W : (i j : ι) → κ j → ℝ
  /-- `b i q` is the fraction of the newly infected of city `i` that start in stage `q`. -/
  b : (i : ι) → κ i → ℝ
  /-- `T i p q` is the rate of moving from stage `p` to stage `q` in city `i`. -/
  T : (i : ι) → Matrix (κ i) (κ i) ℝ
  /-- Recovery rates, the same for all stages of a city. -/
  r : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ
  /-- Birth rates, equal to the death rates. -/
  μ : ι → ℝ

/-- A state `(I, z)`: the fractions of every stage of every city, and the immune fractions. -/
abbrev State {ι : Type*} (κ : ι → Type*) := ((i : ι) → κ i → ℝ) × (ι → ℝ)

variable {ι : Type*} {κ : ι → Type*}

namespace State

/-- Infected fractions, for every stage. -/
def I (s : State κ) : (i : ι) → κ i → ℝ := s.1

/-- Immune fractions. -/
def z (s : State κ) : ι → ℝ := s.2

variable [∀ i, Fintype (κ i)]

/-- Infected fractions, all stages together. -/
def N (s : State κ) (i : ι) : ℝ := ∑ q, s.I i q

/-- Susceptible fractions. -/
def x (s : State κ) (i : ι) : ℝ := 1 - s.N i - s.z i

end State

/-- The disease-free state: `x i = 1` in every city. -/
def diseaseFree (κ : ι → Type*) : State κ := (0, 0)

variable [∀ i, Fintype (κ i)]

/-- Admissible states: all fractions are nonnegative (their sum is `1` in every city). -/
def admissible (κ : ι → Type*) [∀ i, Fintype (κ i)] : Set (State κ) :=
  {s | ∀ i, 0 ≤ s.x i ∧ (∀ q, 0 ≤ s.I i q) ∧ 0 ≤ s.z i}

namespace Params

/-- Total rate of leaving stage `q` of city `i`: recovery, death, moving to another stage. (A rate
`T i q q` has no effect, because it is also counted as arriving in `q`.) -/
def outRate (P : Params κ) (i : ι) (q : κ i) : ℝ := P.r i + P.μ i + ∑ p, P.T i q p

/-! ### The basic reproduction number -/

section R0

variable [∀ i, DecidableEq (κ i)]

/-- `time i p q`: the expected total time in stage `q` that a person in stage `p` of city `i` still
has ahead. This is the matrix `(diag(outRate) - T)⁻¹`: it solves
`outRate p * time p q = [p = q] + ∑ k, T p k * time k q`. -/
noncomputable def time (P : Params κ) (i : ι) : Matrix (κ i) (κ i) ℝ :=
  (Matrix.diagonal (P.outRate i) - P.T i)⁻¹

/-- `offspring i j p`: the expected number of people of city `i` that a person in stage `p` of city
`j` will still infect, if everybody in city `i` is susceptible. -/
noncomputable def offspring (P : Params κ) (i j : ι) (p : κ j) : ℝ :=
  ∑ q, P.time j p q * P.W i j q

/-- The next-generation matrix: `nextGen i j` is the expected number of people of city `i` that a
newly infected person of city `j` will infect, if everybody in city `i` is susceptible. -/
noncomputable def nextGen (P : Params κ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ p, P.b j p * P.offspring i j p

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [Fintype ι] [DecidableEq ι] (P : Params κ) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

/-- States with infection: in some city there are people in a stage from which they can still infect
somebody, now or after moving to other stages. People in stages without this possibility do not
count, because they cannot start an epidemic. -/
def infected (P : Params κ) : Set (State κ) :=
  {s | ∃ (j : ι) (q : κ j), s.I j q ≠ 0 ∧ ∃ i, P.offspring i j q ≠ 0}

/-- The standing assumptions. All rates are nonnegative, `r i` and `δ i` are positive, the fractions
`b i q` sum to `1`, and the next-generation matrix is irreducible: the infection can get from every
city to every other one, possibly through further cities (for a single city: a newly infected person
can infect somebody). No condition on which stages can be reached or are infectious. -/
structure Valid (P : Params κ) : Prop where
  W_nonneg : ∀ i j q, 0 ≤ P.W i j q
  b_nonneg : ∀ i q, 0 ≤ P.b i q
  b_sum : ∀ i, ∑ q, P.b i q = 1
  T_nonneg : ∀ i p q, 0 ≤ P.T i p q
  r_pos : ∀ i, 0 < P.r i
  δ_pos : ∀ i, 0 < P.δ i
  μ_nonneg : ∀ i, 0 ≤ P.μ i
  irreducible : P.nextGen.IsIrreducible

end R0

/-! ### The equations -/

variable [Fintype ι]

/-- `J i`, the rate of new infections in city `i`. -/
def newInf (P : Params κ) (s : State κ) (i : ι) : ℝ := s.x i * ∑ j, ∑ q, P.W i j q * s.I j q

/-- Right-hand side of the equation for `I i q`. -/
def dI (P : Params κ) (s : State κ) (i : ι) (q : κ i) : ℝ :=
  P.b i q * P.newInf s i + ∑ p, P.T i p q * s.I i p - P.outRate i q * s.I i q

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params κ) (s : State κ) (i : ι) : ℝ := P.r i * s.N i - (P.δ i + P.μ i) * s.z i

/-- The vector field of the model. -/
def field (P : Params κ) (s : State κ) : State κ := (P.dI s, P.dz s)

end Params

end Stages

/-- **The threshold theorem for any number of stages of infection**: any number of cities, any number `m i`
of stages in city `i`, any rates that satisfy `Params.Valid`. The essential restriction is built into the
model: the recovery rate `r i` is the same in all stages of a city. -/
theorem threshold_stages (n : ℕ) (m : Fin n → ℕ) (P : Stages.Params fun i => Fin (m i)) (hP : P.Valid) :
    ThresholdLaw P.field (Stages.admissible _) P.infected (Stages.diseaseFree _) P.R0 := by
  sorry

/-! ## 5. Two stages of infection, one after the other, with different recovery rates

With `J i = x i * ∑ j, (WA i j * a j + WI i j * y j)`:

  `x i' = μ i * (1 - x i) + δ i * z i - J i`
  `a i' = J i - (α i + κ i + μ i) * a i`
  `y i' = α i * a i - (γ i + μ i) * y i`
  `z i' = κ i * a i + γ i * y i - (δ i + μ i) * z i`

Every infection starts in the first stage, and nobody returns to it. Birth and death rates agree. -/
namespace Latency

/-- A state `(a, y, z)`: the fractions of people in the first stage, in the second stage and immune. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

namespace State

/-- Fractions in the first stage. -/
def a (s : State ι) : ι → ℝ := s.1

/-- Fractions in the second stage. -/
def y (s : State ι) : ι → ℝ := s.2.1

/-- Immune fractions. -/
def z (s : State ι) : ι → ℝ := s.2.2

/-- Susceptible fractions. -/
def x (s : State ι) (i : ι) : ℝ := 1 - s.a i - s.y i - s.z i

end State

/-- Admissible states: all fractions are nonnegative (their sum is `1`). -/
def admissible (ι : Type*) : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.a i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z i}

/-- The disease-free state: `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0, 0)

end Latency

namespace TwoStage

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `WA i j` is the infection rate from people in the first stage in city `j` to city `i`. -/
  WA : Matrix ι ι ℝ
  /-- `WI i j` is the infection rate from people in the second stage in city `j` to city `i`. -/
  WI : Matrix ι ι ℝ
  /-- Rates of the transition from the first to the second stage. -/
  α : ι → ℝ
  /-- Recovery rates from the first stage. -/
  κ : ι → ℝ
  /-- Recovery rates from the second stage. -/
  γ : ι → ℝ
  /-- Rates at which immunity is lost. -/
  δ : ι → ℝ
  /-- Birth rates, equal to the death rates. -/
  μ : ι → ℝ

/-- The states are those just defined. -/
abbrev State (ι : Type*) := Latency.State ι

variable {ι : Type*}

namespace Params

/-- The next-generation matrix: the number of infections in city `i` caused by one newly infected
person of city `j` while everybody is susceptible. The first stage lasts `1 / (α j + κ j + μ j)` on
average, the second one is reached with probability `α j / (α j + κ j + μ j)` and then lasts
`1 / (γ j + μ j)`. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.WA i j / (P.α j + P.κ j + P.μ j)
    + P.WI i j * P.α j / ((P.α j + P.κ j + P.μ j) * (P.γ j + P.μ j))

/-- The standing assumptions: all infection rates are nonnegative, the next-generation matrix is
irreducible, `α i`, `γ i`, `δ i` are positive, `μ i ≥ 0`, and `0 ≤ κ i ≤ γ i`. -/
structure Valid (P : Params ι) : Prop where
  WA_nonneg : ∀ i j, 0 ≤ P.WA i j
  WI_nonneg : ∀ i j, 0 ≤ P.WI i j
  irreducible : P.nextGen.IsIrreducible
  α_pos : ∀ i, 0 < P.α i
  κ_nonneg : ∀ i, 0 ≤ P.κ i
  κ_le_γ : ∀ i, P.κ i ≤ P.γ i
  γ_pos : ∀ i, 0 < P.γ i
  δ_pos : ∀ i, 0 < P.δ i
  μ_nonneg : ∀ i, 0 ≤ P.μ i

/-- States with somebody who can still infect others: in some city there are people in the first
stage, or people in the second stage whose infection rate to at least one city is not zero.

The second condition matters only if the second stage of a city infects nobody anywhere. Infected
people who are all in such a stage recover without a single new infection. -/
def infected (P : Params ι) : Set (State ι) :=
  {s | ∃ i, s.a i ≠ 0 ∨ (s.y i ≠ 0 ∧ ∃ k, 0 < P.WI k i)}

variable [Fintype ι]

/-- The infection rate per susceptible person in city `i`. -/
def force (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  ∑ j, (P.WA i j * s.a j + P.WI i j * s.y j)

/-- Right-hand side of the equation for `a i`. -/
def da (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * P.force s i - (P.α i + P.κ i + P.μ i) * s.a i

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.α i * s.a i - (P.γ i + P.μ i) * s.y i

/-- Right-hand side of the equation for `z i`. -/
def dz (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.κ i * s.a i + P.γ i * s.y i - (P.δ i + P.μ i) * s.z i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.da s, P.dy s, P.dz s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

end Params

end TwoStage

/-- **The threshold theorem with two stages of infection**: any number of cities, all rates may differ between
the cities, no condition beyond `Params.Valid`. -/
theorem threshold_two_stages (n : ℕ) (P : TwoStage.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (Latency.admissible (Fin n)) P.infected (Latency.diseaseFree (Fin n)) P.R0 := by
  sorry

/-! ## 6. One city, two stages of infection and vaccination

This is system (1) of Ottaviano, Sensi and Sottile (arXiv:2109.05122). There `κ`, `γ`, `δ` are called `δ_A`,
`δ_I`, `γ`. The fractions have the sum `1`:

  `x' = μ - x * (βA * a + βI * y) - (μ + ν) * x + δ * z`
  `a' = x * (βA * a + βI * y) - (α + κ + μ) * a`
  `y' = α * a - (γ + μ) * y`
  `z' = κ * a + γ * y + ν * x - (δ + μ) * z` -/
namespace VaccinatedStages

/-- The rates: infection from the first (`βA`) and from the second stage (`βI`), transition to the second
stage (`α`), recovery from the first (`κ`) and from the second stage (`γ`), loss of immunity (`δ`),
vaccination of the susceptible (`ν`), birth and death (`μ`). -/
structure Params where
  (βA βI α κ γ δ ν μ : ℝ)

/-- A state `(a, y, z)`: the fractions of people in the first stage, in the second stage and immune. -/
abbrev State := ℝ × ℝ × ℝ

/-- People in the first stage. -/
def State.a (s : State) : ℝ := s.1

/-- People in the second stage. -/
def State.y (s : State) : ℝ := s.2.1

/-- Immune people. -/
def State.z (s : State) : ℝ := s.2.2

/-- Susceptible people. -/
def State.x (s : State) : ℝ := 1 - s.a - s.y - s.z

/-- Admissible states: all fractions are nonnegative (their sum is `1`). -/
def admissible : Set State := {s | 0 ≤ s.x ∧ 0 ≤ s.a ∧ 0 ≤ s.y ∧ 0 ≤ s.z}

namespace Params

/-- The standing assumptions on the signs. People leave both stages, and immunity is lost. -/
structure Valid (P : Params) : Prop where
  βA_nonneg : 0 ≤ P.βA
  βI_nonneg : 0 ≤ P.βI
  α_pos : 0 < P.α
  κ_nonneg : 0 ≤ P.κ
  γ_nonneg : 0 ≤ P.γ
  δ_pos : 0 < P.δ
  ν_nonneg : 0 ≤ P.ν
  μ_nonneg : 0 ≤ P.μ
  γμ_pos : 0 < P.γ + P.μ

/-- States with somebody who can still infect others. The second condition matters only if the second
stage does not infect: then people in this stage recover without a single new infection. -/
def infected (P : Params) : Set State := {s | s.a ≠ 0 ∨ (s.y ≠ 0 ∧ 0 < P.βI)}

/-- New infections per unit of time. -/
def newInfections (P : Params) (s : State) : ℝ := s.x * (P.βA * s.a + P.βI * s.y)

/-- The vector field of the model. -/
def field (P : Params) (s : State) : State :=
  (P.newInfections s - (P.α + P.κ + P.μ) * s.a,
    P.α * s.a - (P.γ + P.μ) * s.y,
    P.κ * s.a + P.γ * s.y + P.ν * s.x - (P.δ + P.μ) * s.z)

/-- The fraction of susceptible people without infection. -/
noncomputable def x₀ (P : Params) : ℝ := (P.δ + P.μ) / (P.δ + P.μ + P.ν)

/-- The basic reproduction number: the infections caused by one newly infected person among `x₀`
susceptible people, during the first and during the second stage. -/
noncomputable def R0 (P : Params) : ℝ :=
  P.x₀ * (P.βA / (P.α + P.κ + P.μ) + P.βI * (P.α / (P.α + P.κ + P.μ)) / (P.γ + P.μ))

end Params

end VaccinatedStages

/-- **Conjecture 15 of arXiv:2109.05122 for `γ ≤ κ` and `0 < δ`**: direct recovery from the first stage is at
least as fast as recovery from the second. All other rates and every `R0 > 1` are allowed. For `κ < γ` the
conjecture is not decided here; all numerical examples of that paper have `κ < γ`.

Every admissible start has exactly one solution, and it stays admissible. If `1 < R0`, there is exactly one
equilibrium `e` with infection, it is stable, and every solution with infection at time `0` converges to it. -/
theorem vaccinated_two_stages (P : VaccinatedStages.Params) (hP : P.Valid) (hκ : P.γ ≤ P.κ) :
    (∀ s ∈ VaccinatedStages.admissible, ∃ u : ℝ → VaccinatedStages.State, u 0 = s ∧ Solves P.field u ∧
      (∀ t, 0 ≤ t → u t ∈ VaccinatedStages.admissible) ∧
      ∀ v : ℝ → VaccinatedStages.State, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t) ∧
    (1 < P.R0 →
      ∃ e ∈ VaccinatedStages.admissible, e ∈ P.infected ∧ P.field e = 0 ∧
        (∀ e' ∈ VaccinatedStages.admissible, e' ∈ P.infected → P.field e' = 0 → e' = e) ∧
        StableIn P.field VaccinatedStages.admissible e ∧
        ∀ u : ℝ → VaccinatedStages.State, Solves P.field u → u 0 ∈ VaccinatedStages.admissible →
          u 0 ∈ P.infected → Tendsto u atTop (𝓝 e)) := by
  sorry

/-! ## 7. Two stages of immunity, one after the other

  `x i'  = δ₂ i * z₂ i - x i * ∑ j, W i j * y j`
  `y i'  = x i * ∑ j, W i j * y j - γ i * y i`
  `z₁ i' = γ i * y i - δ₁ i * z₁ i`
  `z₂ i' = δ₁ i * z₁ i - δ₂ i * z₂ i` -/
namespace ImmuneStages

/-- The rates of the model with city set `ι`. -/
structure Params (ι : Type*) where
  /-- `W i j` is the infection rate from city `j` to city `i`. -/
  W : Matrix ι ι ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Rates of the transition from the first to the second stage of immunity. -/
  δ₁ : ι → ℝ
  /-- Rates at which people in the second stage become susceptible again. -/
  δ₂ : ι → ℝ

/-- The standing assumptions: `W` is nonnegative and irreducible, all `γ i`, `δ₁ i`, `δ₂ i` are
positive. -/
structure Params.Valid {ι : Type*} (P : Params ι) : Prop where
  irreducible : P.W.IsIrreducible
  γ_pos : ∀ i, 0 < P.γ i
  δ₁_pos : ∀ i, 0 < P.δ₁ i
  δ₂_pos : ∀ i, 0 < P.δ₂ i

/-- A state `(y, z₁, z₂)`: the infected fraction and the two immune fractions of every city. -/
abbrev State (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {ι : Type*}

namespace State

/-- Infected fractions. -/
def y (s : State ι) : ι → ℝ := s.1

/-- Fractions in the first stage of immunity. -/
def z₁ (s : State ι) : ι → ℝ := s.2.1

/-- Fractions in the second stage of immunity. -/
def z₂ (s : State ι) : ι → ℝ := s.2.2

/-- Susceptible fractions. -/
def x (s : State ι) (i : ι) : ℝ := 1 - s.y i - s.z₁ i - s.z₂ i

end State

/-- Admissible states: all fractions are nonnegative (their sum is `1`). -/
def admissible (ι : Type*) : Set (State ι) :=
  {s | ∀ i, 0 ≤ s.x i ∧ 0 ≤ s.y i ∧ 0 ≤ s.z₁ i ∧ 0 ≤ s.z₂ i}

/-- States with infection in at least one city. -/
def infected (ι : Type*) : Set (State ι) := {s | ∃ i, s.y i ≠ 0}

/-- The disease-free state: nobody is infected or immune, so `x i = 1` in every city. -/
def diseaseFree (ι : Type*) : State ι := (0, 0, 0)

namespace Params

/-- The next-generation matrix: the number of infections in city `i` caused by one infected person
of city `j` while everybody is susceptible, that is `W i j` times the mean duration `1 / γ j` of an
infection. -/
noncomputable def nextGen (P : Params ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P.W i j / P.γ j

variable [Fintype ι]

/-- Right-hand side of the equation for `y i`. -/
def dy (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  s.x i * ∑ j, P.W i j * s.y j - P.γ i * s.y i

/-- Right-hand side of the equation for `z₁ i`. -/
def dz₁ (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.γ i * s.y i - P.δ₁ i * s.z₁ i

/-- Right-hand side of the equation for `z₂ i`. -/
def dz₂ (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  P.δ₁ i * s.z₁ i - P.δ₂ i * s.z₂ i

/-- The vector field of the model. -/
def field (P : Params ι) (s : State ι) : State ι := (P.dy s, P.dz₁ s, P.dz₂ s)

/-- The basic reproduction number: the spectral radius of the next-generation matrix, over `ℂ`. -/
noncomputable def R0 [DecidableEq ι] (P : Params ι) : ENNReal :=
  spectralRadius ℂ (P.nextGen.map (algebraMap ℝ ℂ))

end Params

end ImmuneStages

/-- **The threshold theorem with two stages of immunity**: any number of cities, `W` nonnegative and
irreducible, all rates positive, no further condition. -/
theorem threshold_immune_stages (n : ℕ) (P : ImmuneStages.Params (Fin n)) (hP : P.Valid) :
    ThresholdLaw P.field (ImmuneStages.admissible (Fin n)) (ImmuneStages.infected (Fin n))
      (ImmuneStages.diseaseFree (Fin n)) P.R0 := by
  sorry

/-! ## 8. Where the behaviour ends: three stages, already in one city

  `x'  = δ₃ * z₃ - β * x * y`,  `y' = β * x * y - γ * y`,
  `z₁' = γ * y - δ₁ * z₁`,  `z₂' = δ₁ * z₁ - δ₂ * z₂`,  `z₃' = δ₂ * z₂ - δ₃ * z₃`

These equations can be read in two ways. As written, `z₁`, `z₂`, `z₃` are three stages of immunity. But only
people in `y` infect others, so one may also call `y`, `z₁`, `z₂` three stages of an infection of which only
the first is infectious, and `z₃` immunity. In this reading nobody recovers in the first two stages, so the
recovery rate is not the same in all stages. -/
namespace ImmuneStages.ThreeStages

/-- The rates. -/
structure Params where
  /-- Infection rate. -/
  β : ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Rate of the transition from the first to the second stage of immunity. -/
  δ₁ : ℝ
  /-- Rate of the transition from the second to the third stage of immunity. -/
  δ₂ : ℝ
  /-- Rate at which people in the third stage become susceptible again. -/
  δ₃ : ℝ

/-- A state `(y, z₁, z₂, z₃)`: the infected fraction and the three immune fractions. -/
abbrev State := ℝ × ℝ × ℝ × ℝ

/-- The susceptible fraction. -/
def State.x (s : State) : ℝ := 1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2

/-- All fractions are nonnegative (their sum is `1`). -/
def admissible : Set State := {s | 0 ≤ s.x ∧ 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2}

/-- States with infection. -/
def infected : Set State := {s | s.1 ≠ 0}

/-- Everybody is susceptible. -/
def diseaseFree : State := (0, 0, 0, 0)

/-- The vector field of the model. -/
def Params.field (P : Params) (s : State) : State :=
  (P.β * s.x * s.1 - P.γ * s.1, P.γ * s.1 - P.δ₁ * s.2.1, P.δ₁ * s.2.1 - P.δ₂ * s.2.2.1,
    P.δ₂ * s.2.2.1 - P.δ₃ * s.2.2.2)

/-- The basic reproduction number: infection rate times mean duration `1 / γ` of an infection. -/
noncomputable def Params.R0 (P : Params) : ENNReal := ENNReal.ofReal (P.β / P.γ)

/-- The rates of the example. -/
def example₃ : Params := { β := 152, γ := 133, δ₁ := 1, δ₂ := 1, δ₃ := 1 }

end ImmuneStages.ThreeStages

/-- **With three stages the threshold behaviour can fail.** This phenomenon has been known since Hethcote, Stech
and van den Driessche (1981); here is a formal proof for one choice of the rates. For the rates `example₃`,
`R0 = 152 / 133 = 8 / 7 > 1` and there is exactly one equilibrium with infection, but it is not stable: there is a fixed distance such that
solutions which start arbitrarily close to the equilibrium reach that distance. Hence `ThresholdLaw` is false.
Nothing is claimed about the size of that distance or about what these solutions do later. -/
theorem three_stages_unstable :
    1 < ImmuneStages.ThreeStages.example₃.R0 ∧
      ∃ e ∈ ImmuneStages.ThreeStages.admissible, e ∈ ImmuneStages.ThreeStages.infected ∧
        ImmuneStages.ThreeStages.example₃.field e = 0 ∧
        (∀ e' ∈ ImmuneStages.ThreeStages.infected,
          ImmuneStages.ThreeStages.example₃.field e' = 0 → e' = e) ∧
        ¬ StableIn ImmuneStages.ThreeStages.example₃.field ImmuneStages.ThreeStages.admissible e := by
  sorry

end SIRS
