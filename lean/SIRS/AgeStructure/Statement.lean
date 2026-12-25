module

public import Mathlib

@[expose] public section

/-!
# SIRS with age structure: several equilibria with infection (statement)

The model is that of Okuwa, Inaba, Kuniya, "Mathematical analysis for an age-structured SIRS epidemic
model", Math. Biosci. Eng. 16(5), 2019, 6071–6102, doi 10.3934/mbe.2019304. The numbers (2.1) to (3.21)
below are the numbers of that paper. `S t a`, `I t a`, `R t a` are the densities of susceptible, infected
and immune people of age `a` at time `t`:

`(∂/∂t + ∂/∂a) S = -(μ a + force) * S + δ a * R`
`(∂/∂t + ∂/∂a) I = force * S - (μ a + γ a) * I`
`(∂/∂t + ∂/∂a) R = γ a * I - (μ a + δ a) * R`

`S t 0 = ∫ m * (S + I + R)`, `I t 0 = R t 0 = 0`, `force = ∫ β a σ * I t σ dσ`, all integrals over the ages
from `0` to the maximal age `ω`. The disease does not kill, and everybody is born susceptible.

An equilibrium is a solution that does not depend on time (`isEquilibrium_iff` below). In section 8 the
authors write that they do not know whether the equilibrium with infection is unique, even in the separable
case `β a σ = β₁ a * β₂ σ`. `CounterexampleTheorem` says: with the rates `rates B`, which satisfy all
assumptions of the paper, `R0` is about 10 and there are at least three equilibria with infection. Whether
there are more than three, and whether any of them is stable, is not stated.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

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

/-- `(S, I, R)` is a solution of the model (2.1) for the times `t > 0`, in the demographic steady state
(2.6). The derivative of `h ↦ S (t + h) (a + h)` at `0` is `(∂/∂t + ∂/∂a) S`: it follows people while they
grow older. Rates may jump, so finitely many ages are exempt from the equations, but not from
continuity. For arbitrary measurable rates the paper only asks for the equations at almost every age. So
there are at least as many equilibria in the sense of the paper as in the sense of this file. -/
structure IsSolution (P : Params) (S I R : ℝ → ℝ → ℝ) : Prop where
  continuous : ∀ t > 0, ContinuousOn (S t) (Icc 0 P.ω) ∧ ContinuousOn (I t) (Icc 0 P.ω) ∧
    ContinuousOn (R t) (Icc 0 P.ω)
  nonneg : ∀ t > 0, ∀ a ∈ Icc 0 P.ω, 0 ≤ S t a ∧ 0 ≤ I t a ∧ 0 ≤ R t a
  total : ∀ t > 0, ∀ a ∈ Icc 0 P.ω, S t a + I t a + R t a = P.pop a
  births : ∀ t > 0, S t 0 = ∫ a in 0..P.ω, P.m a * (S t a + I t a + R t a)
  newborn : ∀ t > 0, I t 0 = 0 ∧ R t 0 = 0
  equations : ∃ F : Set ℝ, F.Finite ∧ ∀ t > 0, ∀ a ∈ Ioo 0 P.ω, a ∉ F →
    HasDerivAt (fun h => S (t + h) (a + h))
      (-(P.μ a + P.force (I t) a) * S t a + P.δ a * R t a) 0 ∧
    HasDerivAt (fun h => I (t + h) (a + h))
      (P.force (I t) a * S t a - (P.μ a + P.γ a) * I t a) 0 ∧
    HasDerivAt (fun h => R (t + h) (a + h))
      (P.γ a * I t a - (P.μ a + P.δ a) * R t a) 0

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

/-- Check of the definitions: an equilibrium is a solution that does not depend on time. -/
theorem isEquilibrium_iff (P : Params) (S I R : ℝ → ℝ) :
    P.IsEquilibrium S I R ↔ P.IsSolution (fun _ => S) (fun _ => I) (fun _ => R) := by
  have key : ∀ (f : ℝ → ℝ) (v a : ℝ), HasDerivAt (fun h => f (a + h)) v 0 ↔ HasDerivAt f v a := by
    intro f v a
    constructor
    · intro h
      have h' : HasDerivAt (fun h => f (a + h)) v (a - a) := by simpa using h
      simpa using HasDerivAt.comp_sub_const a a h'
    · intro h
      have h' : HasDerivAt f v (a + 0) := by simpa using h
      exact HasDerivAt.comp_const_add a 0 h'
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, F, hF, h6⟩
    refine ⟨fun _ _ => h1, fun _ _ => h2, fun _ _ => h3, fun _ _ => h4, fun _ _ => h5, F, hF, ?_⟩
    intro t _ a ha haF
    simpa only [key] using h6 a ha haF
  · rintro ⟨h1, h2, h3, h4, h5, F, hF, h6⟩
    refine ⟨h1 1 one_pos, h2 1 one_pos, h3 1 one_pos, h4 1 one_pos, h5 1 one_pos, F, hF, ?_⟩
    intro a ha haF
    simpa only [key] using h6 1 one_pos a ha haF

/-- An equilibrium with infection: at some age there are infected people. -/
def IsEndemic (P : Params) (S I R : ℝ → ℝ) : Prop :=
  P.IsEquilibrium S I R ∧ ∃ a ∈ Ioo 0 P.ω, 0 < I a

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

/-- Check of the definitions: there is at most one such number. -/
theorem HasR0.unique {P : Params} {r r' : ℝ} (h : P.HasR0 r) (h' : P.HasR0 r') : r = r' := by
  obtain ⟨h0, K, hK, hr⟩ := h
  obtain ⟨h0', K', hK', hr'⟩ := h'
  have : K = K' := by
    ext1 φ
    exact Lp.ext ((hK φ).trans (hK' φ).symm)
  subst this
  exact (ENNReal.ofReal_eq_ofReal_iff h0 h0').1 (hr.symm.trans hr')

/-- There are three equilibria with infection. They are different: at every age below `ω` the force of
infection of the first is smaller than that of the second, and that is smaller than that of the third. -/
def ThreeEndemic (P : Params) : Prop :=
  ∃ S₁ I₁ R₁ S₂ I₂ R₂ S₃ I₃ R₃ : ℝ → ℝ,
    P.IsEndemic S₁ I₁ R₁ ∧ P.IsEndemic S₂ I₂ R₂ ∧ P.IsEndemic S₃ I₃ R₃ ∧
    ∀ a ∈ Ico 0 P.ω, 0 < P.force I₁ a ∧ P.force I₁ a < P.force I₂ a ∧ P.force I₂ a < P.force I₃ a

end Params

/-- The example, for any number `B` of births per unit of time. The maximal age is `27`.

| age      | susceptibility | recovery `γ` | loss of immunity `δ` | death rate `μ` | infectivity |
|----------|------|----|----|------------|-------------|
| 0 to 20  | 1    | 10 | 0  | 0          | 0           |
| 20 to 21 | 2000 | 0  | 0  | 0          | 0           |
| 21 to 22 | 1    | 0  | 10 | 0          | 0           |
| 22 to 24 | 1    | 10 | 0  | 0          | 0           |
| 24 to 27 | 1    | 10 | 0  | 1/(27 - a) | 200/(3 * B) |

`β a σ` is the susceptibility at age `a` times the infectivity at age `σ`. -/
noncomputable def rates (B : ℝ) : Params where
  ω := 27
  B := B
  m _ := 2 / 51
  μ a := if a < 24 then 0 else 1 / (27 - a)
  γ a := if a < 20 ∨ 22 ≤ a then 10 else 0
  δ a := if 21 ≤ a ∧ a < 22 then 10 else 0
  β a σ := (if 20 ≤ a ∧ a < 21 then 2000 else 1) * (if 24 ≤ σ then 200 / (3 * B) else 0)

/-- **The counterexample**: all assumptions hold, mixing is separable, `R0` is between 10 and 10.001, and
there are at least three equilibria with infection. -/
def CounterexampleTheorem : Prop :=
  ∀ B > 0, (rates B).Valid ∧ (rates B).Separable ∧
    (∃ r, (rates B).HasR0 r ∧ 10 < r ∧ r < 10.001) ∧ (rates B).ThreeEndemic

/-- The claim that the counterexample refutes: under the assumptions of the paper, with separable mixing and
`1 < R0`, any two equilibria with infection are equal. -/
def UniquenessClaim : Prop :=
  ∀ P : Params, P.Valid → P.Separable → (∃ r, P.HasR0 r ∧ 1 < r) →
    ∀ S I R S' I' R' : ℝ → ℝ, P.IsEndemic S I R → P.IsEndemic S' I' R' →
      EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω)

end SIRS.AgeStructure
