module

public import SIRS.AgeStructure.UniqueStatement

@[expose] public section

/-!
# SIRS with age structure: short infections and long immunity (statement)

The model, its assumptions `Params.Valid`, separable mixing `Params.Separable` and `R0` (`Params.HasR0`) are those of
`SIRS.AgeStructure.Statement`, which come from Okuwa, Inaba, Kuniya 2019. The equilibria are those of
`SIRS.AgeStructure.UniqueStatement`, with the equations at almost every age. The rates are only measurable.

`UniqueTheorem` needs `γ ≤ 2 * δ`: immunity lasts at most twice as long as the infection. Here it may last much longer.
Let `γ₀` be a lower bound of the recovery rate and `δ₀ ≤ γ₀` an upper bound of the rate at which immunity is lost.

* `LowLevelTheorem`: there is at most one equilibrium with infection whose force of infection is at most
  `(√γ₀ - √δ₀) ^ 2` at almost every age.
* `LowTransmissionTheorem`: if transmission is so weak that no equilibrium can exceed this level, there is exactly one
  equilibrium with infection for `1 < R0`.

`LowLevelNumbers` and `LowTransmissionNumbers` are the same for rates per year, if the infection lasts at most 14 days
and immunity at least half a year: `γ ≥ 365 / 14` and `δ ≤ 2`. Then `(√γ₀ - √δ₀) ^ 2` is about 13.6.

Nothing is said about equilibria above the bound in the first theorem, about stability, or about solutions that depend
on time. A bound for `R0` alone, instead of the bound for the transmission, is not claimed to suffice.
-/

open Set MeasureTheory

namespace SIRS.AgeStructure

namespace Params

/-- At almost every age the recovery rate is at least `γ₀`, and the rate at which immunity is lost at most `δ₀`. -/
def RateBounds (P : Params) (γ₀ δ₀ : ℝ) : Prop :=
  ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), γ₀ ≤ P.γ a ∧ P.δ a ≤ δ₀

/-- `I σ` is the density of infected people of age `σ`. The force of infection that they exert is at most `x` at almost
every age. -/
def ForceAtMost (P : Params) (I : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), P.force I a ≤ x

end Params

/-- **At most one low level.** Two equilibria with infection agree at all ages if at both the force of infection is at
most `(√γ₀ - √δ₀) ^ 2` at almost every age. -/
def LowLevelTheorem : Prop :=
  ∀ P : Params, P.Valid → P.Separable → ∀ γ₀ δ₀ : ℝ, δ₀ ≤ γ₀ → P.RateBounds γ₀ δ₀ →
    ∀ S I R S' I' R' : ℝ → ℝ, P.IsEndemicAE S I R → P.IsEndemicAE S' I' R' →
      P.ForceAtMost I ((√γ₀ - √δ₀) ^ 2) → P.ForceAtMost I' ((√γ₀ - √δ₀) ^ 2) →
        EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω)

/-- **Exactly one level if transmission is weak.** `P.force P.pop a` is the force of infection on people of age `a` if
the whole population were infected. If it is at most `γ₀ + (√γ₀ - √δ₀) ^ 2` at almost every age and `1 < R0`, there is an
equilibrium with infection, and every equilibrium with infection agrees with it at all ages. -/
def LowTransmissionTheorem : Prop :=
  ∀ P : Params, P.Valid → P.Separable → ∀ γ₀ δ₀ : ℝ, δ₀ ≤ γ₀ → P.RateBounds γ₀ δ₀ →
    P.ForceAtMost P.pop (γ₀ + (√γ₀ - √δ₀) ^ 2) → (∃ r, P.HasR0 r ∧ 1 < r) →
      ∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R ∧ ∀ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' →
        EqOn S' S (Icc 0 P.ω) ∧ EqOn I' I (Icc 0 P.ω) ∧ EqOn R' R (Icc 0 P.ω)

/-- `LowLevelTheorem` in numbers, for rates per year: if the infection lasts at most 14 days and immunity at least half a
year, there is at most one equilibrium with infection at which susceptible people would be infected at most 13 times a
year. -/
def LowLevelNumbers : Prop :=
  ∀ P : Params, P.Valid → P.Separable → P.RateBounds (365 / 14) 2 →
    ∀ S I R S' I' R' : ℝ → ℝ, P.IsEndemicAE S I R → P.IsEndemicAE S' I' R' →
      P.ForceAtMost I 13 → P.ForceAtMost I' 13 →
        EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω)

/-- `LowTransmissionTheorem` in numbers, for rates per year: the infection lasts at most 14 days, immunity at least half a
year, and the force of infection, if the whole population were infected, is at most 1.5 times the smallest recovery rate
`γ₀`. The bound grows with `γ₀`, because a fixed number would exclude `1 < R0` for much shorter infections. -/
def LowTransmissionNumbers : Prop :=
  ∀ P : Params, P.Valid → P.Separable → ∀ γ₀ ≥ 365 / 14, P.RateBounds γ₀ 2 → P.ForceAtMost P.pop (3 / 2 * γ₀) →
    (∃ r, P.HasR0 r ∧ 1 < r) →
      ∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R ∧ ∀ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' →
        EqOn S' S (Icc 0 P.ω) ∧ EqOn I' I (Icc 0 P.ω) ∧ EqOn R' R (Icc 0 P.ω)

/-- The assumptions of `LowTransmissionNumbers` can be satisfied together, for every number `B` of births per year, with
recovery much faster than the loss of immunity, and with susceptibility that falls with age: everybody older than some age
`c` is less susceptible than everybody younger than `c`, whenever the infected person is older than some age `d`. -/
def ShortExampleTheorem : Prop :=
  ∀ B > 0, ∃ P : Params, P.Valid ∧ P.Separable ∧ P.B = B ∧ (∀ a, P.γ a = 365 / 14 ∧ P.δ a = 2) ∧
    P.ForceAtMost P.pop (3 / 2 * (365 / 14)) ∧ (∃ r, P.HasR0 r ∧ 1 < r) ∧
    ∃ c ∈ Ioo 0 P.ω, ∃ d ∈ Ioo 0 P.ω, ∀ a ∈ Ioo 0 c, ∀ a' ∈ Ioo c P.ω, ∀ σ ∈ Ioo d P.ω, P.β a' σ < P.β a σ

end SIRS.AgeStructure
