module

public import SIRS.AgeStructure.UniqueStatement

@[expose] public section

/-!
# SIRS with age structure: the factor 2 is sharp (statement)

The model, its assumptions `Params.Valid`, separable mixing `Params.Separable`, `R0` (`Params.HasR0`) and
the equilibria are those of `SIRS.AgeStructure.Statement`, which come from Okuwa, Inaba, Kuniya 2019.

`UniqueTheorem` says that there is at most one equilibrium with infection if at almost every age the recovery
rate `γ` is at most twice the rate `δ` at which immunity is lost. `SharpTheorem` says that no factor larger
than 2 would do, not even for rates `γ` and `δ` that are the same at every age. `ThresholdTheorem` puts both
sides together.

The maximal age `ω`, the birth, death and transmission rates may depend on `c`, `δ₀` and `B`. What matters is
`ω * δ₀`, the maximal age measured in mean durations of immunity: 2 is the sharp factor if this number may be
arbitrarily large. If it is bounded, a larger factor may still give uniqueness; nothing is said about that.
The rates are artificial, and nothing is said about how large `ω * δ₀` is, about stability, or about solutions
that depend on time.
-/

open Set MeasureTheory

namespace SIRS.AgeStructure

/-- **The factor 2 is sharp.** For every `c > 2`, every rate `δ₀ > 0` of loss of immunity and every number
`B > 0` of births per unit of time there are parameters that satisfy the assumptions of the paper, with
separable mixing, with loss of immunity at rate `δ₀` and recovery at rate `c * δ₀` at every age, with
`1 < R0`, and with at least three equilibria with infection. -/
def SharpTheorem : Prop :=
  ∀ c > 2, ∀ δ₀ > 0, ∀ B > 0, ∃ P : Params, P.Valid ∧ P.Separable ∧ P.B = B ∧
    (∀ a, P.δ a = δ₀ ∧ P.γ a = c * δ₀) ∧ (∃ r, P.HasR0 r ∧ 1 < r) ∧ P.ThreeEndemic

/-- `UniquenessClaim`, restricted to parameters for which at almost every age the recovery rate is at most `c`
times the rate at which immunity is lost. For `c = 2` this is `UniquenessClaimSlow`. -/
def UniquenessClaimUpTo (c : ℝ) : Prop :=
  ∀ P : Params, P.Valid → P.Separable → (∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), P.γ a ≤ c * P.δ a) →
    (∃ r, P.HasR0 r ∧ 1 < r) →
    ∀ S I R S' I' R' : ℝ → ℝ, P.IsEndemic S I R → P.IsEndemic S' I' R' →
      EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω)

/-- **Both sides.** There is at most one equilibrium with infection for all parameters with `γ ≤ c * δ` and
`1 < R0` exactly if `c ≤ 2`. -/
def ThresholdTheorem : Prop := ∀ c : ℝ, UniquenessClaimUpTo c ↔ c ≤ 2

end SIRS.AgeStructure
