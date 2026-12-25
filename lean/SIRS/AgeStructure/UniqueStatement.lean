module

public import SIRS.AgeStructure.Statement

@[expose] public section

/-!
# SIRS with age structure: exactly one equilibrium with infection (statement)

The model, its assumptions `Params.Valid`, separable mixing `Params.Separable` and the basic reproduction
number `Params.HasR0` are those of `SIRS.AgeStructure.Statement`, which come from Okuwa, Inaba, Kuniya 2019.
There `CounterexampleTheorem` says that uniqueness can fail for `1 < R0`. Here `UniqueTheorem` says that it
holds if at almost every age the recovery rate is at most twice the rate at which immunity is lost.

That there is an equilibrium with infection for `1 < R0` and none for `R0 ≤ 1` is Theorem 3.7 of the paper,
without `γ ≤ 2 * δ`. What the paper leaves open is uniqueness.

The equations of an equilibrium are required at almost every age, as in (2.11) and (3.1) of the paper. This is
weaker than `Params.IsEquilibrium`, which exempts only finitely many ages. So uniqueness is claimed among more
candidates; `Params.IsEquilibrium.ae` in `UniqueMain` says that under `Params.Valid` no equilibrium of the old
kind is lost. The bounds in `Params.Valid` and the product form hold at every age, in the paper at almost every
age.

Nothing is said here about solutions that depend on time.
-/

open Set MeasureTheory

namespace SIRS.AgeStructure

namespace Params

/-- At almost every age the recovery rate is at most twice the rate at which immunity is lost. -/
def SlowRecovery (P : Params) : Prop := ∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), P.γ a ≤ 2 * P.δ a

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

end Params

/-- **Exactly one equilibrium.** Under the assumptions of the paper, with separable mixing and
`γ ≤ 2 * δ` at almost every age, `R0` exists. If `R0 ≤ 1`, there is no equilibrium with infection. If
`1 < R0`, there is one, and every equilibrium with infection agrees with it at all ages from `0` to `ω`. -/
def UniqueTheorem : Prop :=
  ∀ P : Params, P.Valid → P.Separable → P.SlowRecovery →
    ∃ r, P.HasR0 r ∧
      (r ≤ 1 → ∀ S I R : ℝ → ℝ, ¬ P.IsEndemicAE S I R) ∧
      (1 < r → ∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R ∧
        ∀ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' →
          EqOn S' S (Icc 0 P.ω) ∧ EqOn I' I (Icc 0 P.ω) ∧ EqOn R' R (Icc 0 P.ω))

/-- `UniquenessClaim`, which is false, becomes true with the additional assumption `SlowRecovery`. Here the
equilibria are those of `Statement`. -/
def UniquenessClaimSlow : Prop :=
  ∀ P : Params, P.Valid → P.Separable → P.SlowRecovery → (∃ r, P.HasR0 r ∧ 1 < r) →
    ∀ S I R S' I' R' : ℝ → ℝ, P.IsEndemic S I R → P.IsEndemic S' I' R' →
      EqOn S S' (Icc 0 P.ω) ∧ EqOn I I' (Icc 0 P.ω) ∧ EqOn R R' (Icc 0 P.ω)

/-- The rates of the counterexample, except that immunity is lost at rate `5` at every age. -/
noncomputable def slowRates (B : ℝ) : Params := { rates B with δ := fun _ => 5 }

/-- The assumptions of `UniqueTheorem` can be satisfied together, with `R0` between 10 and 10.001. -/
def ExampleTheorem : Prop :=
  ∀ B > 0, (slowRates B).Valid ∧ (slowRates B).Separable ∧ (slowRates B).SlowRecovery ∧
    ∃ r, (slowRates B).HasR0 r ∧ 10 < r ∧ r < 10.001

end SIRS.AgeStructure
