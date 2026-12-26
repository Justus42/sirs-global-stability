module

public import SIRS.AgeStructure.ConvergenceStatement

@[expose] public section

/-!
# SIRS with age structure: every start has exactly one solution (statement)

The model and its assumptions `Params.Valid` are those of `SIRS.AgeStructure.Statement`, the solutions are those
of `ConvergenceStatement` (`Params.IsSolutionAE`). `ConvergenceTheorem` speaks about every solution but does not
say that there are any. `ExistenceTheorem` says that for every state at time `0` there is exactly one solution.
In Okuwa, Inaba, Kuniya 2019 this is Proposition 2.2. Mixing need not be separable, and nothing is assumed about
`R0`. `StartTheorem` says that no solution is missed: each one comes from exactly one such state.
`SettlingTheorem` joins this to `ConvergenceTheorem`.

In the paper a state is a class of integrable functions that agree at almost every age. Here a state has a value
at each age, and so has a solution. `AlmostEqualTheorem` says that this makes no difference: changing the state
at time `0` on a null set of ages changes the solution at each time only on a null set of ages.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

namespace Params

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

end Params

/-- **Existence and uniqueness.** Under the assumptions of the paper, for every admissible state at time `0`
there is a solution for all times `t > 0` that starts there, and any other solution that starts there agrees
with it at all times `t > 0` and all ages from `0` to `ω`. -/
def ExistenceTheorem : Prop :=
  ∀ P : Params, P.Valid → ∀ S₀ I₀ R₀ : ℝ → ℝ, P.IsStart S₀ I₀ R₀ →
    ∃ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R ∧ P.StartsAt S I R S₀ I₀ R₀ ∧
      ∀ S' I' R' : ℝ → ℝ → ℝ, P.IsSolutionAE S' I' R' → P.StartsAt S' I' R' S₀ I₀ R₀ →
        ∀ t > 0, EqOn (S' t) (S t) (Icc 0 P.ω) ∧ EqOn (I' t) (I t) (Icc 0 P.ω) ∧
          EqOn (R' t) (R t) (Icc 0 P.ω)

/-- **Every solution has a start.** Under the assumptions of the paper, every solution for the times `t > 0`
starts in an admissible state, and in no other. -/
def StartTheorem : Prop :=
  ∀ P : Params, P.Valid → ∀ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R →
    ∃ S₀ I₀ R₀ : ℝ → ℝ, P.IsStart S₀ I₀ R₀ ∧ P.StartsAt S I R S₀ I₀ R₀ ∧
      ∀ S₀' I₀' R₀' : ℝ → ℝ, P.StartsAt S I R S₀' I₀' R₀' →
        EqOn S₀' S₀ (Ico 0 P.ω) ∧ EqOn I₀' I₀ (Ico 0 P.ω) ∧ EqOn R₀' R₀ (Ico 0 P.ω)

/-- **Null sets do not matter.** If two solutions start in states that agree at almost every age, then at each
time `t > 0` they agree at almost every age, and at every age `a < t`, that is, for all who were born after
time `0`. -/
def AlmostEqualTheorem : Prop :=
  ∀ P : Params, P.Valid → ∀ S I R S' I' R' : ℝ → ℝ → ℝ, ∀ S₀ I₀ R₀ S₀' I₀' R₀' : ℝ → ℝ,
    P.IsSolutionAE S I R → P.StartsAt S I R S₀ I₀ R₀ →
    P.IsSolutionAE S' I' R' → P.StartsAt S' I' R' S₀' I₀' R₀' →
    (∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), S₀ a = S₀' a ∧ I₀ a = I₀' a ∧ R₀ a = R₀' a) →
    ∀ t > 0, (∀ᵐ a ∂volume.restrict (Ioo 0 P.ω), S t a = S' t a ∧ I t a = I' t a ∧ R t a = R' t a) ∧
      ∀ a ∈ Icc 0 P.ω, a < t → S t a = S' t a ∧ I t a = I' t a ∧ R t a = R' t a

/-- **From every start with infection to the equilibrium.** Under the assumptions of `ConvergenceTheorem` there
is an equilibrium with infection such that for every admissible state at time `0` with infected people there is
exactly one solution that starts there, and it tends to this equilibrium, uniformly in age. -/
def SettlingTheorem : Prop :=
  ∀ P : Params, P.Valid → P.Separable → P.SlowRecovery → (∃ r, P.HasR0 r ∧ 1 < r) →
    ∃ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' ∧
      ∀ S₀ I₀ R₀ : ℝ → ℝ, P.IsStart S₀ I₀ R₀ → 0 < ∫ a in 0..P.ω, I₀ a →
        ∃ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R ∧ P.StartsAt S I R S₀ I₀ R₀ ∧
          (∀ S₁ I₁ R₁ : ℝ → ℝ → ℝ, P.IsSolutionAE S₁ I₁ R₁ → P.StartsAt S₁ I₁ R₁ S₀ I₀ R₀ →
            ∀ t > 0, EqOn (S₁ t) (S t) (Icc 0 P.ω) ∧ EqOn (I₁ t) (I t) (Icc 0 P.ω) ∧
              EqOn (R₁ t) (R t) (Icc 0 P.ω)) ∧
          TendstoUniformlyOn S S' atTop (Icc 0 P.ω) ∧ TendstoUniformlyOn I I' atTop (Icc 0 P.ω) ∧
            TendstoUniformlyOn R R' atTop (Icc 0 P.ω)

end SIRS.AgeStructure
