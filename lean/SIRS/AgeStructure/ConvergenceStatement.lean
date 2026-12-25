module

public import SIRS.AgeStructure.UniqueStatement

@[expose] public section

/-!
# SIRS with age structure: every solution settles (statement)

The model and its assumptions are those of `SIRS.AgeStructure.Statement`. `UniqueTheorem` says that for
`1 < R0` there is exactly one equilibrium with infection if at almost every age the recovery rate is at most
twice the rate at which immunity is lost. `ConvergenceTheorem` says that under the same assumptions every
solution that depends on time tends to this equilibrium, uniformly in age, unless the infection dies out.

Whether a solution exists for given initial data is not part of the statement; in the paper this is
Proposition 2.2.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

namespace Params

/-- `(S, I, R)` is a solution of the model (2.1) for the times `t > 0`, in the demographic steady state (2.6),
with the equations at almost every age. The people born at time `c` have age `a` at time `c + a`, so
`a ↦ S (c + a) a` follows them while they grow older, and its derivative is `(∂/∂t + ∂/∂a) S`. These functions
are absolutely continuous between any two ages below `ω` that are reached after time `0`. All other
requirements are those of `IsSolution`. For `c ≤ 0` the ages start at `-c`, the age at time `0`. -/
structure IsSolutionAE (P : Params) (S I R : ℝ → ℝ → ℝ) : Prop where
  continuous : ∀ t > 0, ContinuousOn (S t) (Icc 0 P.ω) ∧ ContinuousOn (I t) (Icc 0 P.ω) ∧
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

/-- Check of the definitions: an equilibrium is a solution that does not depend on time. -/
theorem isEquilibriumAE_iff (P : Params) (S I R : ℝ → ℝ) :
    P.IsEquilibriumAE S I R ↔ P.IsSolutionAE (fun _ => S) (fun _ => I) (fun _ => R) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨fun _ _ => h1, fun c a b ha hab hb _ => ?_, fun _ _ => h3, fun _ _ => h4, fun _ _ => h5,
      fun _ _ => h6, fun c => h7.mono fun a h _ => h⟩
    rcases (ha.trans hab).eq_or_lt with h0 | h0
    · obtain rfl : a = b := by linarith
      exact ⟨.rfl, .rfl, .rfl⟩
    · have hs : uIcc a b ⊆ uIcc 0 b := by
        rw [uIcc_of_le hab, uIcc_of_le h0.le]; exact Icc_subset_Icc_left ha
      obtain ⟨k1, k2, k3⟩ := h2 b ⟨h0, hb⟩
      exact ⟨k1.mono hs, k2.mono hs, k3.mono hs⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1 1 one_pos, fun a ha => h2 1 0 a le_rfl ha.1.le ha.2 (by norm_num), h3 1 one_pos, h4 1 one_pos,
      h5 1 one_pos, h6 1 one_pos, ?_⟩
    filter_upwards [h7 1, ae_restrict_mem measurableSet_Ioo] with a h ha
    exact h (by linarith [ha.1])

/-- From time `2 * ω` on nobody is infected or immune. -/
def DiesOut (P : Params) (I R : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ≥ 2 * P.ω, ∀ a ∈ Icc 0 P.ω, I t a = 0 ∧ R t a = 0

end Params

/-- **Every solution settles.** Under the assumptions of the paper, with separable mixing, `γ ≤ 2 * δ` at
almost every age and `1 < R0`, there is an equilibrium with infection such that for every solution either the
infection has died out by time `2 * ω`, or the solution tends to this equilibrium, uniformly in age. -/
def ConvergenceTheorem : Prop :=
  ∀ P : Params, P.Valid → P.Separable → P.SlowRecovery → (∃ r, P.HasR0 r ∧ 1 < r) →
    ∃ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' ∧
      ∀ S I R : ℝ → ℝ → ℝ, P.IsSolutionAE S I R →
        P.DiesOut I R ∨
        (TendstoUniformlyOn S S' atTop (Icc 0 P.ω) ∧ TendstoUniformlyOn I I' atTop (Icc 0 P.ω) ∧
          TendstoUniformlyOn R R' atTop (Icc 0 P.ω))

end SIRS.AgeStructure
