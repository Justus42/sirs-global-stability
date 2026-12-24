module

public import SIRS.TwoVariants.Statement

@[expose] public section

/-!
# Two variants: both persist if each can invade the other

Definitions and two statements, no proof. The model, the equilibria with one variant and the word
"invade" are defined in `SIRS/TwoVariants/Statement.lean`.

* `PersistenceStatement`: any number of cities, all rates. The two rates of losing immunity may be
  different, and all rates may differ between the cities.
* `ThreeCityPersistence`: the example `threeCities`.

The proofs are `persistenceTheorem` and `threeCityPersistence` in `SIRS/TwoVariants/Persistence.lean`.
Nothing is claimed about the size of the lower bound, and nothing about whether solutions settle at
an equilibrium or keep oscillating.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

variable {ι : Type*} [Fintype ι]

/-- **Both variants persist in all cities, with a bound that does not depend on the start.**

There is a number `η > 0`, the same for all solutions, with the following property. Take any
admissible solution in which both variants are present at time `0`, that is, for each variant somebody
is infected with it in at least one city, however few. People immune after a variant do not count.
From some time `T` on, all five fractions are at least `η` in every city. The number `η` depends on the
rates, but not on the solution; the time `T` may depend on both. -/
def Params.BothPersist (P : Params ι) : Prop :=
  ∃ η > 0, ∀ s : ℝ → State ι, Solves P.field s → s 0 ∈ TwoVariants.admissible ι →
    (s 0).u ≠ 0 → (s 0).v ≠ 0 →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i,
        η ≤ (s t).x i ∧ η ≤ (s t).u i ∧ η ≤ (s t).v i ∧ η ≤ (s t).p i ∧ η ≤ (s t).q i

/-- **The statement for any number of cities.** Assumptions: `W` and `M` are nonnegative and
irreducible, all recovery rates and all rates of losing immunity are positive, and each variant alone
has a basic reproduction number larger than `1`. Then:

1. Every admissible start has exactly one solution for `t ≥ 0`, and it stays admissible.
2. There are equilibria `e₁` with variant 1 only and `e₂` with variant 2 only such that each variant
   alone settles at its equilibrium.
3. A variant whose invasion number at the equilibrium of the other one is larger than `1` can invade
   this equilibrium.
4. **If each variant can invade the equilibrium of the other one, then both persist.** For a single
   city this says nothing, because there the product of the two invasion numbers is `1`. -/
def PersistenceStatement : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.single₁.Valid → P.single₂.Valid →
    1 < P.single₁.R0 → 1 < P.single₂.R0 →
    (∀ s ∈ admissible (Fin n), ∃ z : ℝ → State (Fin n), z 0 = s ∧ Solves P.field z ∧
      (∀ t, 0 ≤ t → z t ∈ admissible (Fin n)) ∧
      ∀ z' : ℝ → State (Fin n), z' 0 = s → Solves P.field z' → ∀ t, 0 ≤ t → z' t = z t) ∧
    ∃ e₁ e₂ : State (Fin n), P.SettlesAlone₁ e₁ ∧ P.SettlesAlone₂ e₂ ∧
      (1 < P.invasionNumber₂ e₁ → P.Invades₂ e₁) ∧
      (1 < P.invasionNumber₁ e₂ → P.Invades₁ e₂) ∧
      (P.Invades₂ e₁ → P.Invades₁ e₂ → P.BothPersist)

/-- **The statement about the example `threeCities`**: both variants persist in all three cities. -/
def ThreeCityPersistence : Prop := threeCities.BothPersist

end SIRS.TwoVariants
