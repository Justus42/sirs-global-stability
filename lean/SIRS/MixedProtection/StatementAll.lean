module

public import SIRS.MixedProtection.Statement

@[expose] public section

/-!
# Mixed protection always settles (statement)

The model is that of `SIRS/MixedProtection/Statement.lean`: after every infection the time of protection is drawn anew, first an
infectious stage that ends with rate `c`, then with probability `w i` protection of type `i`, which ends with rate `γ i`. Lifelong
protection and deaths from the disease are types with `γ i = 0`, and then births and natural deaths with rate `0 < m` are needed.

`SettlingAlways` is `Settling` without its two conditions: neither `R0 ≤ 10` nor `LongestBounded` is assumed.

Nothing is said about `R0 ≤ 1`, about infinitely many types, about protection that does not end with constant rates, about several
cities, about infection by shares instead of numbers, about the speed of convergence, or about local stability.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.FixedProtection SIRS.ProtectionSpread

/-- **The infection always settles** for `1 < R0`, whatever the types of protection and whatever the infectivity: every course whose
past contains infection tends to the equilibrium. -/
def SettlingAlways : Prop :=
  ∀ (n : ℕ) (P : Params n), P.Valid → ∀ lam : ℝ → ℝ, IsInfectivity P.stillProtected lam → 1 < GammaProtection.R0 lam →
    ∀ J₀ : ℝ → ℝ, IsPast P.stillProtected J₀ → GammaProtection.Infected lam J₀ →
      ∀ S F : ℝ → ℝ, IsCourse P.stillProtected lam J₀ S F →
        Tendsto S atTop (𝓝 (1 / GammaProtection.R0 lam)) ∧
          Tendsto F atTop (𝓝 ((GammaProtection.R0 lam - 1) / P.duration))

end SIRS.MixedProtection
