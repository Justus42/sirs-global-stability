module

public import SIRS.GammaProtection.Main
public import SIRS.ProtectionSpread.Main

@[expose] public section

/-!
# Shape 2 is the exact border

One population, a gamma distributed time of protection with shape `k` and rate `r`. This file only puts two results together:
`GammaProtection.settling` (for `k ≤ 2` every course with infection settles, for every infectivity and every `1 < R0`) and
`ProtectionSpread.gammaWaves` (for `k > 2` there are permanent waves for some infectivity and all `R0 > 1` close enough to `1`).

The three conditions in `ExactBorder` say something about *all* infectivities. So for `k > 2` it is not stated that a given
disease has waves, nor that there are waves for large `R0`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SIRS.GammaProtection

open SIRS.FixedProtection SIRS.ProtectionSpread

/-- For every shape `k` and rate `r` the following are equivalent to `k ≤ 2`:

* the variation of the time of protection is at least `1 / √2`, about 71 percent;
* whatever the infectivity with `1 < R0`, every course whose past contains infection tends to the equilibrium;
* there is no permanent wave, for no infectivity with `1 < R0` and no period. -/
def ExactBorder : Prop :=
  ∀ k > 0, ∀ r > 0,
    (k ≤ 2 ↔ 1 / √2 ≤ variation (gammaMeasure k r)) ∧
    (k ≤ 2 ↔ ∀ lam : ℝ → ℝ, IsInfectivity (stillProtected (gammaMeasure k r)) lam → 1 < R0 lam →
      ∀ J₀ : ℝ → ℝ, IsPast (stillProtected (gammaMeasure k r)) J₀ → Infected lam J₀ →
        ∀ S F : ℝ → ℝ, IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S F →
          Tendsto S atTop (𝓝 (1 / R0 lam)) ∧ Tendsto F atTop (𝓝 ((R0 lam - 1) / (k / r)))) ∧
    (k ≤ 2 ↔ ∀ R > 1, ∀ p, ¬ HasWave (gammaMeasure k r) R p)

theorem exactBorder : ExactBorder := fun k hk r hr =>
  ⟨(meanAndVariation k hk r hr).2.2.2.2, (border_settling gammaWaves hk hr).symm, (border gammaWaves hk hr).symm⟩

end SIRS.GammaProtection
