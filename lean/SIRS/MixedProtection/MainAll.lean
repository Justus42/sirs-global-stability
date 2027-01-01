module

public import SIRS.MixedProtection.EnergyAll
public import SIRS.MixedProtection.Main
public import SIRS.MixedProtection.StatementAll

@[expose] public section

/-!
# Mixed protection always settles

`settlingAlways` is the proof of `SettlingAlways`, see `SIRS/MixedProtection/StatementAll.lean`. The estimate behind it is
`gap_always`; the step from the estimate to the limits is `settles_of_gap`, as for `settling`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.FixedProtection SIRS.ProtectionSpread SIRS.AgeStructure SIRS.InfectionAge SIRS.GammaProtection

theorem settlingAlways : SettlingAlways := by
  intro n P h lam hl hR J₀ hJ hI S F hc
  obtain ⟨C, l, L⟩ := h.law_cut
  have hT := L.T_pos
  have hR0 : 0 < GammaProtection.R0 lam := one_pos.trans hR
  have hJ0 : 0 < (1 - 1 / GammaProtection.R0 lam) / P.duration := div_pos (by rw [sub_pos, div_lt_one hR0]; exact hR) hT
  refine settles_of_gap L hl hR hJ hI hc fun {j S F B M C' a s₀} Rg H ha hs₀ hS => ?_
  have hj : P.duration * (s₀ / 2 / P.duration) = s₀ / 2 := by field_simp
  rw [Params.cut_still] at L Rg ⊢
  refine ⟨s₀ / 2 / P.duration, by positivity, hj.le, _, by fun_prop, fun x _ => by positivity, fun x _ h0 => ?_,
    gap_always h L Rg hR hs₀ hS (by positivity) hj.le⟩
  have h1 := (mul_eq_zero.1 h0).resolve_left hJ0.ne'
  have h2 : (x - 1 / GammaProtection.R0 lam) ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2)

end SIRS.MixedProtection
