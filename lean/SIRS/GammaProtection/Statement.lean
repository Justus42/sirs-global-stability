module

public import SIRS.ProtectionSpread.Statement

@[expose] public section

/-!
# SIRS with a gamma distributed time of protection of shape at most 2 (statement)

Model and definitions are those of `SIRS/ProtectionSpread/Statement.lean`: one closed population, the time from the infection to
the return of full susceptibility has a distribution `μ`, `stillProtected μ a` is the probability of being still protected at
time `a` after the infection, `lam a` is the mean infectivity at time `a`, and `FixedProtection.IsCourse` are the equations for
the susceptible fraction `S` and the force of infection `F` after a past `J₀`. Here `μ = gammaMeasure k r`, the gamma
distribution with shape `k` and rate `r`.

`ProtectionSpread.GammaWaves` states that for every shape `k > 2` there are permanent waves for some infectivity. Here it is
stated that for `k ≤ 2` there are none, for any infectivity: every infection settles.

**Shape.** The mean is `k / r` and the variation, the standard deviation divided by the mean, is `1 / √k`. So `k ≤ 2` means a
variation of at least `1 / √2`, about 71 percent (`MeanAndVariation`). For `k = 1` the distribution is exponential, for `k = 2`
it is the sum of two independent exponential times with the same mean, the case `c = d`, `m = 0` of `SIRS.InfectionAge`
(`SpecialShapes`).

**Infectivity** is arbitrary, except that it is measurable, bounded, and that nobody infects others after the end of their own
protection (`ProtectionSpread.IsInfectivity`).

**Statements.**

* `ExactlyOneCourse`: every admissible past has exactly one course; in it `0 ≤ S ≤ 1` and `0 ≤ F`.
* `Settling`: for `k ≤ 2` and `1 < R0` every course whose past contains infection tends to the equilibrium
  `S = 1 / R0`, `F = (R0 - 1) / (k / r)`.
* `NoWave`: so for `k ≤ 2` there is no permanent wave in the sense of `ProtectionSpread.HasWave`.
* `OneEquilibrium`: this is the only constant state with infection, and the course after a past at this state is constant.
* `MeanAndVariation`, `SpecialShapes`: controls of the distribution.
* `ExampleTheorem`: the assumptions can be satisfied for all `k`, `r` and `R0`, also with latency.

Nothing is said about `R0 ≤ 1`, about other distributions, about several cities, about births and deaths, about people who
become more careful, or about the speed of convergence.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace SIRS.GammaProtection

open SIRS.FixedProtection SIRS.ProtectionSpread

/-- The basic reproduction number: the number of people that one person infects if everybody else is susceptible. -/
noncomputable def R0 (lam : ℝ → ℝ) : ℝ := ∫ a in Ioi 0, lam a

/-- The past contains infection: the force of infection that those infected before time `0` exert is not zero at almost
every later time. If it is, nobody is ever infected again. -/
def Infected (lam J₀ : ℝ → ℝ) : Prop := ¬ ∀ᵐ t ∂volume.restrict (Ioi 0), ∫ u in Iio 0, lam (t - u) * J₀ u = 0

/-! ## The statements -/

/-- **Every admissible past has exactly one course**, for every shape. -/
def ExactlyOneCourse : Prop :=
  ∀ k > 0, ∀ r > 0, ∀ lam : ℝ → ℝ, IsInfectivity (stillProtected (gammaMeasure k r)) lam →
    ∀ J₀ : ℝ → ℝ, IsPast (stillProtected (gammaMeasure k r)) J₀ →
      ∃ S F : ℝ → ℝ, IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S F ∧
        (∀ t, 0 ≤ t → 0 ≤ S t ∧ S t ≤ 1 ∧ 0 ≤ F t) ∧
        ∀ S' F' : ℝ → ℝ, IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S' F' →
          EqOn S' S (Ici 0) ∧ EqOn F' F (Ici 0)

/-- **The infection always settles**, if the shape is at most `2`. Whatever the infectivity, for `1 < R0` every course whose
past contains infection tends to the equilibrium. -/
def Settling : Prop :=
  ∀ k > 0, k ≤ 2 → ∀ r > 0, ∀ lam : ℝ → ℝ, IsInfectivity (stillProtected (gammaMeasure k r)) lam → 1 < R0 lam →
    ∀ J₀ : ℝ → ℝ, IsPast (stillProtected (gammaMeasure k r)) J₀ → Infected lam J₀ →
      ∀ S F : ℝ → ℝ, IsCourse (stillProtected (gammaMeasure k r)) lam J₀ S F →
        Tendsto S atTop (𝓝 (1 / R0 lam)) ∧ Tendsto F atTop (𝓝 ((R0 lam - 1) / (k / r)))

/-- **No permanent wave** for `k ≤ 2`, in the words of `ProtectionSpread.GammaWaves`. -/
def NoWave : Prop := ∀ k > 0, k ≤ 2 → ∀ r > 0, ∀ R > 1, ∀ p, ¬ HasWave (gammaMeasure k r) R p

/-- **The equilibrium.** For every shape and `1 < R0`, let `S₁ = 1 / R0` and `F₁ = (R0 - 1) / (k / r)`. A constant state with
infection satisfies `S = 1 - k / r * (S * F)` and `F = R0 * (S * F)`, and `S₁`, `F₁` is the only one. The constant past
`J₀ = S₁ * F₁` is admissible and contains infection, and the course after it is constant. -/
def OneEquilibrium : Prop :=
  ∀ k > 0, ∀ r > 0, ∀ lam : ℝ → ℝ, IsInfectivity (stillProtected (gammaMeasure k r)) lam → 1 < R0 lam →
    let S₁ := 1 / R0 lam
    let F₁ := (R0 lam - 1) / (k / r)
    0 < S₁ ∧ 0 < F₁ ∧
      (∀ S F : ℝ, (S = 1 - k / r * (S * F) ∧ F = R0 lam * (S * F) ∧ F ≠ 0) ↔ S = S₁ ∧ F = F₁) ∧
      IsPast (stillProtected (gammaMeasure k r)) (fun _ => S₁ * F₁) ∧ Infected lam (fun _ => S₁ * F₁) ∧
      IsCourse (stillProtected (gammaMeasure k r)) lam (fun _ => S₁ * F₁) (fun _ => S₁) (fun _ => F₁)

/-- `k / r` is the mean time of protection, also as the integral of the probability of being still protected, and the
variation is `1 / √k`. So the shape is at most `2` if and only if the variation is at least `1 / √2`. -/
def MeanAndVariation : Prop :=
  ∀ k > 0, ∀ r > 0, IsDuration (gammaMeasure k r) ∧ mean (gammaMeasure k r) = k / r ∧
    ∫ a in Ioi 0, stillProtected (gammaMeasure k r) a = k / r ∧ variation (gammaMeasure k r) = 1 / √k ∧
    (k ≤ 2 ↔ 1 / √2 ≤ variation (gammaMeasure k r))

/-- For shape `1` the protection is exponential, for shape `2` it is the one of `SIRS.InfectionAge` with `c = d = r`. -/
def SpecialShapes : Prop :=
  ∀ r > 0, ∀ a, 0 ≤ a → stillProtected (gammaMeasure 1 r) a = Real.exp (-r * a) ∧
    ∀ (m : ℝ) (lam : ℝ → ℝ), stillProtected (gammaMeasure 2 r) a = InfectionAge.Params.stillProtected ⟨r, r, m, lam⟩ a

/-- The assumptions of `Settling` can be satisfied together, for every shape, every rate and every `R > 0`, also if nobody
is infectious before a given time `τ`, and with a past after which not everybody is protected at time `0`. -/
def ExampleTheorem : Prop :=
  ∀ k > 0, ∀ r > 0, ∀ R > 0, ∀ τ ≥ 0, ∃ lam : ℝ → ℝ, IsInfectivity (stillProtected (gammaMeasure k r)) lam ∧ R0 lam = R ∧
    (∀ a ∈ Ico 0 τ, lam a = 0) ∧
    ∃ J₀ : ℝ → ℝ, IsPast (stillProtected (gammaMeasure k r)) J₀ ∧ Infected lam J₀ ∧
      ∫ u in Iio 0, stillProtected (gammaMeasure k r) (-u) * J₀ u < 1

end SIRS.GammaProtection
