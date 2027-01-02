module

public import SIRS.InfectionNetwork.Main
public import SIRS.InfectionAge.Main
public import SIRS.InfectionResponse.Controls
public import SIRS.InfectionDelay.Main
public import SIRS.InfectionDelay.Stability
public import SIRS.FixedProtection.Main
public import SIRS.FixedProtection.Compare
public import SIRS.ProtectionSpread.Main
public import SIRS.GammaProtection.Border
public import SIRS.MixedProtection.Main
public import SIRS.MixedProtection.MainAll
public import SIRS.PartialProtection.Main

/-!
# The proofs for `ChallengeWaningSIRS.lean`

The proof development is in the folders `SIRS/InfectionAge/` (one population), `SIRS/InfectionNetwork/` (networks),
`SIRS/InfectionResponse/` (caution at high case numbers), `SIRS/FixedProtection/` (protection of fixed length),
`SIRS/ProtectionSpread/` (arbitrary distributions), `SIRS/GammaProtection/` (gamma distributions), `SIRS/InfectionDelay/` (a
fixed delay and saturation), `SIRS/MixedProtection/` (mixed protection and deaths from the disease) and
`SIRS/PartialProtection/` (protection that is lost in two steps) of this project. This file repeats the definitions of
`ChallengeWaningSIRS.lean` word for word and translates: `Params.lib`, `Start.lib`, `Net.lib`, `CautiousNet.lib`,
`DelayParams.lib`, `DelayStart.lib`, `MixedParams.lib`, `Params.partialLib` and `Start.partialLib` turn the data of this file into the data of the library, and every notion here is the
notion there. The theorems then are `exactlyOneCourse`, `endemicLevel` and `settling` of the first three folders,
`onePopulation` and `exampleResponses` of the third, `wavesExist`, `waveInNumbers`, `uniqueCourse`, `ordinaryCase` and
`onlyTheDistributionMatters` of the fourth, `littleVariationGivesWaves` and `gammaWaves` of the fifth, `exactlyOneCourse`,
`settling` and `exactBorder` of the sixth, and `exactlyOneCourseAnySize`, `endemicLevel`, `stableAnySize`, `bothFailAnySize`
and `bothFailExample` of the seventh, and `exactlyOneCourse`, `oneEquilibrium`, `meanDurations`, `settlingAlways`,
`ordinaryEquations`, `exampleInNumbers` and `exampleTheorem` of the eighth, and `exactlyOneCourse`, `endemicLevel` and `settling` of the
last one.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace WaningSIRS

/-! ## One population -/

/-- The data of the model for one population. Only the values of `lam` at times `0 ≤ a` matter. -/
structure Params where
  /-- The rate at which people leave the first stage of protection, in the ordinary SIRS model the recovery rate. -/
  c : ℝ
  /-- The rate at which people leave the second stage of protection and are susceptible again. -/
  d : ℝ
  /-- The death rate, the same for all. Every death is replaced by a susceptible newborn. `m = 0` is a closed population. -/
  m : ℝ
  /-- `lam a` is the mean infectivity of a person at time `a` after the infection, among those still alive. -/
  lam : ℝ → ℝ

namespace Params

/-- The probability of being still protected at time `a` after the infection, if one does not die: either the first
stage still lasts, or it ended at a time `s` and the second one still lasts. -/
noncomputable def stillProtected (P : Params) (a : ℝ) : ℝ :=
  Real.exp (-P.c * a) + ∫ s in 0..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s))

/-- The assumptions on the data. -/
structure Valid (P : Params) : Prop where
  c_pos : 0 < P.c
  d_pos : 0 < P.d
  m_nonneg : 0 ≤ P.m
  lam_measurable : Measurable P.lam
  lam_nonneg : ∀ a, 0 ≤ a → 0 ≤ P.lam a
  /-- Infectivity is bounded, and it ends with the protection at the latest. -/
  lam_le : ∃ C, ∀ a, 0 ≤ a → P.lam a ≤ C * P.stillProtected a

/-- The infectivity at time `a` after the infection, with the dead counted as not infectious. -/
noncomputable def kernel (P : Params) (a : ℝ) : ℝ := Real.exp (-P.m * a) * P.lam a

/-- The basic reproduction number: the number of people that one person infects if everybody else is susceptible. -/
noncomputable def R0 (P : Params) : ℝ := ∫ a in Ioi 0, P.kernel a

/-- The mean time from the infection to the end of the protection or death. -/
noncomputable def duration (P : Params) : ℝ := (P.c + P.d + P.m) / ((P.c + P.m) * (P.d + P.m))

end Params

/-- The state of a population at time `0`, and the influence of those infected before. -/
structure Start where
  /-- The fraction in the first stage at time `0`. -/
  y₀ : ℝ
  /-- The fraction in the second stage at time `0`. -/
  z₀ : ℝ
  /-- The force of infection that those infected before time `0` exert at time `t`. -/
  F₀ : ℝ → ℝ

namespace Start

/-- The admissible starts. Only the values of `F₀` at times `0 ≤ t` matter. -/
structure Valid (A : Start) : Prop where
  y₀_nonneg : 0 ≤ A.y₀
  z₀_nonneg : 0 ≤ A.z₀
  sum_le_one : A.y₀ + A.z₀ ≤ 1
  F₀_measurable : Measurable A.F₀
  F₀_nonneg : ∀ t, 0 ≤ t → 0 ≤ A.F₀ t
  F₀_bounded : ∃ C, ∀ t, 0 ≤ t → A.F₀ t ≤ C
  F₀_integrable : IntegrableOn A.F₀ (Ioi 0)
  F₀_tendsto : Tendsto A.F₀ atTop (𝓝 0)

/-- The start contains infection: `F₀` is not zero at almost every time. If it is, there are no infections from time `0` on. -/
def Infected (A : Start) : Prop := ¬ ∀ᵐ t ∂volume.restrict (Ioi 0), A.F₀ t = 0

end Start

namespace Params

/-- `y`, `z`, `F` are the two protected fractions and the force of infection from time `0` on, with start `A`. -/
structure IsCourse (P : Params) (A : Start) (y z F : ℝ → ℝ) : Prop where
  y_continuous : ContinuousOn y (Ici 0)
  z_continuous : ContinuousOn z (Ici 0)
  F_measurable : Measurable F
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, |F t| ≤ C
  /-- `y' = (1 - y - z) * F - (c + m) * y` -/
  y_eq : ∀ t, 0 ≤ t → y t = A.y₀ + ∫ s in 0..t, ((1 - y s - z s) * F s - (P.c + P.m) * y s)
  /-- `z' = c * y - (d + m) * z` -/
  z_eq : ∀ t, 0 ≤ t → z t = A.z₀ + ∫ s in 0..t, (P.c * y s - (P.d + P.m) * z s)
  /-- Those infected at time `s` contribute `kernel (t - s)` at time `t`. -/
  F_eq : ∀ t, 0 ≤ t → F t = A.F₀ t + ∫ s in 0..t, P.kernel (t - s) * ((1 - y s - z s) * F s)

/-- A constant state of the population: everything flows in as fast as it flows out, and `F` is the force of infection
of a constant number `(1 - y - z) * F` of infections per unit of time. -/
structure IsEquilibrium (P : Params) (y z F : ℝ) : Prop where
  y_eq : (1 - y - z) * F = (P.c + P.m) * y
  z_eq : P.c * y = (P.d + P.m) * z
  F_eq : F = P.R0 * ((1 - y - z) * F)

/-- The number of infections per unit of time at the equilibrium with infection. -/
noncomputable def endemicRate (P : Params) : ℝ := (1 - 1 / P.R0) / P.duration

/-- The fraction in the first stage at the equilibrium with infection. -/
noncomputable def endemicY (P : Params) : ℝ := P.endemicRate / (P.c + P.m)

/-- The fraction in the second stage at the equilibrium with infection. -/
noncomputable def endemicZ (P : Params) : ℝ := P.c * P.endemicRate / ((P.c + P.m) * (P.d + P.m))

/-- The force of infection at the equilibrium with infection. -/
noncomputable def endemicF (P : Params) : ℝ := (P.R0 - 1) / P.duration

end Params

/-! ## Finitely many cities -/

/-- The data of the model for a network with city set `ι`. Only the values of `lam i j` at times `0 ≤ a` matter. -/
structure Net (ι : Type*) where
  /-- The rates at which people leave the first stage of protection. -/
  c : ι → ℝ
  /-- The rates at which people leave the second stage of protection and are susceptible again. -/
  d : ι → ℝ
  /-- The death rates, in every city the same for all. Every death is replaced by a susceptible newborn. -/
  m : ι → ℝ
  /-- `lam i j a` is the mean infectivity towards city `i` of a person of city `j` at time `a` after the infection. -/
  lam : ι → ι → ℝ → ℝ

namespace Net

variable {ι : Type*}

/-- One population with the rates of city `j` and the infectivity of its people towards city `i`. -/
def link (N : Net ι) (i j : ι) : Params := ⟨N.c j, N.d j, N.m j, N.lam i j⟩

/-- The assumptions on the data, for every pair of cities those for one population: `0 < c j`, `0 < d j`, `0 ≤ m j`,
`lam i j` is measurable, not negative and at most `C * stillProtected`. -/
def Valid (N : Net ι) : Prop := ∀ i j, (N.link i j).Valid

/-- The next-generation matrix, the integral of `exp (-m j * a) * lam i j a`. In cities of equal size this is the number
of people in city `i` that one person of city `j` infects if everybody else is susceptible. Otherwise it is that number
times the size of `j` divided by the size of `i`, which does not change `R0`. -/
noncomputable def nextGen (N : Net ι) : Matrix ι ι ℝ := Matrix.of fun i j => (N.link i j).R0

/-- The basic reproduction number: the spectral radius of the next-generation matrix. It is taken over `ℂ`, so that all
eigenvalues count, and has values in `[0, ∞]`. -/
noncomputable def R0 [Fintype ι] [DecidableEq ι] (N : Net ι) : ENNReal :=
  spectralRadius ℂ (N.nextGen.map (algebraMap ℝ ℂ))

variable [Fintype ι]

/-- `y`, `z`, `F` are the two protected fractions and the force of infection in every city from time `0` on. `A i` is the
start in city `i`; `(A i).F₀ t` is the force of infection that those infected before time `0`, in all cities, exert in city
`i` at time `t`. -/
structure IsCourse (N : Net ι) (A : ι → Start) (y z F : ι → ℝ → ℝ) : Prop where
  y_continuous : ∀ i, ContinuousOn (y i) (Ici 0)
  z_continuous : ∀ i, ContinuousOn (z i) (Ici 0)
  F_measurable : ∀ i, Measurable (F i)
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ i T, ∃ C, ∀ t ∈ Icc 0 T, |F i t| ≤ C
  /-- `(y i)' = (1 - y i - z i) * F i - (c i + m i) * y i` -/
  y_eq : ∀ i t, 0 ≤ t →
    y i t = (A i).y₀ + ∫ s in 0..t, ((1 - y i s - z i s) * F i s - (N.c i + N.m i) * y i s)
  /-- `(z i)' = c i * y i - (d i + m i) * z i` -/
  z_eq : ∀ i t, 0 ≤ t → z i t = (A i).z₀ + ∫ s in 0..t, (N.c i * y i s - (N.d i + N.m i) * z i s)
  /-- Those infected in city `j` at time `s` contribute `(N.link i j).kernel (t - s)` in city `i` at time `t`. -/
  F_eq : ∀ i t, 0 ≤ t →
    F i t = (A i).F₀ t + ∑ j, ∫ s in 0..t, (N.link i j).kernel (t - s) * ((1 - y j s - z j s) * F j s)

/-- A constant state of the network with infection: the fractions are not negative, everything flows in as fast as it
flows out, `F` is the force of infection of the constant numbers `(1 - y j - z j) * F j` of infections per unit of time,
and `F` is not zero in every city. -/
structure IsEndemic (N : Net ι) (y z F : ι → ℝ) : Prop where
  y_nonneg : ∀ i, 0 ≤ y i
  z_nonneg : ∀ i, 0 ≤ z i
  sum_le_one : ∀ i, y i + z i ≤ 1
  y_eq : ∀ i, (1 - y i - z i) * F i = (N.c i + N.m i) * y i
  z_eq : ∀ i, N.c i * y i = (N.d i + N.m i) * z i
  F_eq : ∀ i, F i = ∑ j, N.nextGen i j * ((1 - y j - z j) * F j)
  F_ne_zero : F ≠ 0

end Net

/-! ## Caution at high case numbers -/

/-- `g` describes how a susceptible person is infected if the force of infection is `x`: at the rate `g x` instead of `x`, because
people become more careful as the risk of infection grows, or because infection saturates. Its slope at `0` is `r`. Only the values
at `0 ≤ x` matter. -/
structure IsResponse (g : ℝ → ℝ) (r : ℝ) : Prop where
  zero : g 0 = 0
  /-- More infectious people never infect fewer. -/
  mono : MonotoneOn g (Ici 0)
  /-- The effect per infectious person never grows: `g y / y ≤ g x / x` for `0 < x ≤ y`. -/
  per_person : ∀ x y, 0 < x → x ≤ y → g y * x ≤ g x * y
  slope_pos : 0 < r
  slope : HasDerivWithinAt g r (Ici 0) 0

/-- A network in which every city has its own response `g i`, with slope `r i` at `0`. -/
structure CautiousNet (ι : Type*) where
  /-- The rates and the courses of infectivity, with the meaning they have without a response. -/
  net : Net ι
  /-- The rate at which a susceptible person of city `i` is infected, as a function of the force of infection. -/
  g : ι → ℝ → ℝ
  /-- The slopes of the responses at `0`. -/
  r : ι → ℝ

namespace CautiousNet

variable {ι : Type*}

/-- The assumptions on the data. -/
structure Valid (N : CautiousNet ι) : Prop where
  net : N.net.Valid
  response : ∀ i, IsResponse (N.g i) (N.r i)

/-- The next-generation matrix while there are few infections and nobody is more careful yet. -/
noncomputable def nextGen (N : CautiousNet ι) : Matrix ι ι ℝ := Matrix.of fun i j => N.r i * N.net.nextGen i j

/-- The basic reproduction number while there are few infections: the spectral radius of `nextGen`. -/
noncomputable def R0 [Fintype ι] [DecidableEq ι] (N : CautiousNet ι) : ENNReal :=
  spectralRadius ℂ (N.nextGen.map (algebraMap ℝ ℂ))

variable [Fintype ι]

/-- As `Net.IsCourse`, with `g i (F i)` in the place of `F i` wherever new infections are counted. -/
structure IsCourse (N : CautiousNet ι) (A : ι → Start) (y z F : ι → ℝ → ℝ) : Prop where
  y_continuous : ∀ i, ContinuousOn (y i) (Ici 0)
  z_continuous : ∀ i, ContinuousOn (z i) (Ici 0)
  F_measurable : ∀ i, Measurable (F i)
  /-- The responses are given for `0 ≤ F` only. -/
  F_nonneg : ∀ i t, 0 ≤ t → 0 ≤ F i t
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ i T, ∃ C, ∀ t ∈ Icc 0 T, F i t ≤ C
  /-- `(y i)' = (1 - y i - z i) * g i (F i) - (c i + m i) * y i` -/
  y_eq : ∀ i t, 0 ≤ t →
    y i t = (A i).y₀ + ∫ s in 0..t, ((1 - y i s - z i s) * N.g i (F i s) - (N.net.c i + N.net.m i) * y i s)
  /-- `(z i)' = c i * y i - (d i + m i) * z i` -/
  z_eq : ∀ i t, 0 ≤ t →
    z i t = (A i).z₀ + ∫ s in 0..t, (N.net.c i * y i s - (N.net.d i + N.net.m i) * z i s)
  /-- Those infected in city `j` at time `s` contribute `(N.net.link i j).kernel (t - s)` in city `i` at time `t`. -/
  F_eq : ∀ i t, 0 ≤ t →
    F i t = (A i).F₀ t + ∑ j, ∫ s in 0..t, (N.net.link i j).kernel (t - s) * ((1 - y j s - z j s) * N.g j (F j s))

/-- A constant state of the network with infection, as in `Net.IsEndemic`. -/
structure IsEndemic (N : CautiousNet ι) (y z F : ι → ℝ) : Prop where
  y_nonneg : ∀ i, 0 ≤ y i
  z_nonneg : ∀ i, 0 ≤ z i
  sum_le_one : ∀ i, y i + z i ≤ 1
  F_nonneg : ∀ i, 0 ≤ F i
  y_eq : ∀ i, (1 - y i - z i) * N.g i (F i) = (N.net.c i + N.net.m i) * y i
  z_eq : ∀ i, N.net.c i * y i = (N.net.d i + N.net.m i) * z i
  F_eq : ∀ i, F i = ∑ j, N.net.nextGen i j * ((1 - y j - z j) * N.g j (F j))
  F_ne_zero : F ≠ 0

end CautiousNet

/-- One population with the response `g`, as a network with a single city. -/
def Params.cautious (P : Params) (g : ℝ → ℝ) (r : ℝ) : CautiousNet (Fin 1) :=
  ⟨⟨fun _ => P.c, fun _ => P.d, fun _ => P.m, fun _ _ => P.lam⟩, fun _ => g, fun _ => r⟩

/-! ## A fixed delay and saturation -/

/-- The data of system (6.1) of Enatsu, Nakata and Muroya (Acta Math. Sci. 32, 2012, 851-865), in the letters used there:
`S' = B - μ S - β S G(I(t - h)) + δ R`, `I' = β S G(I(t - h)) - (μ + γ) I`, `R' = γ I - (μ + δ) R`. -/
structure DelayParams where
  /-- The number of people who join the population per unit of time, all of them susceptible. -/
  B : ℝ
  /-- The death rate, the same for all. -/
  μ : ℝ
  /-- The transmission rate. -/
  β : ℝ
  /-- The strength of the saturation. -/
  α : ℝ
  /-- The rate of recovery. -/
  γ : ℝ
  /-- The rate at which immunity is lost. -/
  δ : ℝ
  /-- The delay. -/
  h : ℝ

/-- What is given at the start: `S` and `R` at time `0`, and `I` on `[-h, 0]`. They are numbers of people, not fractions. -/
structure DelayStart where
  S₀ : ℝ
  I₀ : ℝ → ℝ
  R₀ : ℝ

namespace DelayParams

/-- The assumptions of the paper on the data. -/
structure Valid (P : DelayParams) : Prop where
  B_pos : 0 < P.B
  μ_pos : 0 < P.μ
  β_pos : 0 < P.β
  α_pos : 0 < P.α
  γ_pos : 0 < P.γ
  δ_nonneg : 0 ≤ P.δ
  h_pos : 0 < P.h

/-- The saturated effect of `x` infectious people. -/
noncomputable def G (P : DelayParams) (x : ℝ) : ℝ := x / (1 + P.α * x)

/-- The basic reproduction number, (1.3) in the paper. -/
noncomputable def R0 (P : DelayParams) : ℝ := P.B * P.β / (P.μ * (P.μ + P.γ))

/-- The admissible starts, with a population of any size. The paper also asks for `S`, `I`, `R` to be positive at time `0`. -/
structure IsStart (P : DelayParams) (A : DelayStart) : Prop where
  S_nonneg : 0 ≤ A.S₀
  I_continuous : ContinuousOn A.I₀ (Icc (-P.h) 0)
  I_nonneg : ∀ θ ∈ Icc (-P.h) 0, 0 ≤ A.I₀ θ
  R_nonneg : 0 ≤ A.R₀

/-- There was infection at some time in `[-h, 0]`. -/
def Infected (P : DelayParams) (A : DelayStart) : Prop := ∃ θ ∈ Icc (-P.h) 0, 0 < A.I₀ θ

/-- `S`, `I`, `R` solve the system from time `0` on, with start `A`. At time `0` the derivatives are those from the right. -/
structure IsCourse (P : DelayParams) (A : DelayStart) (S I R : ℝ → ℝ) : Prop where
  S_start : S 0 = A.S₀
  I_start : ∀ θ ∈ Icc (-P.h) 0, I θ = A.I₀ θ
  R_start : R 0 = A.R₀
  S_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt S (P.B - P.μ * S t - P.β * S t * P.G (I (t - P.h)) + P.δ * R t) (Ici 0) t
  I_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt I (P.β * S t * P.G (I (t - P.h)) - (P.μ + P.γ) * I t) (Ici 0) t
  R_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt R (P.γ * I t - (P.μ + P.δ) * R t) (Ici 0) t

/-- An equilibrium with infection. -/
structure IsEndemic (P : DelayParams) (S₁ I₁ R₁ : ℝ) : Prop where
  S_pos : 0 < S₁
  I_pos : 0 < I₁
  R_pos : 0 < R₁
  S_eq : P.B - P.μ * S₁ - P.β * S₁ * P.G I₁ + P.δ * R₁ = 0
  I_eq : P.β * S₁ * P.G I₁ - (P.μ + P.γ) * I₁ = 0
  R_eq : P.γ * I₁ - (P.μ + P.δ) * R₁ = 0

/-- The equilibrium `(S₁, I₁, R₁)` is globally asymptotically stable among all courses with infection in the start. A start
near the equilibrium has infection, because `0 < I₁`. -/
structure GloballyStable (P : DelayParams) (S₁ I₁ R₁ : ℝ) : Prop where
  /-- Courses that start near the equilibrium stay near it. -/
  stays_near : ∀ η > 0, ∃ ζ > 0, ∀ A : DelayStart, P.IsStart A →
    |A.S₀ - S₁| < ζ → (∀ θ ∈ Icc (-P.h) 0, |A.I₀ θ - I₁| < ζ) → |A.R₀ - R₁| < ζ →
      ∀ S I R : ℝ → ℝ, P.IsCourse A S I R → ∀ t, 0 ≤ t → |S t - S₁| < η ∧ |I t - I₁| < η ∧ |R t - R₁| < η
  /-- Every course with infection in the start tends to the equilibrium. -/
  tends : ∀ A : DelayStart, P.IsStart A → P.Infected A → ∀ S I R : ℝ → ℝ, P.IsCourse A S I R →
    Tendsto S atTop (𝓝 S₁) ∧ Tendsto I atTop (𝓝 I₁) ∧ Tendsto R atTop (𝓝 R₁)

/-- (6.2) in the paper: immunity is lost fast. For `1 < R0` global asymptotic stability is known under this condition. -/
def FastLoss (P : DelayParams) : Prop := P.β * P.γ / (P.α * (P.μ + P.γ) + P.β) - P.μ < P.δ

/-- Condition (I) of Theorem 1.2 of the paper on the constants `C₁`, `C₂`, for the equilibrium value `I₁`. -/
structure Constants (P : DelayParams) (I₁ C₁ C₂ : ℝ) : Prop where
  C₁_pos : 0 < C₁
  C₂_pos : 0 < C₂
  C₁_le : ∀ x, 0 ≤ x → x ≤ P.B / P.μ → x ≠ I₁ → C₁ ≤ (P.G x - P.G I₁) / (x - I₁)
  C₂_le : ∀ x, 0 < x → x ≤ P.B / P.μ → x ≠ I₁ → C₂ ≤ (x / P.G x - I₁ / P.G I₁) / (x - I₁)

/-- The bound `δ₂(α)` of Corollary 6.1 of the paper. It depends on the choice of `C₁` and `C₂`. -/
noncomputable def lossBound (P : DelayParams) (C₁ C₂ : ℝ) : ℝ :=
  2 * C₁ * C₂ * (P.μ + P.γ) * P.B / (P.μ + P.β * P.G (P.B / P.μ)) +
    √((2 * C₁ * C₂ * (P.μ + P.γ) * P.B / (P.μ + P.β * P.G (P.B / P.μ))) ^ 2 +
      4 * P.μ * C₁ * C₂ * (P.μ + P.γ) * P.B / (P.μ + P.β * P.G (P.B / P.μ)))

/-- (6.3) in the paper: immunity is lost slowly. For `1 < R0` the paper proves global asymptotic stability under this
condition. -/
def SlowLoss (P : DelayParams) (C₁ C₂ : ℝ) : Prop := 0 ≤ P.δ ∧ P.δ < P.lossBound C₁ C₂

end DelayParams

/-! ## Protection of fixed length -/

/-- The admissible pasts for the protection `Q`. Only the values of `J₀` at times `u < 0` matter. -/
structure IsPast (Q J₀ : ℝ → ℝ) : Prop where
  measurable : Measurable J₀
  nonneg : ∀ u < 0, 0 ≤ J₀ u
  bounded : ∃ C, ∀ u < 0, J₀ u ≤ C
  /-- At time `0` at most everybody is protected. -/
  protected_le_one : ∫ u in Iio 0, Q (-u) * J₀ u ≤ 1

/-- The model with a general protection, for one closed population without births and deaths. `Q a` is the probability of being
still protected at time `a` after the infection, `lam a` is the mean infectivity, and `J₀ u` is the number of infections per
unit of time at the time `u < 0`. `S` and `F` are the susceptible fraction and the force of infection from time `0` on, after
the past `J₀`. -/
structure IsCourseAfter (Q lam J₀ S F : ℝ → ℝ) : Prop where
  S_continuous : ContinuousOn S (Ici 0)
  F_measurable : Measurable F
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, |F t| ≤ C
  /-- Everybody is susceptible who is not protected by an earlier infection. -/
  S_eq : ∀ t, 0 ≤ t → S t = 1 - (∫ u in Iio 0, Q (t - u) * J₀ u) - ∫ s in 0..t, Q (t - s) * (S s * F s)
  /-- Those infected at time `s` contribute `lam (t - s)` at time `t`. -/
  F_eq : ∀ t, 0 ≤ t → F t = (∫ u in Iio 0, lam (t - u) * J₀ u) + ∫ s in 0..t, lam (t - s) * (S s * F s)

/-- Everybody is protected for exactly the time `r`. -/
noncomputable def fixedTime (r a : ℝ) : ℝ := if a < r then 1 else 0

/-- The mean infectivity if everybody is infectious for exactly one unit of time, at the constant rate `R`. -/
noncomputable def oneUnit (R a : ℝ) : ℝ := if a < 1 then R else 0

/-- After the past `J₀`, in which there were infections only during the last time `r`, the infection with a fixed time `r` of
protection and basic reproduction number `R` goes through the same wave again and again, with period `p`. The largest
values of `S` and `F` are at least `q` times the smallest ones. -/
structure IsWave (r R p q : ℝ) (J₀ S F : ℝ → ℝ) : Prop where
  past : IsPast (fixedTime r) J₀
  past_eq_zero : ∀ u ≤ -r, J₀ u = 0
  course : IsCourseAfter (fixedTime r) (oneUnit R) J₀ S F
  S_pos : ∀ t, 0 ≤ t → 0 < S t
  S_lt_one : ∀ t, 0 ≤ t → S t < 1
  F_pos : ∀ t, 0 ≤ t → 0 < F t
  period_pos : 0 < p
  S_periodic : ∀ t, 0 ≤ t → S (t + p) = S t
  F_periodic : ∀ t, 0 ≤ t → F (t + p) = F t
  /-- The past belongs to the same wave: moved by whole periods to times from `0` on, the infections in it are those of the
  course. Before `-r` there are none, see `past_eq_zero`. -/
  past_fits : ∀ u ∈ Ioo (-r) 0, ∀ k : ℕ, 0 ≤ u + k * p → J₀ u = S (u + k * p) * F (u + k * p)
  S_swing : ∃ t₁ ≥ 0, ∃ t₂ ≥ 0, q * S t₂ ≤ S t₁
  F_swing : ∃ t₁ ≥ 0, ∃ t₂ ≥ 0, q * F t₂ ≤ F t₁
  /-- The course does not settle, neither at an equilibrium nor anywhere else. -/
  S_no_limit : ¬ ∃ s, Tendsto S atTop (𝓝 s)
  F_no_limit : ¬ ∃ f, Tendsto F atTop (𝓝 f)

/-- The start `y₀`, `z₀`, `F₀` that belongs to the past `J₀`: those still in the first stage, those still in
the second stage, and the force of infection that they exert. -/
noncomputable def Params.startOf (P : Params) (J₀ : ℝ → ℝ) : Start where
  y₀ := ∫ u in Iio 0, Real.exp (-P.c * -u) * J₀ u
  z₀ := ∫ u in Iio 0, (P.stillProtected (-u) - Real.exp (-P.c * -u)) * J₀ u
  F₀ t := ∫ u in Iio 0, P.lam (t - u) * J₀ u

/-! ## Protection with an arbitrary distribution -/

/-- The admissible distributions of the time of protection: the time is never negative, and its mean is finite and
positive. -/
structure IsDuration (μ : Measure ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ x
  integrable : Integrable (fun x => x) μ
  mean_pos : 0 < ∫ x, x ∂μ

/-- The probability of being still protected at time `a` after the infection. -/
noncomputable def protectedBy (μ : Measure ℝ) (a : ℝ) : ℝ := μ.real (Ioi a)

/-- The mean time of protection. -/
noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

/-- The variation of the time of protection: standard deviation divided by mean. It is only used if the variance is
finite. -/
noncomputable def variation (μ : Measure ℝ) : ℝ := √(∫ x, (x - mean μ) ^ 2 ∂μ) / mean μ

/-- The admissible infectivities if `Q` describes the protection, as in `Params.Valid`. Only the values at times
`0 ≤ a` matter. -/
structure IsInfectivity (Q lam : ℝ → ℝ) : Prop where
  measurable : Measurable lam
  nonneg : ∀ a, 0 ≤ a → 0 ≤ lam a
  /-- Infectivity is bounded and ends with the protection at the latest. -/
  le : ∃ C, ∀ a, 0 ≤ a → lam a ≤ C * Q a

/-- After the past `J₀` the infection goes through the same wave again and again, with period `p`, and the past is part of the
same wave. -/
structure IsPeriodicWave (Q lam : ℝ → ℝ) (p : ℝ) (J₀ S F : ℝ → ℝ) : Prop where
  past : IsPast Q J₀
  course : IsCourseAfter Q lam J₀ S F
  period_pos : 0 < p
  past_periodic : ∀ u < 0, J₀ (u - p) = J₀ u
  /-- The number of infections per unit of time in the last period before time `0` is the one of the wave. -/
  past_fits : ∀ u ∈ Ico (-p) 0, J₀ u = S (u + p) * F (u + p)
  S_periodic : ∀ t, 0 ≤ t → S (t + p) = S t
  F_periodic : ∀ t, 0 ≤ t → F (t + p) = F t
  S_pos : ∀ t, 0 ≤ t → 0 < S t
  S_lt_one : ∀ t, 0 ≤ t → S t < 1
  F_pos : ∀ t, 0 ≤ t → 0 < F t
  /-- The course does not settle, neither at an equilibrium nor anywhere else. -/
  S_no_limit : ¬ ∃ s, Tendsto S atTop (𝓝 s)
  F_no_limit : ¬ ∃ f, Tendsto F atTop (𝓝 f)

/-- With the time of protection distributed as `μ`, there are an admissible infectivity with basic reproduction number `R` and a
past after which there is a permanent wave of period `p`. -/
def HasWave (μ : Measure ℝ) (R p : ℝ) : Prop :=
  ∃ lam J₀ S F : ℝ → ℝ, IsInfectivity (protectedBy μ) lam ∧ ∫ a in Ioi 0, lam a = R ∧
    IsPeriodicWave (protectedBy μ) lam p J₀ S F


/-! ## Translation to the library -/

namespace Params

/-- The same data in the library. -/
def lib (P : Params) : SIRS.InfectionAge.Params := ⟨P.c, P.d, P.m, P.lam⟩

theorem valid_iff {P : Params} : P.Valid ↔ P.lib.Valid :=
  ⟨fun h => ⟨h.c_pos, h.d_pos, h.m_nonneg, h.lam_measurable, h.lam_nonneg, h.lam_le⟩,
    fun h => ⟨h.c_pos, h.d_pos, h.m_nonneg, h.lam_measurable, h.lam_nonneg, h.lam_le⟩⟩

end Params

namespace Start

/-- The same start in the library. -/
def lib (A : Start) : SIRS.InfectionAge.Start := ⟨A.y₀, A.z₀, A.F₀⟩

theorem valid_iff {A : Start} : A.Valid ↔ A.lib.Valid :=
  ⟨fun h => ⟨h.y₀_nonneg, h.z₀_nonneg, h.sum_le_one, h.F₀_measurable, h.F₀_nonneg, h.F₀_bounded, h.F₀_integrable,
      h.F₀_tendsto⟩,
    fun h => ⟨h.y₀_nonneg, h.z₀_nonneg, h.sum_le_one, h.F₀_measurable, h.F₀_nonneg, h.F₀_bounded, h.F₀_integrable,
      h.F₀_tendsto⟩⟩

end Start

theorem Params.isCourse_iff {P : Params} {A : Start} {y z F : ℝ → ℝ} :
    P.IsCourse A y z F ↔ SIRS.InfectionAge.IsCourse P.lib A.lib y z F :=
  ⟨fun h => ⟨h.y_continuous, h.z_continuous, h.F_measurable, h.F_bounded, h.y_eq, h.z_eq, h.F_eq⟩,
    fun h => ⟨h.y_continuous, h.z_continuous, h.F_measurable, h.F_bounded, h.y_eq, h.z_eq, h.F_eq⟩⟩

theorem Params.isEquilibrium_iff {P : Params} {y z F : ℝ} :
    P.IsEquilibrium y z F ↔ SIRS.InfectionAge.IsEquilibrium P.lib y z F :=
  ⟨fun h => ⟨h.y_eq, h.z_eq, h.F_eq⟩, fun h => ⟨h.y_eq, h.z_eq, h.F_eq⟩⟩

namespace Net

variable {ι : Type*}

/-- The same data in the library. -/
def lib (N : Net ι) : SIRS.InfectionNetwork.Net ι := ⟨N.c, N.d, N.m, N.lam⟩

theorem valid_iff {N : Net ι} : N.Valid ↔ N.lib.Valid :=
  forall_congr' fun _ => forall_congr' fun _ => Params.valid_iff

variable [Fintype ι]

theorem isCourse_iff {N : Net ι} {A : ι → Start} {y z F : ι → ℝ → ℝ} :
    N.IsCourse A y z F ↔ SIRS.InfectionNetwork.IsCourse N.lib (fun i => (A i).lib) y z F :=
  ⟨fun h => ⟨h.y_continuous, h.z_continuous, h.F_measurable, h.F_bounded, h.y_eq, h.z_eq, h.F_eq⟩,
    fun h => ⟨h.y_continuous, h.z_continuous, h.F_measurable, h.F_bounded, h.y_eq, h.z_eq, h.F_eq⟩⟩

theorem isEndemic_iff {N : Net ι} {y z F : ι → ℝ} :
    N.IsEndemic y z F ↔ SIRS.InfectionNetwork.IsEndemic N.lib y z F :=
  ⟨fun h => ⟨h.y_nonneg, h.z_nonneg, h.sum_le_one, h.y_eq, h.z_eq, h.F_eq, h.F_ne_zero⟩,
    fun h => ⟨h.y_nonneg, h.z_nonneg, h.sum_le_one, h.y_eq, h.z_eq, h.F_eq, h.F_ne_zero⟩⟩

end Net

theorem isResponse_iff {g : ℝ → ℝ} {r : ℝ} : IsResponse g r ↔ SIRS.InfectionResponse.IsResponse g r :=
  ⟨fun h => ⟨h.zero, h.mono, h.per_person, h.slope_pos, h.slope⟩,
    fun h => ⟨h.zero, h.mono, h.per_person, h.slope_pos, h.slope⟩⟩

namespace CautiousNet

variable {ι : Type*}

/-- The same data in the library. -/
def lib (N : CautiousNet ι) : SIRS.InfectionResponse.Net ι := ⟨N.net.lib, N.g, N.r⟩

theorem valid_iff {N : CautiousNet ι} : N.Valid ↔ N.lib.Valid :=
  ⟨fun h => ⟨Net.valid_iff.1 h.net, fun i => isResponse_iff.1 (h.response i)⟩,
    fun h => ⟨Net.valid_iff.2 h.net, fun i => isResponse_iff.2 (h.response i)⟩⟩

variable [Fintype ι]

theorem isCourse_iff {N : CautiousNet ι} {A : ι → Start} {y z F : ι → ℝ → ℝ} :
    N.IsCourse A y z F ↔ SIRS.InfectionResponse.IsCourse N.lib (fun i => (A i).lib) y z F :=
  ⟨fun h => ⟨h.y_continuous, h.z_continuous, h.F_measurable, h.F_nonneg, h.F_bounded, h.y_eq, h.z_eq, h.F_eq⟩,
    fun h => ⟨h.y_continuous, h.z_continuous, h.F_measurable, h.F_nonneg, h.F_bounded, h.y_eq, h.z_eq, h.F_eq⟩⟩

theorem isEndemic_iff {N : CautiousNet ι} {y z F : ι → ℝ} :
    N.IsEndemic y z F ↔ SIRS.InfectionResponse.IsEndemic N.lib y z F :=
  ⟨fun h => ⟨h.y_nonneg, h.z_nonneg, h.sum_le_one, h.F_nonneg, h.y_eq, h.z_eq, h.F_eq, h.F_ne_zero⟩,
    fun h => ⟨h.y_nonneg, h.z_nonneg, h.sum_le_one, h.F_nonneg, h.y_eq, h.z_eq, h.F_eq, h.F_ne_zero⟩⟩

end CautiousNet

theorem isPast_iff {Q J₀ : ℝ → ℝ} : IsPast Q J₀ ↔ SIRS.FixedProtection.IsPast Q J₀ :=
  ⟨fun h => ⟨h.measurable, h.nonneg, h.bounded, h.protected_le_one⟩,
    fun h => ⟨h.measurable, h.nonneg, h.bounded, h.protected_le_one⟩⟩

theorem isCourseAfter_iff {Q lam J₀ S F : ℝ → ℝ} :
    IsCourseAfter Q lam J₀ S F ↔ SIRS.FixedProtection.IsCourse Q lam J₀ S F :=
  ⟨fun h => ⟨h.S_continuous, h.F_measurable, h.F_bounded, h.S_eq, h.F_eq⟩,
    fun h => ⟨h.S_continuous, h.F_measurable, h.F_bounded, h.S_eq, h.F_eq⟩⟩

theorem isWave_iff {r R p q : ℝ} {J₀ S F : ℝ → ℝ} :
    IsWave r R p q J₀ S F ↔ SIRS.FixedProtection.IsWave r R p q J₀ S F :=
  ⟨fun h => ⟨isPast_iff.1 h.past, h.past_eq_zero, isCourseAfter_iff.1 h.course, h.S_pos, h.S_lt_one, h.F_pos, h.period_pos,
      h.S_periodic, h.F_periodic, h.past_fits, h.S_swing, h.F_swing, h.S_no_limit, h.F_no_limit⟩,
    fun h => ⟨isPast_iff.2 h.past, h.past_eq_zero, isCourseAfter_iff.2 h.course, h.S_pos, h.S_lt_one, h.F_pos, h.period_pos,
      h.S_periodic, h.F_periodic, h.past_fits, h.S_swing, h.F_swing, h.S_no_limit, h.F_no_limit⟩⟩

theorem isDuration_iff {μ : Measure ℝ} : IsDuration μ ↔ SIRS.ProtectionSpread.IsDuration μ :=
  ⟨fun h => ⟨h.isProbabilityMeasure, h.nonneg, h.integrable, h.mean_pos⟩,
    fun h => ⟨h.isProbabilityMeasure, h.nonneg, h.integrable, h.mean_pos⟩⟩

theorem isInfectivity_iff {Q lam : ℝ → ℝ} : IsInfectivity Q lam ↔ SIRS.ProtectionSpread.IsInfectivity Q lam :=
  ⟨fun h => ⟨h.measurable, h.nonneg, h.le⟩, fun h => ⟨h.measurable, h.nonneg, h.le⟩⟩

theorem hasWave_iff {μ : Measure ℝ} {R p : ℝ} : HasWave μ R p ↔ SIRS.ProtectionSpread.HasWave μ R p := by
  constructor
  · rintro ⟨lam, J₀, S, F, h₁, h₂, h₃⟩
    exact ⟨lam, J₀, S, F, isInfectivity_iff.1 h₁, h₂, isPast_iff.1 h₃.past, isCourseAfter_iff.1 h₃.course,
      h₃.period_pos, h₃.past_periodic, h₃.past_fits, h₃.S_periodic, h₃.F_periodic, h₃.S_pos, h₃.S_lt_one, h₃.F_pos,
      h₃.S_no_limit, h₃.F_no_limit⟩
  · rintro ⟨lam, J₀, S, F, h₁, h₂, h₃⟩
    exact ⟨lam, J₀, S, F, isInfectivity_iff.2 h₁, h₂, isPast_iff.2 h₃.past, isCourseAfter_iff.2 h₃.course,
      h₃.period_pos, h₃.past_periodic, h₃.past_fits, h₃.S_periodic, h₃.F_periodic, h₃.S_pos, h₃.S_lt_one, h₃.F_pos,
      h₃.S_no_limit, h₃.F_no_limit⟩

namespace DelayParams

/-- The same data in the library. -/
def lib (P : DelayParams) : SIRS.InfectionDelay.Params := ⟨P.B, P.μ, P.β, P.α, P.γ, P.δ, P.h⟩

theorem valid_iff {P : DelayParams} : P.Valid ↔ P.lib.Valid :=
  ⟨fun h => ⟨h.B_pos, h.μ_pos, h.β_pos, h.α_pos, h.γ_pos, h.δ_nonneg, h.h_pos⟩,
    fun h => ⟨h.B_pos, h.μ_pos, h.β_pos, h.α_pos, h.γ_pos, h.δ_nonneg, h.h_pos⟩⟩

end DelayParams

/-- The same start in the library. -/
def DelayStart.lib (A : DelayStart) : SIRS.InfectionDelay.Start := ⟨A.S₀, A.I₀, A.R₀⟩

namespace DelayParams

theorem isStart_iff {P : DelayParams} {A : DelayStart} : P.IsStart A ↔ A.lib.Admissible P.lib :=
  ⟨fun h => ⟨h.S_nonneg, h.I_continuous, h.I_nonneg, h.R_nonneg⟩,
    fun h => ⟨h.S_nonneg, h.I_continuous, h.I_nonneg, h.R_nonneg⟩⟩

theorem isCourse_iff {P : DelayParams} {A : DelayStart} {S I R : ℝ → ℝ} :
    P.IsCourse A S I R ↔ SIRS.InfectionDelay.IsCourse P.lib A.lib S I R :=
  ⟨fun h => ⟨h.S_start, h.I_start, h.R_start, h.S_deriv, h.I_deriv, h.R_deriv⟩,
    fun h => ⟨h.S_start, h.I_start, h.R_start, h.S_deriv, h.I_deriv, h.R_deriv⟩⟩

theorem isEndemic_iff {P : DelayParams} {S₁ I₁ R₁ : ℝ} :
    P.IsEndemic S₁ I₁ R₁ ↔ SIRS.InfectionDelay.IsEndemic P.lib S₁ I₁ R₁ :=
  ⟨fun h => ⟨h.S_pos, h.I_pos, h.R_pos, h.S_eq, h.I_eq, h.R_eq⟩,
    fun h => ⟨h.S_pos, h.I_pos, h.R_pos, h.S_eq, h.I_eq, h.R_eq⟩⟩

theorem constants_iff {P : DelayParams} {I₁ C₁ C₂ : ℝ} :
    P.Constants I₁ C₁ C₂ ↔ SIRS.InfectionDelay.Constants P.lib I₁ C₁ C₂ :=
  ⟨fun h => ⟨h.C₁_pos, h.C₂_pos, h.C₁_le, h.C₂_le⟩, fun h => ⟨h.C₁_pos, h.C₂_pos, h.C₁_le, h.C₂_le⟩⟩

theorem globallyStable_of {P : DelayParams} {S₁ I₁ R₁ : ℝ}
    (h : SIRS.InfectionDelay.GloballyAsymptoticallyStable P.lib S₁ I₁ R₁) : P.GloballyStable S₁ I₁ R₁ where
  stays_near η hη := by
    obtain ⟨ζ, hζ, h'⟩ := h.stays_near η hη
    exact ⟨ζ, hζ, fun A hA h₁ h₂ h₃ S I R hc => h' A.lib (isStart_iff.1 hA) h₁ h₂ h₃ S I R (isCourse_iff.1 hc)⟩
  tends A hA hI S I R hc := h.tends A.lib (isStart_iff.1 hA) hI S I R (isCourse_iff.1 hc)

end DelayParams

/-- The basic reproduction number without births and deaths: the number of people that one person infects if everybody else is
susceptible. -/
noncomputable def basicNumber (lam : ℝ → ℝ) : ℝ := ∫ a in Ioi 0, lam a

/-- The past contains infection: the force of infection that those infected before time `0` exert is not zero at almost every
later time. If it is, there are no infections from time `0` on. -/
def PastInfected (lam J₀ : ℝ → ℝ) : Prop := ¬ ∀ᵐ t ∂volume.restrict (Ioi 0), ∫ u in Iio 0, lam (t - u) * J₀ u = 0

/-! ## Mixed protection, lifelong protection and deaths from the disease -/

/-- What can happen after an infection. The infectious stage ends with rate `c`. After it, protection of type `i` follows with
probability `w i` and ends with rate `γ i`; with the remaining probability there is no protection after this stage. This is
drawn anew at every infection, there are no fixed groups of people. `m` is the rate of births and of natural deaths.

`γ i = 0` means protected for life. Deaths from the disease are such a type, too: `w i` is the probability to die of it at the end
of the infectious stage. The dead are missing until births have replaced them, which happens with rate `m`. -/
structure MixedParams (n : ℕ) where
  c : ℝ
  m : ℝ
  w : Fin n → ℝ
  γ : Fin n → ℝ

namespace MixedParams

variable {n : ℕ}

/-- The assumptions on the data. -/
structure Valid (P : MixedParams n) : Prop where
  c_pos : 0 < P.c
  m_nonneg : 0 ≤ P.m
  w_nonneg : ∀ i, 0 ≤ P.w i
  w_sum : ∑ i, P.w i ≤ 1
  γ_nonneg : ∀ i, 0 ≤ P.γ i
  /-- Without births nobody is protected for life, and nobody dies of the disease. -/
  ends : ∀ i, 0 < P.γ i + P.m

/-- The share of those infected time `a` ago who have protection of type `i` after the infectious stage, or who are missing after
death from the disease, if this type follows every infection. -/
noncomputable def laterProtected (P : MixedParams n) (i : Fin n) (a : ℝ) : ℝ :=
  Real.exp (-P.m * a) * ∫ s in 0..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.γ i * (a - s))

/-- The share of those infected time `a` ago who are not susceptible and not replaced by a susceptible newborn: the infectious
stage still lasts, or protection of some type has followed and still lasts. -/
noncomputable def stillProtected (P : MixedParams n) (a : ℝ) : ℝ :=
  Real.exp (-P.m * a) * Real.exp (-P.c * a) + ∑ i, P.w i * P.laterProtected i a

/-- The mean time of protection from the infection on. `c / (c + m) * w i` is the share of all infections that lead to
type `i`. -/
noncomputable def duration (P : MixedParams n) : ℝ :=
  1 / (P.c + P.m) + ∑ i, P.c / (P.c + P.m) * P.w i * (1 / (P.γ i + P.m))

/-- An example, with time in weeks: the infectious stage has mean one week, people live for 3900 weeks on average. After the
infection a third is protected for life, the others for one year on average. -/
noncomputable def example₁ : MixedParams 2 := ⟨1, 1 / 3900, ![1 / 3, 2 / 3], ![0, 1 / 52]⟩

end MixedParams

/-! ### Mixed protection -/

namespace MixedParams

variable {n : ℕ}

/-- The same data for the library. -/
def lib (P : MixedParams n) : SIRS.MixedProtection.Params n := ⟨P.c, P.m, P.w, P.γ⟩

theorem valid_iff {P : MixedParams n} : P.Valid ↔ P.lib.Valid :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

theorem stillProtected_lib (P : MixedParams n) : P.stillProtected = P.lib.stillProtected := by
  funext a
  rw [SIRS.MixedProtection.Params.stillProtected]
  simp only [stillProtected, laterProtected, SIRS.MixedProtection.Params.groupProtected, lib]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
  have e : ∀ i, Real.exp (-P.m * a) * (P.w i * ∫ s in 0..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.γ i * (a - s))) =
      P.w i * (Real.exp (-P.m * a) * ∫ s in 0..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.γ i * (a - s))) :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i]
  ring

end MixedParams

/-! ## Protection that is lost in two steps -/

/-- In a closed population, `y` is fully protected as before, but in the second stage, `z`, people are only partially
protected: they are infected at `σ` times the rate of the others, and every infection leads back to the first stage.
So there are `(1 - y - z + σ * z) * F` infections per unit of time. -/
structure Params.IsPartialCourse (P : Params) (σ : ℝ) (A : Start) (y z F : ℝ → ℝ) : Prop where
  y_continuous : ContinuousOn y (Ici 0)
  z_continuous : ContinuousOn z (Ici 0)
  F_measurable : Measurable F
  F_bounded : ∀ T, ∃ C, ∀ t ∈ Icc 0 T, |F t| ≤ C
  /-- `y' = (1 - y - z + σ * z) * F - c * y` -/
  y_eq : ∀ t, 0 ≤ t → y t = A.y₀ + ∫ s in 0..t, ((1 - y s - z s + σ * z s) * F s - P.c * y s)
  /-- `z' = c * y - d * z - σ * F * z` -/
  z_eq : ∀ t, 0 ≤ t → z t = A.z₀ + ∫ s in 0..t, (P.c * y s - P.d * z s - σ * F s * z s)
  F_eq : ∀ t, 0 ≤ t → F t = A.F₀ t + ∫ s in 0..t, P.lam (t - s) * ((1 - y s - z s + σ * z s) * F s)

/-! Translation: in the library `p` is the partially and `z` the fully protected fraction. -/

/-- The data of the library. -/
def Params.partialLib (P : Params) (σ : ℝ) : SIRS.PartialProtection.Params := ⟨P.c, P.d, σ, P.lam⟩

/-- The start of the library. -/
def Start.partialLib (A : Start) : SIRS.PartialProtection.Start := ⟨A.z₀, A.y₀, A.F₀⟩

theorem Params.isPartialCourse_iff {P : Params} {σ : ℝ} {A : Start} {y z F : ℝ → ℝ} :
    P.IsPartialCourse σ A y z F ↔ SIRS.PartialProtection.IsCourse (P.partialLib σ) A.partialLib z y F := by
  have e : ∀ y z : ℝ, (P.partialLib σ).susceptibility z y = 1 - y - z + σ * z := fun y z => by
    change 1 - z - y + σ * z = _; ring
  refine ⟨fun h => ⟨h.z_continuous, h.y_continuous, h.F_measurable, h.F_bounded, h.z_eq, ?_, ?_⟩,
    fun h => ⟨h.z_continuous, h.p_continuous, h.F_measurable, h.F_bounded, ?_, h.p_eq, ?_⟩⟩
  · simp only [e]; exact h.y_eq
  · simp only [e]; exact h.F_eq
  · have := h.z_eq; simp only [e] at this; exact this
  · have := h.F_eq; simp only [e] at this; exact this

/-- The sum over all infections before time `t`, those of the past `J₀` and those of the course. Each counts with the share `q a` of
those to whom something applies time `a` after the infection. -/
noncomputable def sumOver (q J₀ S F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ u in Iio 0, q (t - u) * J₀ u) + ∫ s in 0..t, q (t - s) * (S s * F s)

/-! ## The statements for one population -/

/-- **Every start has exactly one course**, for all times `0 ≤ t`. In it the three fractions and the force of infection are
never negative. `R0` may have any value. -/
theorem exactly_one_course (P : Params) (valid : P.Valid) (A : Start) (start : A.Valid) :
    ∃ y z F : ℝ → ℝ, P.IsCourse A y z F ∧
      (∀ t, 0 ≤ t → 0 ≤ y t ∧ 0 ≤ z t ∧ 0 ≤ 1 - y t - z t ∧ 0 ≤ F t) ∧
      ∀ y' z' F' : ℝ → ℝ, P.IsCourse A y' z' F' →
        EqOn y' y (Ici 0) ∧ EqOn z' z (Ici 0) ∧ EqOn F' F (Ici 0) := by
  simp only [Params.isCourse_iff]
  exact SIRS.InfectionAge.exactlyOneCourse P.lib (Params.valid_iff.1 valid) A.lib (Start.valid_iff.1 start)

/-- **Exactly one equilibrium with infection.** For `1 < R0` it is `endemicY`, `endemicZ`, `endemicF`, all three are
positive, and the susceptible fraction is `1 / R0`. -/
theorem exactly_one_level (P : Params) (valid : P.Valid) (above : 1 < P.R0) :
    P.IsEquilibrium P.endemicY P.endemicZ P.endemicF ∧ 0 < P.endemicY ∧ 0 < P.endemicZ ∧ 0 < P.endemicF ∧
      1 - P.endemicY - P.endemicZ = 1 / P.R0 ∧
      ∀ y z F : ℝ, P.IsEquilibrium y z F → F ≠ 0 → y = P.endemicY ∧ z = P.endemicZ ∧ F = P.endemicF := by
  simp only [Params.isEquilibrium_iff]
  exact SIRS.InfectionAge.endemicLevel P.lib (Params.valid_iff.1 valid) above

/-- **The infection always settles.** Let `1 < R0`. Whatever the course of infectivity, every course whose start contains
infection tends to the equilibrium with infection. There is no condition on the rates `c`, `d`, `m` besides `Valid`. -/
theorem always_settles (P : Params) (valid : P.Valid) (above : 1 < P.R0) (A : Start) (start : A.Valid)
    (infected : A.Infected) (y z F : ℝ → ℝ) (course : P.IsCourse A y z F) :
    Tendsto y atTop (𝓝 P.endemicY) ∧ Tendsto z atTop (𝓝 P.endemicZ) ∧
      Tendsto (fun t => 1 - y t - z t) atTop (𝓝 (1 / P.R0)) ∧ Tendsto F atTop (𝓝 P.endemicF) := by
  exact SIRS.InfectionAge.settling P.lib (Params.valid_iff.1 valid) above A.lib (Start.valid_iff.1 start) infected y z F
    (Params.isCourse_iff.1 course)

/-! ## The statements for networks -/

/-- **Every start has exactly one course** in a network, and in it no fraction and no force of infection is negative. The
network need not be irreducible, and `R0` may have any value. -/
theorem network_exactly_one_course (n : ℕ) (N : Net (Fin n)) (valid : N.Valid) (A : Fin n → Start)
    (start : ∀ i, (A i).Valid) :
    ∃ y z F : Fin n → ℝ → ℝ, N.IsCourse A y z F ∧
      (∀ i t, 0 ≤ t → 0 ≤ y i t ∧ 0 ≤ z i t ∧ 0 ≤ 1 - y i t - z i t ∧ 0 ≤ F i t) ∧
      ∀ y' z' F' : Fin n → ℝ → ℝ, N.IsCourse A y' z' F' →
        ∀ i, EqOn (y' i) (y i) (Ici 0) ∧ EqOn (z' i) (z i) (Ici 0) ∧ EqOn (F' i) (F i) (Ici 0) := by
  simp only [Net.isCourse_iff]
  exact SIRS.InfectionNetwork.exactlyOneCourse n N.lib (Net.valid_iff.1 valid) _ fun i => Start.valid_iff.1 (start i)

/-- **Exactly one equilibrium with infection** in a network. If the network is irreducible, that is, if the infection can
get from every city to every city, perhaps through others, and `1 < R0`, there is exactly one, and there the infection, the
immune and the susceptible are present in every city. -/
theorem network_exactly_one_level (n : ℕ) (N : Net (Fin n)) (valid : N.Valid) (irreducible : N.nextGen.IsIrreducible)
    (above : 1 < N.R0) :
    ∃ y z F : Fin n → ℝ, N.IsEndemic y z F ∧ (∀ i, 0 < y i ∧ 0 < z i ∧ 0 < 1 - y i - z i ∧ 0 < F i) ∧
      ∀ y' z' F' : Fin n → ℝ, N.IsEndemic y' z' F' → y' = y ∧ z' = z ∧ F' = F := by
  simp only [Net.isEndemic_iff]
  exact SIRS.InfectionNetwork.endemicLevel n N.lib (Net.valid_iff.1 valid) irreducible above

/-- **The infection always settles, in every city.** Let the network be irreducible and `1 < R0`. Whatever the courses of
infectivity, every course whose start contains infection that reaches at least one city tends to the equilibrium with
infection in every city. By `network_exactly_one_level` there is exactly one such equilibrium `y₁`, `z₁`, `F₁`. There is no
condition on the rates besides `Valid`, and they may differ from city to city. -/
theorem network_always_settles (n : ℕ) (N : Net (Fin n)) (valid : N.Valid) (irreducible : N.nextGen.IsIrreducible)
    (above : 1 < N.R0) (y₁ z₁ F₁ : Fin n → ℝ) (level : N.IsEndemic y₁ z₁ F₁) (A : Fin n → Start)
    (start : ∀ i, (A i).Valid) (infected : ∃ i, (A i).Infected) (y z F : Fin n → ℝ → ℝ) (course : N.IsCourse A y z F)
    (i : Fin n) :
    Tendsto (y i) atTop (𝓝 (y₁ i)) ∧ Tendsto (z i) atTop (𝓝 (z₁ i)) ∧ Tendsto (F i) atTop (𝓝 (F₁ i)) := by
  exact SIRS.InfectionNetwork.settling n N.lib (Net.valid_iff.1 valid) irreducible above y₁ z₁ F₁
    (Net.isEndemic_iff.1 level) _ (fun i => Start.valid_iff.1 (start i)) infected y z F (Net.isCourse_iff.1 course) i

/-! ## The statements for caution at high case numbers -/

/-- **Every start has exactly one course**, also with caution, and in it nothing is negative. The network need not be
irreducible, and `R0` may have any value. -/
theorem caution_exactly_one_course (n : ℕ) (N : CautiousNet (Fin n)) (valid : N.Valid) (A : Fin n → Start)
    (start : ∀ i, (A i).Valid) :
    ∃ y z F : Fin n → ℝ → ℝ, N.IsCourse A y z F ∧
      (∀ i t, 0 ≤ t → 0 ≤ y i t ∧ 0 ≤ z i t ∧ 0 ≤ 1 - y i t - z i t ∧ 0 ≤ F i t) ∧
      ∀ y' z' F' : Fin n → ℝ → ℝ, N.IsCourse A y' z' F' →
        ∀ i, EqOn (y' i) (y i) (Ici 0) ∧ EqOn (z' i) (z i) (Ici 0) ∧ EqOn (F' i) (F i) (Ici 0) := by
  simp only [CautiousNet.isCourse_iff]
  exact SIRS.InfectionResponse.exactlyOneCourse n N.lib (CautiousNet.valid_iff.1 valid) _
    fun i => Start.valid_iff.1 (start i)

/-- **Exactly one equilibrium with infection**, also with caution, for an irreducible network with `1 < R0`. The infection, the
immune and the susceptible are present there in every city. -/
theorem caution_exactly_one_level (n : ℕ) (N : CautiousNet (Fin n)) (valid : N.Valid)
    (irreducible : N.net.nextGen.IsIrreducible) (above : 1 < N.R0) :
    ∃ y z F : Fin n → ℝ, N.IsEndemic y z F ∧ (∀ i, 0 < y i ∧ 0 < z i ∧ 0 < 1 - y i - z i ∧ 0 < F i) ∧
      ∀ y' z' F' : Fin n → ℝ, N.IsEndemic y' z' F' → y' = y ∧ z' = z ∧ F' = F := by
  simp only [CautiousNet.isEndemic_iff]
  exact SIRS.InfectionResponse.endemicLevel n N.lib (CautiousNet.valid_iff.1 valid) irreducible above

/-- **The infection still settles, in every city, if people become more careful at high case numbers**, whatever the courses of
infectivity and the responses. Let the network be irreducible and `1 < R0`. Every course whose start contains infection that
reaches at least one city tends to the equilibrium with infection. By `caution_exactly_one_level` there is exactly one.

The response follows the present force of infection without delay, and it never makes more infectious people infect fewer.
Nothing is said about other kinds of caution. The protection is that of the ordinary SIRS model. -/
theorem caution_always_settles (n : ℕ) (N : CautiousNet (Fin n)) (valid : N.Valid)
    (irreducible : N.net.nextGen.IsIrreducible) (above : 1 < N.R0) (y₁ z₁ F₁ : Fin n → ℝ) (level : N.IsEndemic y₁ z₁ F₁)
    (A : Fin n → Start) (start : ∀ i, (A i).Valid) (infected : ∃ i, (A i).Infected) (y z F : Fin n → ℝ → ℝ)
    (course : N.IsCourse A y z F) (i : Fin n) :
    Tendsto (y i) atTop (𝓝 (y₁ i)) ∧ Tendsto (z i) atTop (𝓝 (z₁ i)) ∧ Tendsto (F i) atTop (𝓝 (F₁ i)) := by
  exact SIRS.InfectionResponse.settling n N.lib (CautiousNet.valid_iff.1 valid) irreducible above y₁ z₁ F₁
    (CautiousNet.isEndemic_iff.1 level) _ (fun i => Start.valid_iff.1 (start i)) infected y z F
    (CautiousNet.isCourse_iff.1 course) i

/-- **One population.** `P.R0` is the basic reproduction number without the response, `r * P.R0` the one while there are few
infections. If the latter is above `1`, the equation `F₁ = P.R0 * g F₁ / (1 + P.duration * g F₁)` has exactly one positive
solution. In every course that starts with infection the force of infection tends to `F₁`, and the susceptible fraction to
`1 / (1 + P.duration * g F₁)`. -/
theorem caution_one_population (P : Params) (valid : P.Valid) (g : ℝ → ℝ) (r : ℝ) (response : IsResponse g r)
    (above : 1 < r * P.R0) :
    ∃ F₁ > 0, F₁ = P.R0 * g F₁ / (1 + P.duration * g F₁) ∧
      (∀ F' > 0, F' = P.R0 * g F' / (1 + P.duration * g F') → F' = F₁) ∧
      ∀ A : Start, A.Valid → A.Infected → ∀ y z F : ℝ → ℝ,
        (P.cautious g r).IsCourse (fun _ => A) (fun _ => y) (fun _ => z) (fun _ => F) →
          Tendsto F atTop (𝓝 F₁) ∧ Tendsto (fun t => 1 - y t - z t) atTop (𝓝 (1 / (1 + P.duration * g F₁))) := by
  obtain ⟨F₁, h₁, h₂, h₃, h₄⟩ :=
    SIRS.InfectionResponse.onePopulation P.lib (Params.valid_iff.1 valid) g r (isResponse_iff.1 response) above
  exact ⟨F₁, h₁, h₂, h₃, fun A hA hI y z F h =>
    h₄ A.lib (Start.valid_iff.1 hA) hI y z F (CautiousNet.isCourse_iff.1 h)⟩

/-- **Examples of responses**, all with slope `1`: no caution, a highest possible rate `b`, and two kinds of gradual saturation. -/
theorem caution_examples :
    IsResponse (fun x => x) 1 ∧ ∀ b > 0, IsResponse (fun x => min x b) 1 ∧ IsResponse (fun x => x / (1 + b * x)) 1 ∧
      IsResponse (fun x => (1 - Real.exp (-b * x)) / b) 1 := by
  simp only [isResponse_iff]
  exact SIRS.InfectionResponse.exampleResponses

/-! ## The statements for a fixed delay and saturation -/

/-- **Every start has exactly one course.** In it nothing is negative, and the size of the population tends to `B / μ`. -/
theorem delay_exactly_one_course (P : DelayParams) (valid : P.Valid) (δ_pos : 0 < P.δ) (A : DelayStart)
    (start : P.IsStart A) :
    ∃ S I R : ℝ → ℝ, P.IsCourse A S I R ∧ (∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ R t) ∧
      Tendsto (fun t => S t + I t + R t) atTop (𝓝 (P.B / P.μ)) ∧
      ∀ S' I' R' : ℝ → ℝ, P.IsCourse A S' I' R' →
        EqOn S' S (Ici 0) ∧ EqOn I' I (Ici (-P.h)) ∧ EqOn R' R (Ici 0) := by
  simp only [DelayParams.isCourse_iff]
  exact SIRS.InfectionDelay.exactlyOneCourseAnySize P.lib (DelayParams.valid_iff.1 valid) δ_pos A.lib
    (DelayParams.isStart_iff.1 start)

/-- **Exactly one equilibrium with infection**, if `1 < R0`, with explicit values. -/
theorem delay_exactly_one_level (P : DelayParams) (valid : P.Valid) (above : 1 < P.R0) (S₁ I₁ R₁ : ℝ) :
    P.IsEndemic S₁ I₁ R₁ ↔
      I₁ = (P.B / P.μ - (P.μ + P.γ) / P.β) / (1 + P.α * (P.μ + P.γ) / P.β + P.γ / (P.μ + P.δ)) ∧
        S₁ = (P.μ + P.γ) / P.β * (1 + P.α * I₁) ∧ R₁ = P.γ / (P.μ + P.δ) * I₁ := by
  rw [DelayParams.isEndemic_iff]
  exact SIRS.InfectionDelay.endemicLevel P.lib (DelayParams.valid_iff.1 valid) above S₁ I₁ R₁

/-- **The equilibrium with infection is globally asymptotically stable**, if `1 < R0` and `0 < δ`, whatever the delay, the
other rates and the size of the population at the start. -/
theorem delay_globally_stable (P : DelayParams) (valid : P.Valid) (δ_pos : 0 < P.δ) (above : 1 < P.R0) (S₁ I₁ R₁ : ℝ)
    (level : P.IsEndemic S₁ I₁ R₁) : P.GloballyStable S₁ I₁ R₁ := by
  exact DelayParams.globallyStable_of (SIRS.InfectionDelay.stableAnySize P.lib (DelayParams.valid_iff.1 valid) δ_pos above
    S₁ I₁ R₁ (DelayParams.isEndemic_iff.1 level))

/-- **The case in which the conditions (6.2) and (6.3) of the paper both fail**, which the paper leaves open for this system.
It is contained in `delay_globally_stable` and is stated to show the relation to the paper. Here `0 < δ` need not be assumed,
it follows. Nothing is said about distributed delays or other functions `G`. -/
theorem delay_both_conditions_fail (P : DelayParams) (valid : P.Valid) (above : 1 < P.R0) (S₁ I₁ R₁ : ℝ)
    (level : P.IsEndemic S₁ I₁ R₁) (not_fast : ¬ P.FastLoss) (C₁ C₂ : ℝ) (constants : P.Constants I₁ C₁ C₂)
    (not_slow : ¬ P.SlowLoss C₁ C₂) : P.GloballyStable S₁ I₁ R₁ := by
  exact DelayParams.globallyStable_of (SIRS.InfectionDelay.bothFailAnySize P.lib (DelayParams.valid_iff.1 valid) above
    S₁ I₁ R₁ (DelayParams.isEndemic_iff.1 level) not_fast C₁ C₂ (DelayParams.constants_iff.1 constants) not_slow)

/-- **This case occurs**: there are admissible data with `1 < R0` for which (6.2) fails, constants as in (6.3) exist, and (6.3)
fails for every choice of them. -/
theorem delay_both_fail_example :
    ∃ P : DelayParams, P.Valid ∧ 1 < P.R0 ∧ ¬ P.FastLoss ∧ ∃ S₁ I₁ R₁ : ℝ, P.IsEndemic S₁ I₁ R₁ ∧
      (∃ C₁ C₂ : ℝ, P.Constants I₁ C₁ C₂) ∧ ∀ C₁ C₂ : ℝ, P.Constants I₁ C₁ C₂ → ¬ P.SlowLoss C₁ C₂ := by
  obtain ⟨P, hP, hR, hF, ⟨S₁, I₁, R₁, hE, ⟨C₁, C₂, hC⟩, hS⟩, -⟩ := SIRS.InfectionDelay.bothFailExample
  let P' : DelayParams := ⟨P.B, P.μ, P.β, P.α, P.γ, P.δ, P.h⟩
  exact ⟨P', DelayParams.valid_iff.2 hP, hR, hF, S₁, I₁, R₁, DelayParams.isEndemic_iff.2 hE,
    ⟨C₁, C₂, DelayParams.constants_iff.2 hC⟩, fun C₁ C₂ h => hS C₁ C₂ (DelayParams.constants_iff.1 h)⟩

/-! ## The statements for protection of fixed length -/

/-- **Permanent waves.** If protection lasts for exactly the time `r`, there are waves that never end. For every `n ≥ 1` and every
`q` there are a time `r > 2 * n - 1` of protection, an `R > 1` and a wave with swing at least `q` that has the period
`(r + 1) / n`. It is not stated that this is the smallest period, that the wave is stable, or that other pasts lead to it. -/
theorem waves_exist (n : ℕ) (one_le : 1 ≤ n) (q : ℝ) :
    ∃ r > 2 * (n : ℝ) - 1, ∃ R > 1, ∃ J₀ S F : ℝ → ℝ, IsWave r R ((r + 1) / n) q J₀ S F := by
  simp only [isWave_iff]
  exact SIRS.FixedProtection.wavesExist n one_le q

/-- **A wave in numbers**, all in units of the infectious period: protection lasts between 2.2 and 2.4 times as long as it, `R0` is
between 3.2 and 3.6, and the largest values of `S` and `F` are at least 1.5 times the smallest ones. -/
theorem wave_in_numbers :
    ∃ r ∈ Icc (2.2 : ℝ) 2.4, ∃ R ∈ Icc (3.2 : ℝ) 3.6, ∃ J₀ S F : ℝ → ℝ, IsWave r R (r + 1) 1.5 J₀ S F := by
  simp only [isWave_iff]
  exact SIRS.FixedProtection.waveInNumbers

/-- **The past determines the course**, for all bounded measurable `Q` and `lam`. So a wave is the only course with its past. -/
theorem past_determines_course (Q lam : ℝ → ℝ) (Q_measurable : Measurable Q) (lam_measurable : Measurable lam)
    (Q_bounded : ∃ C, ∀ a, 0 ≤ a → |Q a| ≤ C) (lam_bounded : ∃ C, ∀ a, 0 ≤ a → |lam a| ≤ C) (J₀ S F S' F' : ℝ → ℝ)
    (course : IsCourseAfter Q lam J₀ S F) (course' : IsCourseAfter Q lam J₀ S' F') :
    EqOn S' S (Ici 0) ∧ EqOn F' F (Ici 0) := by
  exact SIRS.FixedProtection.uniqueCourse Q lam Q_measurable lam_measurable Q_bounded lam_bounded J₀ S F S' F'
    (isCourseAfter_iff.1 course) (isCourseAfter_iff.1 course')

/-- **Both parts are about the same model.** Without births and deaths, every admissible past gives an admissible start of the
model with two stages, and every course there satisfies the equations with the protection `P.stillProtected`. Not every start
of the model with two stages comes from a past. -/
theorem ordinary_case (P : Params) (valid : P.Valid) (closed : P.m = 0) (J₀ : ℝ → ℝ) (past : IsPast P.stillProtected J₀) :
    (P.startOf J₀).Valid ∧ ∀ y z F : ℝ → ℝ, P.IsCourse (P.startOf J₀) y z F →
      IsCourseAfter P.stillProtected P.lam J₀ (fun t => 1 - y t - z t) F := by
  obtain ⟨h₁, h₂⟩ := SIRS.FixedProtection.ordinaryCase P.lib (Params.valid_iff.1 valid) closed J₀ (isPast_iff.1 past)
  exact ⟨Start.valid_iff.2 h₁, fun y z F h => isCourseAfter_iff.2 (h₂ y z F (Params.isCourse_iff.1 h))⟩

/-- **The kind of protection makes the difference.** Take any wave, and replace the fixed time `r` of protection by the protection
of the ordinary SIRS model with the same mean `r`, two stages of mean `r / 2`. Keep `R0`, the mean infectivity at every time
since the infection, and the number `J₀ u` of infections at every earlier time `u`. Then the past is still admissible, there
is a course, and every course tends to the equilibrium with infection.

Who infects how many necessarily changes with the protection, since nobody infects others beyond the own protection. The
susceptible fraction at time `0` changes as well, because the past infections protect for other times. -/
theorem settles_with_ordinary_protection (r R p q : ℝ) (one_lt_r : 1 < r) (one_lt_R : 1 < R) (J₀ S F : ℝ → ℝ)
    (wave : IsWave r R p q J₀ S F) (P : Params) (same : P = ⟨2 / r, 2 / r, 0, oneUnit R⟩) :
    P.Valid ∧ P.R0 = R ∧ P.duration = r ∧ (∫ a in Ioi 0, fixedTime r a) = r ∧ IsPast P.stillProtected J₀ ∧
    (∃ S' F' : ℝ → ℝ, IsCourseAfter P.stillProtected (oneUnit R) J₀ S' F') ∧
    ∀ S' F' : ℝ → ℝ, IsCourseAfter P.stillProtected (oneUnit R) J₀ S' F' →
      Tendsto S' atTop (𝓝 (1 / R)) ∧ Tendsto F' atTop (𝓝 ((R - 1) / r)) := by
  subst same
  obtain ⟨h₁, h₂, h₃, h₄, h₅, ⟨S₁, F₁, h₆⟩, h₇⟩ :=
    SIRS.FixedProtection.onlyTheDistributionMatters r one_lt_r R one_lt_R p q J₀ S F (isWave_iff.1 wave)
  exact ⟨Params.valid_iff.2 h₁, h₂, h₃, h₄, isPast_iff.2 h₅, ⟨S₁, F₁, isCourseAfter_iff.2 h₆⟩,
    fun S' F' h => h₇ S' F' (isCourseAfter_iff.1 h)⟩

/-! ## The statements for protection with an arbitrary distribution -/

/-- **Little variation gives permanent waves.** If the time of protection varies by at most 48.34 percent of its mean, whatever the
form of its distribution, there are a period `p` and an `R₁ > 1` such that for every `R` between `1` and `R₁` there are an
infectivity with basic reproduction number `R` and a wave of period `p` that never ends.

The infectivity is constructed for the given distribution and `R`, so nothing is said about a given disease. `R₁` depends on
the distribution and may be close to `1`. Nothing is said about `R₁ ≤ R`. The converse is false: see `gamma_waves`. -/
theorem little_variation_gives_waves (μ : Measure ℝ) (duration : IsDuration μ) (finite : Integrable (fun x => x ^ 2) μ)
    (little : variation μ ≤ 0.4834) : ∃ p > 0, ∃ R₁ > 1, ∀ R, 1 < R → R < R₁ → HasWave μ R p := by
  obtain ⟨ω, hω, R₁, h₁, h₂⟩ :=
    SIRS.ProtectionSpread.littleVariationGivesWaves μ (isDuration_iff.1 duration) finite little
  exact ⟨2 * Real.pi / ω, by positivity, R₁, h₁, fun R h h' => hasWave_iff.2 (h₂ R h h')⟩

/-- **Gamma distributions of shape `k > 2`** and any rate `r`, so with any mean `k / r`: the time of protection varies by `1 / √k`
of its mean, less than `1 / √2`, about 71 percent, and there are waves that never end, in the same sense. The two stages of
the ordinary SIRS model with equal rates are the case `k = 2`; there the infection always settles. -/
theorem gamma_waves (k : ℝ) (two_lt : 2 < k) (r : ℝ) (r_pos : 0 < r) :
    IsDuration (gammaMeasure k r) ∧ mean (gammaMeasure k r) = k / r ∧ variation (gammaMeasure k r) = 1 / √k ∧
      ∃ p > 0, ∃ R₁ > 1, ∀ R, 1 < R → R < R₁ → HasWave (gammaMeasure k r) R p := by
  obtain ⟨h₀, hm, hv, ω, hω, R₁, h₁, h₂⟩ := SIRS.ProtectionSpread.gammaWaves k two_lt r r_pos
  exact ⟨isDuration_iff.2 h₀, hm, hv, 2 * Real.pi / ω, by positivity, R₁, h₁, fun R h h' => hasWave_iff.2 (h₂ R h h')⟩

/-- **Gamma distributions: every admissible past has exactly one course**, for every shape `k`, and in it `S` and `F` are never
negative. -/
theorem gamma_exactly_one_course (k : ℝ) (k_pos : 0 < k) (r : ℝ) (r_pos : 0 < r) (lam : ℝ → ℝ)
    (infectivity : IsInfectivity (protectedBy (gammaMeasure k r)) lam) (J₀ : ℝ → ℝ)
    (past : IsPast (protectedBy (gammaMeasure k r)) J₀) :
    ∃ S F : ℝ → ℝ, IsCourseAfter (protectedBy (gammaMeasure k r)) lam J₀ S F ∧
      (∀ t, 0 ≤ t → 0 ≤ S t ∧ S t ≤ 1 ∧ 0 ≤ F t) ∧
      ∀ S' F' : ℝ → ℝ, IsCourseAfter (protectedBy (gammaMeasure k r)) lam J₀ S' F' →
        EqOn S' S (Ici 0) ∧ EqOn F' F (Ici 0) := by
  simp only [isCourseAfter_iff]
  exact SIRS.GammaProtection.exactlyOneCourse k k_pos r r_pos lam (isInfectivity_iff.1 infectivity) J₀ (isPast_iff.1 past)

/-- **Gamma distributions of shape at most `2`: the infection always settles**, whatever the infectivity and for every `R0` above
`1`. Shape at most `2` means that the time of protection varies by at least `1 / √2` of its mean, about 71 percent. Every
course whose past contains infection tends to `S = 1 / R0`, `F = (R0 - 1) / (k / r)`; `k / r` is the mean time of protection.

This is about one closed population. It is not stated for other distributions with the same variation. -/
theorem gamma_settles (k : ℝ) (k_pos : 0 < k) (k_le : k ≤ 2) (r : ℝ) (r_pos : 0 < r) (lam : ℝ → ℝ)
    (infectivity : IsInfectivity (protectedBy (gammaMeasure k r)) lam) (above : 1 < basicNumber lam) (J₀ : ℝ → ℝ)
    (past : IsPast (protectedBy (gammaMeasure k r)) J₀) (infected : PastInfected lam J₀) (S F : ℝ → ℝ)
    (course : IsCourseAfter (protectedBy (gammaMeasure k r)) lam J₀ S F) :
    Tendsto S atTop (𝓝 (1 / basicNumber lam)) ∧ Tendsto F atTop (𝓝 ((basicNumber lam - 1) / (k / r))) := by
  exact SIRS.GammaProtection.settling k k_pos k_le r r_pos lam (isInfectivity_iff.1 infectivity) above J₀
    (isPast_iff.1 past) infected S F (isCourseAfter_iff.1 course)

/-- **Shape `2` is the exact limit for gamma distributions.** For every shape `k` and rate `r` the following are equivalent to
`k ≤ 2`:

* the time of protection varies by at least `1 / √2` of its mean, about 71 percent;
* whatever the infectivity with `1 < R0`, every course whose past contains infection tends to the equilibrium;
* there is no permanent wave, for any infectivity with `1 < R0` and any period.

The last two conditions are about all infectivities. So for `2 < k` this says that there are waves for some infectivity, by
`gamma_waves` for `R0` close to `1`. It does not say that a given disease has waves. -/
theorem gamma_exact_limit (k : ℝ) (k_pos : 0 < k) (r : ℝ) (r_pos : 0 < r) :
    (k ≤ 2 ↔ 1 / √2 ≤ variation (gammaMeasure k r)) ∧
    (k ≤ 2 ↔ ∀ lam : ℝ → ℝ, IsInfectivity (protectedBy (gammaMeasure k r)) lam → 1 < basicNumber lam →
      ∀ J₀ : ℝ → ℝ, IsPast (protectedBy (gammaMeasure k r)) J₀ → PastInfected lam J₀ →
        ∀ S F : ℝ → ℝ, IsCourseAfter (protectedBy (gammaMeasure k r)) lam J₀ S F →
          Tendsto S atTop (𝓝 (1 / basicNumber lam)) ∧ Tendsto F atTop (𝓝 ((basicNumber lam - 1) / (k / r)))) ∧
    (k ≤ 2 ↔ ∀ R > 1, ∀ p, ¬ HasWave (gammaMeasure k r) R p) := by
  simp only [isInfectivity_iff, isPast_iff, isCourseAfter_iff, hasWave_iff]
  exact SIRS.GammaProtection.exactBorder k k_pos r r_pos

/-! ## The statements for mixed protection, lifelong protection and deaths from the disease -/

/-- **Every admissible past has exactly one course**, and in it `S` and `F` are never negative. -/
theorem mixed_exactly_one_course (n : ℕ) (P : MixedParams n) (valid : P.Valid) (lam : ℝ → ℝ)
    (infectivity : IsInfectivity P.stillProtected lam) (J₀ : ℝ → ℝ) (past : IsPast P.stillProtected J₀) :
    ∃ S F : ℝ → ℝ, IsCourseAfter P.stillProtected lam J₀ S F ∧ (∀ t, 0 ≤ t → 0 ≤ S t ∧ S t ≤ 1 ∧ 0 ≤ F t) ∧
      ∀ S' F' : ℝ → ℝ, IsCourseAfter P.stillProtected lam J₀ S' F' → EqOn S' S (Ici 0) ∧ EqOn F' F (Ici 0) := by
  simp only [isCourseAfter_iff, MixedParams.stillProtected_lib] at *
  exact SIRS.MixedProtection.exactlyOneCourse n P.lib (MixedParams.valid_iff.1 valid) lam (isInfectivity_iff.1 infectivity)
    J₀ (isPast_iff.1 past)

/-- **Exactly one equilibrium with infection**, if `1 < R0`: `S = 1 / R0`, `F = (R0 - 1) / T` with the mean time `T` of protection. The
constant past at this level is admissible and contains infection, and the course after it is constant. -/
theorem mixed_exactly_one_level (n : ℕ) (P : MixedParams n) (valid : P.Valid) (lam : ℝ → ℝ)
    (infectivity : IsInfectivity P.stillProtected lam) (above : 1 < basicNumber lam) (S₁ F₁ : ℝ)
    (S₁_eq : S₁ = 1 / basicNumber lam) (F₁_eq : F₁ = (basicNumber lam - 1) / P.duration) :
    0 < S₁ ∧ 0 < F₁ ∧ ∫ a in Ioi 0, P.stillProtected a = P.duration ∧
      (∀ S F : ℝ, (S = 1 - P.duration * (S * F) ∧ F = basicNumber lam * (S * F) ∧ F ≠ 0) ↔ S = S₁ ∧ F = F₁) ∧
      IsPast P.stillProtected (fun _ => S₁ * F₁) ∧ PastInfected lam (fun _ => S₁ * F₁) ∧
      IsCourseAfter P.stillProtected lam (fun _ => S₁ * F₁) (fun _ => S₁) (fun _ => F₁) := by
  subst S₁_eq F₁_eq
  simp only [isCourseAfter_iff, isPast_iff, isInfectivity_iff, MixedParams.stillProtected_lib] at *
  have valid' := MixedParams.valid_iff.1 valid
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := SIRS.MixedProtection.oneEquilibrium n P.lib valid' lam infectivity above
  exact ⟨h₁, h₂, (SIRS.MixedProtection.meanDurations n P.lib valid').2.1, h₃, h₄, h₅, h₆⟩

/-- **The infection always settles for `1 < R0`**, whatever the types of protection, for every admissible infectivity: every course
whose past contains infection tends to the equilibrium. Births, natural deaths, lifelong protection and deaths from the disease
are allowed, under two assumptions: the number of births does not depend on the number of the living, and infection is by
numbers, `S * F`, not by shares of the living. `lam a` is the mean infectivity of all who were infected time `a` ago, those who
have died included. -/
theorem mixed_settles (n : ℕ) (P : MixedParams n) (valid : P.Valid) (lam : ℝ → ℝ)
    (infectivity : IsInfectivity P.stillProtected lam) (above : 1 < basicNumber lam) (J₀ : ℝ → ℝ) (past : IsPast P.stillProtected J₀)
    (infected : PastInfected lam J₀) (S F : ℝ → ℝ) (course : IsCourseAfter P.stillProtected lam J₀ S F) :
    Tendsto S atTop (𝓝 (1 / basicNumber lam)) ∧ Tendsto F atTop (𝓝 ((basicNumber lam - 1) / P.duration)) := by
  rw [MixedParams.stillProtected_lib] at infectivity past course
  exact SIRS.MixedProtection.settlingAlways n P.lib (MixedParams.valid_iff.1 valid) lam (isInfectivity_iff.1 infectivity) above
    J₀ (isPast_iff.1 past) infected S F (isCourseAfter_iff.1 course)

/-- **The usual equations.** In every course let `y` be the number of those in the infectious stage and `z i` the number of those
with protection of type `i`, or missing after death from the disease. They satisfy the usual differential equations. -/
theorem mixed_ordinary_equations (n : ℕ) (P : MixedParams n) (valid : P.Valid) (lam : ℝ → ℝ)
    (infectivity : IsInfectivity P.stillProtected lam) (J₀ : ℝ → ℝ) (past : IsPast P.stillProtected J₀) (S F : ℝ → ℝ)
    (course : IsCourseAfter P.stillProtected lam J₀ S F) (y : ℝ → ℝ) (z : Fin n → ℝ → ℝ)
    (y_eq : y = sumOver (fun a => Real.exp (-(P.c + P.m) * a)) J₀ S F)
    (z_eq : z = fun i => sumOver (fun a => P.w i * P.laterProtected i a) J₀ S F) (t : ℝ) (t_pos : 0 < t) :
    0 ≤ y t ∧ (∀ i, 0 ≤ z i t) ∧ S t = 1 - y t - ∑ i, z i t ∧
      HasDerivAt y (S t * F t - (P.c + P.m) * y t) t ∧
      (∀ i, HasDerivAt (z i) (P.c * P.w i * y t - (P.γ i + P.m) * z i t) t) ∧
      HasDerivAt S (P.m - P.m * S t - S t * F t + P.c * (1 - ∑ i, P.w i) * y t + ∑ i, P.γ i * z i t) t := by
  subst y_eq z_eq
  rw [MixedParams.stillProtected_lib] at infectivity past course
  exact SIRS.MixedProtection.ordinaryEquations n P.lib (MixedParams.valid_iff.1 valid) lam
    (isInfectivity_iff.1 infectivity) J₀ (isPast_iff.1 past) S F (isCourseAfter_iff.1 course) t t_pos

/-- **An example**: a third protected for life, the others for a year on average. For every `R > 1` as `R0` there are an infectivity
and a past that satisfy all assumptions of `mixed_settles`. -/
theorem mixed_example :
    MixedParams.example₁.Valid ∧ ∀ R, 1 < R →
      ∃ lam J₀ : ℝ → ℝ, IsInfectivity MixedParams.example₁.stillProtected lam ∧ basicNumber lam = R ∧
        IsPast MixedParams.example₁.stillProtected J₀ ∧ PastInfected lam J₀ := by
  have h₁ := SIRS.MixedProtection.exampleInNumbers.1
  refine ⟨MixedParams.valid_iff.2 h₁, fun R hR => ?_⟩
  obtain ⟨lam, hl, hR0, -, J₀, hJ, hI, -⟩ :=
    SIRS.MixedProtection.exampleTheorem 2 SIRS.MixedProtection.example₁ h₁ R (by linarith) 0 le_rfl
  rw [MixedParams.stillProtected_lib]
  exact ⟨lam, J₀, isInfectivity_iff.2 hl, hR0, isPast_iff.2 hJ, hI⟩

/-! ## The statements for protection that is lost in two steps -/

/-- **Partial protection.** Let nobody infect others after the first stage, and `1 < R0`. Then there is exactly one
equilibrium with infection, all three groups are present there, every start has exactly one course, and every course whose
start contains infection tends to the equilibrium. -/
theorem partial_protection_settles (P : Params) (valid : P.Valid) (closed : P.m = 0) (σ : ℝ) (σ_pos : 0 < σ)
    (σ_lt : σ < 1) (first_stage : ∃ C, ∀ a, 0 ≤ a → P.lam a ≤ C * Real.exp (-P.c * a)) (above : 1 < P.R0) :
    ∃ y₁ z₁ F₁ : ℝ, (0 < y₁ ∧ 0 < z₁ ∧ 0 < 1 - y₁ - z₁) ∧
      (∀ y z F : ℝ, (0 < F ∧ (1 - y - z + σ * z) * F = P.c * y ∧ P.c * y = P.d * z + σ * F * z ∧
        F = P.R0 * ((1 - y - z + σ * z) * F)) ↔ y = y₁ ∧ z = z₁ ∧ F = F₁) ∧
      ∀ A : Start, A.Valid →
        (∃ y z F : ℝ → ℝ, P.IsPartialCourse σ A y z F ∧
          (∀ t, 0 ≤ t → 0 ≤ y t ∧ 0 ≤ z t ∧ 0 ≤ 1 - y t - z t ∧ 0 ≤ F t) ∧
          ∀ y' z' F' : ℝ → ℝ, P.IsPartialCourse σ A y' z' F' →
            EqOn y' y (Ici 0) ∧ EqOn z' z (Ici 0) ∧ EqOn F' F (Ici 0)) ∧
        (A.Infected → ∀ y z F : ℝ → ℝ, P.IsPartialCourse σ A y z F →
          Tendsto y atTop (𝓝 y₁) ∧ Tendsto z atTop (𝓝 z₁) ∧ Tendsto F atTop (𝓝 F₁)) := by
  have hP : (P.partialLib σ).Valid :=
    ⟨valid.c_pos, valid.d_pos, σ_pos, σ_lt, valid.lam_measurable, valid.lam_nonneg, first_stage⟩
  have hR : (P.partialLib σ).R0 = P.R0 := by
    simp [Params.R0, Params.kernel, closed, SIRS.PartialProtection.Params.R0, Params.partialLib]
  have hE : ∀ y z F : ℝ, SIRS.PartialProtection.IsEquilibrium (P.partialLib σ) z y F ↔
      (1 - y - z + σ * z) * F = P.c * y ∧ P.c * y = P.d * z + σ * F * z ∧ F = P.R0 * ((1 - y - z + σ * z) * F) := by
    intro y z F
    have e : (P.partialLib σ).susceptibility z y = 1 - y - z + σ * z := by change 1 - z - y + σ * z = _; ring
    refine ⟨fun h => ?_, fun h => ⟨h.2.1, ?_, ?_⟩⟩
    · have h1 := h.z_eq
      have h2 := h.F_eq
      rw [e] at h1 h2
      rw [hR] at h2
      exact ⟨h1, h.p_eq, h2⟩
    · rw [e]; exact h.1
    · rw [e, hR]; exact h.2.2
  rw [← hR] at above
  obtain ⟨p, z, F, h, hp, hz, hx, hF, -, hu⟩ := SIRS.PartialProtection.endemicLevel _ hP above
  refine ⟨z, p, F, ⟨hz, hp, by linarith⟩, fun y' z' F' => ?_, fun A hA => ?_⟩
  · rw [← hE]
    exact ⟨fun h' => ⟨(hu _ _ _ h'.2 h'.1).2.1, (hu _ _ _ h'.2 h'.1).1, (hu _ _ _ h'.2 h'.1).2.2⟩,
      by rintro ⟨rfl, rfl, rfl⟩; exact ⟨hF, h⟩⟩
  · have hA' : A.partialLib.Valid := ⟨hA.z₀_nonneg, hA.y₀_nonneg, by rw [add_comm]; exact hA.sum_le_one, hA.F₀_measurable,
      hA.F₀_nonneg, hA.F₀_bounded, hA.F₀_integrable, hA.F₀_tendsto⟩
    simp only [Params.isPartialCourse_iff]
    refine ⟨?_, fun hI y' z' F' hc => ?_⟩
    · obtain ⟨p', z', F', h1, h2, h3⟩ := SIRS.PartialProtection.exactlyOneCourse _ hP _ hA'
      refine ⟨z', p', F', h1, fun t ht => ?_, fun y₂ z₂ F₂ h4 => ?_⟩
      · obtain ⟨g1, g2, g3, g4⟩ := h2 t ht
        exact ⟨g2, g1, by linarith, g4⟩
      · obtain ⟨g1, g2, g3⟩ := h3 _ _ _ h4
        exact ⟨g2, g1, g3⟩
    · obtain ⟨g1, g2, g3⟩ := SIRS.PartialProtection.settling _ hP above _ _ _ h hF _ hA' hI _ _ _ hc
      exact ⟨g2, g1, g3⟩

end WaningSIRS
