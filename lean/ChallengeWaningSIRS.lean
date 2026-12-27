module

public import Mathlib

/-!
# When does an infection with waning immunity settle?

**The question.** People catch an infection, recover, are protected for a while, and can catch it again. Does such an
infection always settle at a fixed level, or can it go on in waves? In the SIRS models here it always settles, however the
infectivity of a person changes with the time since the infection.

**The model for one population.** After an infection a person passes through two stages of exponential duration, with rates
`c` and `d`, and cannot be infected in either of them; then the person is fully susceptible again. This is the immunity of
the ordinary SIRS model. `y`, `z` are the fractions of the population in the two stages, `1 - y - z` is the susceptible
fraction, `F` the force of infection:

`y' = (1 - y - z) * F - (c + m) * y`,   `z' = c * y - (d + m) * z`,
`F t = F₀ t + ∫ s in 0..t, exp (-m * (t - s)) * lam (t - s) * (1 - y s - z s) * F s`.

`lam a` is the mean infectivity of a person at time `a` after the infection, the mean taken over all people infected at the
same moment and still alive, including those who are susceptible again and do not infect anybody. It is arbitrary: latency,
peaks and jumps are allowed, and `lam` need not be related to the first stage. The only restriction is that the infectivity
of a person is bounded and that nobody infects others after the end of their own protection, `lam a ≤ C * stillProtected a`.
The population is closed (`m = 0`), or everybody dies at the same rate `m` and every death is replaced by a susceptible
newborn. `lam` and `F₀` are only measurable, so `F` may jump, and the equations for `y` and `z` are written as integral
equations.

**The start.** `y₀`, `z₀` are the fractions in the two stages at time `0`, and `F₀ t` is the force of infection that those
infected before time `0` exert at time `t`. It only has to be bounded, integrable, and to tend to `0`.

**Networks.** Finitely many cities, each with its own rates `c i`, `d i`, `m i`. `lam i j a` is the infectivity towards city
`i` of a person of city `j`; the courses for different pairs of cities need not be related. Nobody moves. `R0` is the
spectral radius of the next-generation matrix.

**The results.**

* `exactly_one_course`, `network_exactly_one_course`: every start has exactly one course.
* `exactly_one_level`, `network_exactly_one_level`: for `1 < R0` there is exactly one equilibrium with infection; the
  network has to be irreducible.
* `always_settles`, `network_always_settles`: under the same assumptions every course that starts with infection tends to
  this equilibrium. There is no condition on how long the infection and the protection last.

**What is not said.** Nothing is said about `R0 ≤ 1`, about the speed of convergence, about waves on the way to the
equilibrium, about stability as a statement of its own, about models in which recovery begins only after the latent period
(SEIRS), about other distributions of the time of protection, gradual loss of immunity or lifelong immunity, about
deaths caused by the disease, seasons, chance, or people who move. Nothing follows for real diseases.

It is not claimed that these results were unknown. Special cases and related theorems are known, and there are papers of
which only the abstracts were available; see `palomar-sirs-einpendeln/EXPLAINER.md`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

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

/-! ## The statements for one population -/

/-- **Every start has exactly one course**, for all times `0 ≤ t`. In it the three fractions and the force of infection are
never negative. `R0` may have any value. -/
theorem exactly_one_course (P : Params) (valid : P.Valid) (A : Start) (start : A.Valid) :
    ∃ y z F : ℝ → ℝ, P.IsCourse A y z F ∧
      (∀ t, 0 ≤ t → 0 ≤ y t ∧ 0 ≤ z t ∧ 0 ≤ 1 - y t - z t ∧ 0 ≤ F t) ∧
      ∀ y' z' F' : ℝ → ℝ, P.IsCourse A y' z' F' →
        EqOn y' y (Ici 0) ∧ EqOn z' z (Ici 0) ∧ EqOn F' F (Ici 0) := by
  sorry

/-- **Exactly one equilibrium with infection.** For `1 < R0` it is `endemicY`, `endemicZ`, `endemicF`, all three are
positive, and the susceptible fraction is `1 / R0`. -/
theorem exactly_one_level (P : Params) (valid : P.Valid) (above : 1 < P.R0) :
    P.IsEquilibrium P.endemicY P.endemicZ P.endemicF ∧ 0 < P.endemicY ∧ 0 < P.endemicZ ∧ 0 < P.endemicF ∧
      1 - P.endemicY - P.endemicZ = 1 / P.R0 ∧
      ∀ y z F : ℝ, P.IsEquilibrium y z F → F ≠ 0 → y = P.endemicY ∧ z = P.endemicZ ∧ F = P.endemicF := by
  sorry

/-- **The infection always settles.** Let `1 < R0`. Whatever the course of infectivity, every course whose start contains
infection tends to the equilibrium with infection. There is no condition on the rates `c`, `d`, `m` besides `Valid`. -/
theorem always_settles (P : Params) (valid : P.Valid) (above : 1 < P.R0) (A : Start) (start : A.Valid)
    (infected : A.Infected) (y z F : ℝ → ℝ) (course : P.IsCourse A y z F) :
    Tendsto y atTop (𝓝 P.endemicY) ∧ Tendsto z atTop (𝓝 P.endemicZ) ∧
      Tendsto (fun t => 1 - y t - z t) atTop (𝓝 (1 / P.R0)) ∧ Tendsto F atTop (𝓝 P.endemicF) := by
  sorry

/-! ## The statements for networks -/

/-- **Every start has exactly one course** in a network, and in it no fraction and no force of infection is negative. The
network need not be irreducible, and `R0` may have any value. -/
theorem network_exactly_one_course (n : ℕ) (N : Net (Fin n)) (valid : N.Valid) (A : Fin n → Start)
    (start : ∀ i, (A i).Valid) :
    ∃ y z F : Fin n → ℝ → ℝ, N.IsCourse A y z F ∧
      (∀ i t, 0 ≤ t → 0 ≤ y i t ∧ 0 ≤ z i t ∧ 0 ≤ 1 - y i t - z i t ∧ 0 ≤ F i t) ∧
      ∀ y' z' F' : Fin n → ℝ → ℝ, N.IsCourse A y' z' F' →
        ∀ i, EqOn (y' i) (y i) (Ici 0) ∧ EqOn (z' i) (z i) (Ici 0) ∧ EqOn (F' i) (F i) (Ici 0) := by
  sorry

/-- **Exactly one equilibrium with infection** in a network. If the network is irreducible, that is, if the infection can
get from every city to every city, perhaps through others, and `1 < R0`, there is exactly one, and there the infection, the
immune and the susceptible are present in every city. -/
theorem network_exactly_one_level (n : ℕ) (N : Net (Fin n)) (valid : N.Valid) (irreducible : N.nextGen.IsIrreducible)
    (above : 1 < N.R0) :
    ∃ y z F : Fin n → ℝ, N.IsEndemic y z F ∧ (∀ i, 0 < y i ∧ 0 < z i ∧ 0 < 1 - y i - z i ∧ 0 < F i) ∧
      ∀ y' z' F' : Fin n → ℝ, N.IsEndemic y' z' F' → y' = y ∧ z' = z ∧ F' = F := by
  sorry

/-- **The infection always settles, in every city.** Let the network be irreducible and `1 < R0`. Whatever the courses of
infectivity, every course whose start contains infection that reaches at least one city tends to the equilibrium with
infection in every city. By `network_exactly_one_level` there is exactly one such equilibrium `y₁`, `z₁`, `F₁`. There is no
condition on the rates besides `Valid`, and they may differ from city to city. -/
theorem network_always_settles (n : ℕ) (N : Net (Fin n)) (valid : N.Valid) (irreducible : N.nextGen.IsIrreducible)
    (above : 1 < N.R0) (y₁ z₁ F₁ : Fin n → ℝ) (level : N.IsEndemic y₁ z₁ F₁) (A : Fin n → Start)
    (start : ∀ i, (A i).Valid) (infected : ∃ i, (A i).Infected) (y z F : Fin n → ℝ → ℝ) (course : N.IsCourse A y z F)
    (i : Fin n) :
    Tendsto (y i) atTop (𝓝 (y₁ i)) ∧ Tendsto (z i) atTop (𝓝 (z₁ i)) ∧ Tendsto (F i) atTop (𝓝 (F₁ i)) := by
  sorry

end WaningSIRS
