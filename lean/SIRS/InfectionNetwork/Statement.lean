module

public import SIRS.InfectionAge.Statement

@[expose] public section

/-!
# SIRS with an arbitrary course of infectivity, any number of cities (statement)

The model of `SIRS/InfectionAge/Statement.lean` in finitely many cities. In every city `i` it is the same model with
rates `c i`, `d i`, `m i` of its own. The only new thing is who infects whom.

**Infectivity** is arbitrary for every pair of cities. `lam i j a` is the mean infectivity towards city `i` of a person
of city `j` at time `a` after the infection, the mean taken over all people of city `j` infected at the same moment and
still alive. As for one population, nobody infects others after the end of their own protection, and the infectivity of a
person is bounded: `lam i j a ≤ C * stillProtected a` with the protection of city `j`. The courses for different pairs of
cities need not be related. Nobody moves from one city to another. The unknowns are fractions of the population of a
city, so different sizes of the cities are part of `lam`.

**Course.** `y i`, `z i` are the fractions of city `i` in the first and the second stage of protection, `1 - y i - z i` is
the susceptible fraction and `F i` the force of infection in city `i`:

`(y i)' = (1 - y i - z i) * F i - (c i + m i) * y i`,   `(z i)' = c i * y i - (d i + m i) * z i`,
`F i t = F₀ i t + ∑ j, ∫ s in 0..t, exp (-m j * (t - s)) * lam i j (t - s) * (1 - y j s - z j s) * F j s`.

**What is taken over.** `N.link i j` is the model for one population with the rates of city `j` and the infectivity
towards city `i`. The assumptions on `lam i j`, its kernel and its integral are those of `N.link i j`, and a start is a
start for one population in every city.

**Statements.**

* `ExactlyOneCourse`: every start has exactly one course, and in it no fraction is negative.
* `EndemicLevel`: for `1 < R0` there is exactly one equilibrium with infection, and it has infection in every city.
* `Settling`: for `1 < R0` every course whose start contains infection that reaches at least one city tends to it in
  every city.
* `OnePopulation`: a single city is the model of `SIRS/InfectionAge/Statement.lean`.
* `ConstantCourse`: the equilibrium is a constant course, if the past was at the equilibrium as well.
* `ExampleTheorem`: the assumptions can be satisfied for every next-generation matrix, also with latency.

Nothing is said about `R0 ≤ 1`, about networks that are not irreducible, about the speed of convergence, about people who
move, about gradual loss of immunity, about other distributions of the time of protection, or about deaths caused by the
disease.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionNetwork

/-! ## The model -/

/-- The data of the model with city set `ι`. Only the values of `lam i j` at times `0 ≤ a` matter. -/
structure Net (ι : Type*) where
  /-- The rates at which people leave the first stage of protection. -/
  c : ι → ℝ
  /-- The rates at which people leave the second stage of protection and are susceptible again. -/
  d : ι → ℝ
  /-- The death rates, in every city the same for all. Every death is replaced by a susceptible newborn. -/
  m : ι → ℝ
  /-- `lam i j a` is the mean infectivity towards city `i` of a person of city `j` at time `a` after the infection. -/
  lam : ι → ι → ℝ → ℝ

/-- A start: for every city the fractions in the two stages at time `0`, and the force of infection `(A i).F₀ t` that
those infected before time `0`, in all cities, exert in city `i` at time `t`. -/
abbrev Start (ι : Type*) := ι → InfectionAge.Start

variable {ι : Type*}

namespace Net

/-- One population with the rates of city `j` and the infectivity of its people towards city `i`. -/
def link (N : Net ι) (i j : ι) : InfectionAge.Params := ⟨N.c j, N.d j, N.m j, N.lam i j⟩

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

end Net

variable [Fintype ι]

/-- `y`, `z`, `F` are the two protected fractions and the force of infection in every city from time `0` on, with start
`A`. -/
structure IsCourse (N : Net ι) (A : Start ι) (y z F : ι → ℝ → ℝ) : Prop where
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

/-! ## The statements -/

/-- **Every start has exactly one course.** In it the fractions and the forces of infection are never negative. The
network need not be irreducible. -/
def ExactlyOneCourse : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → ∀ A : Start (Fin n), (∀ i, (A i).Valid) →
    ∃ y z F : Fin n → ℝ → ℝ, IsCourse N A y z F ∧
      (∀ i t, 0 ≤ t → 0 ≤ y i t ∧ 0 ≤ z i t ∧ 0 ≤ 1 - y i t - z i t ∧ 0 ≤ F i t) ∧
      ∀ y' z' F' : Fin n → ℝ → ℝ, IsCourse N A y' z' F' →
        ∀ i, EqOn (y' i) (y i) (Ici 0) ∧ EqOn (z' i) (z i) (Ici 0) ∧ EqOn (F' i) (F i) (Ici 0)

/-- **Exactly one equilibrium with infection.** For an irreducible network with `1 < R0` there is exactly one, and there
the infection, the immune and the susceptible are present in every city. -/
def EndemicLevel : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → N.nextGen.IsIrreducible → 1 < N.R0 →
    ∃ y z F : Fin n → ℝ, IsEndemic N y z F ∧ (∀ i, 0 < y i ∧ 0 < z i ∧ 0 < 1 - y i - z i ∧ 0 < F i) ∧
      ∀ y' z' F' : Fin n → ℝ, IsEndemic N y' z' F' → y' = y ∧ z' = z ∧ F' = F

/-- **The infection always settles.** Let the network be irreducible and `1 < R0`. Whatever the courses of infectivity,
every course whose start contains infection that reaches at least one city tends to the equilibrium with infection in
every city. By `EndemicLevel` there is exactly one `y₁`, `z₁`, `F₁`. Infection at the start is a property of the forces of
infection `F₀`: only if they are zero at almost every time in all cities, nobody is ever infected. -/
def Settling : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → N.nextGen.IsIrreducible → 1 < N.R0 →
    ∀ y₁ z₁ F₁ : Fin n → ℝ, IsEndemic N y₁ z₁ F₁ →
      ∀ A : Start (Fin n), (∀ i, (A i).Valid) → (∃ i, (A i).Infected) →
        ∀ y z F : Fin n → ℝ → ℝ, IsCourse N A y z F → ∀ i,
          Tendsto (y i) atTop (𝓝 (y₁ i)) ∧ Tendsto (z i) atTop (𝓝 (z₁ i)) ∧ Tendsto (F i) atTop (𝓝 (F₁ i))

/-- One city whose people infect only each other. -/
def single (P : InfectionAge.Params) : Net (Fin 1) := ⟨fun _ => P.c, fun _ => P.d, fun _ => P.m, fun _ _ => P.lam⟩

/-- A single city is the model for one population: the same assumptions, the same `R0`, the same courses, and for
`1 < R0` the same equilibrium with infection. A positive `R0` makes the network irreducible. -/
def OnePopulation : Prop :=
  ∀ P : InfectionAge.Params, ((single P).Valid ↔ P.Valid) ∧ (single P).R0 = ENNReal.ofReal |P.R0| ∧
    (0 < P.R0 → (single P).nextGen.IsIrreducible) ∧
    (∀ (A : InfectionAge.Start) (y z F : ℝ → ℝ),
      IsCourse (single P) (fun _ => A) (fun _ => y) (fun _ => z) (fun _ => F) ↔ InfectionAge.IsCourse P A y z F) ∧
    (P.Valid → 1 < P.R0 →
      IsEndemic (single P) (fun _ => P.endemicY) (fun _ => P.endemicZ) (fun _ => P.endemicF))

/-- If before time `0` people in every city `j` were infected at the constant rate `(1 - y j - z j) * F j` of the
equilibrium, the start is admissible and contains infection, and its course is constant. -/
def ConstantCourse : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → ∀ y z F : Fin n → ℝ, IsEndemic N y z F →
    let A : Start (Fin n) := fun i =>
      ⟨y i, z i, fun t => ∑ j, (1 - y j - z j) * F j * ∫ a in Ioi t, (N.link i j).kernel a⟩
    (∀ i, (A i).Valid) ∧ (∃ i, (A i).Infected) ∧
      IsCourse N A (fun i _ => y i) (fun i _ => z i) (fun i _ => F i)

/-- The assumptions can be satisfied together. For all rates `0 < c i`, `0 < d i`, `0 ≤ m i` every matrix `K` without
negative entries is the next-generation matrix of an admissible network in which the infectivity towards city `i` of the
people of city `j` is zero up to any given time `τ i j` after the infection. If there is a city, there is a start with
infection and with people in both stages. -/
def ExampleTheorem : Prop :=
  ∀ (n : ℕ) (c d m : Fin n → ℝ), (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 ≤ m i) →
    ∀ K : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ K i j) → ∀ τ : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ τ i j) →
      (∃ N : Net (Fin n), N.Valid ∧ N.c = c ∧ N.d = d ∧ N.m = m ∧ N.nextGen = K ∧
        ∀ i j, ∀ a ∈ Ico 0 (τ i j), N.lam i j a = 0) ∧
      (0 < n → ∃ A : Start (Fin n), (∀ i, (A i).Valid ∧ 0 < (A i).y₀ ∧ 0 < (A i).z₀) ∧ ∃ i, (A i).Infected)

end SIRS.InfectionNetwork
