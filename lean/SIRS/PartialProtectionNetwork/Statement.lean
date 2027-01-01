module

public import SIRS.PartialProtection.Statement

@[expose] public section

/-!
# Protection that is lost in two steps, any number of cities (statement)

The model of `SIRS/PartialProtection/Statement.lean` in finitely many cities. In every city `i` it is the same model with
rates `c i`, `d i` and a relative susceptibility `σ i` of the partially protected of its own. The only new thing is who
infects whom.

**Infectivity** is arbitrary for every pair of cities. `lam i j a` is the mean infectivity towards city `i` of a person
of city `j` at time `a` after the infection, the mean taken over all people of city `j` infected at the same moment. As for
one population, only fully protected people infect others, and the infectivity of a person is bounded:
`lam i j a ≤ C * exp (-c j * a)` with the rate of city `j`. The courses for different pairs of cities need not be related.
Nobody moves from one city to another. The unknowns are fractions of the population of a city, so different sizes of the
cities are part of `lam`.

**Course.** `z i` and `p i` are the fully and the partially protected fraction of city `i`, `1 - p i - z i` is the fully
susceptible fraction and `F i` the force of infection in city `i`. With the mean susceptibility
`S i = 1 - p i - z i + σ i * p i`:

`(z i)' = S i * F i - c i * z i`,   `(p i)' = c i * z i - d i * p i - σ i * F i * p i`,
`F i t = F₀ i t + ∑ j, ∫ s in 0..t, lam i j (t - s) * (S j s * F j s)`.

**What is taken over.** `N.link i j` is the model for one population with the rates of city `j` and the infectivity
towards city `i`. The assumptions on `lam i j` and its integral are those of `N.link i j`, and a start is a start for one
population in every city.

**Statements.**

* `ExactlyOneCourse`: every start has exactly one course, and in it no fraction is negative.
* `EndemicLevel`: for `1 < R0` there is exactly one equilibrium with infection, and it has infection in every city.
* `Settling`: for `1 < R0` every course whose start contains infection that reaches at least one city tends to it in
  every city.
* `OnePopulation`: a single city is the model of `SIRS/PartialProtection/Statement.lean`.
* `ConstantCourse`: the equilibrium is a constant course, if the past was at the equilibrium as well.
* `ExampleTheorem`: the assumptions can be satisfied for every next-generation matrix, also with latency.

Nothing is said about `R0 ≤ 1`, about networks that are not irreducible, about local stability, about the speed of convergence,
about births and deaths, about cities with `σ i = 0` or `1 ≤ σ i`, about people who infect others while partially protected, about people who
move, or about more steps or other distributions of the time of protection.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtectionNetwork

/-! ## The model -/

/-- The data of the model with city set `ι`. Only the values of `lam i j` at times `0 ≤ a` matter. -/
structure Net (ι : Type*) where
  /-- The rates at which full protection ends and partial protection begins. -/
  c : ι → ℝ
  /-- The rates at which partial protection ends and people are fully susceptible again. -/
  d : ι → ℝ
  /-- The susceptibility of partially protected people, relative to fully susceptible people of the same city. -/
  σ : ι → ℝ
  /-- `lam i j a` is the mean infectivity towards city `i` of a person of city `j` at time `a` after the infection. -/
  lam : ι → ι → ℝ → ℝ

/-- A start: for every city the two protected fractions at time `0`, and the force of infection `(A i).F₀ t` that those
infected before time `0`, in all cities, exert in city `i` at time `t`. -/
abbrev Start (ι : Type*) := ι → PartialProtection.Start

variable {ι : Type*}

namespace Net

/-- One population with the rates of city `j` and the infectivity of its people towards city `i`. -/
def link (N : Net ι) (i j : ι) : PartialProtection.Params := ⟨N.c j, N.d j, N.σ j, N.lam i j⟩

/-- The assumptions on the data, for every pair of cities those for one population: `0 < c j`, `0 < d j`, `0 < σ j < 1`,
`lam i j` is measurable, not negative and at most `C * exp (-c j * a)`. -/
def Valid (N : Net ι) : Prop := ∀ i j, (N.link i j).Valid

/-- The next-generation matrix, the integral of `lam i j`. In cities of equal size this is the number of people in city `i`
that one person of city `j` infects if everybody else is fully susceptible. Otherwise it is that number times the size of `j`
divided by the size of `i`, which does not change `R0`. -/
noncomputable def nextGen (N : Net ι) : Matrix ι ι ℝ := Matrix.of fun i j => (N.link i j).R0

/-- The basic reproduction number: the spectral radius of the next-generation matrix. It is taken over `ℂ`, so that all
eigenvalues count, and has values in `[0, ∞]`. -/
noncomputable def R0 [Fintype ι] [DecidableEq ι] (N : Net ι) : ENNReal :=
  spectralRadius ℂ (N.nextGen.map (algebraMap ℝ ℂ))

/-- The mean susceptibility of city `i`, if the fraction `p` of it is partially and the fraction `z` fully protected. -/
def susceptibility (N : Net ι) (i : ι) (p z : ℝ) : ℝ := 1 - p - z + N.σ i * p

end Net

variable [Fintype ι]

/-- `p`, `z`, `F` are the partially and the fully protected fraction and the force of infection in every city from time `0`
on, with start `A`. -/
structure IsCourse (N : Net ι) (A : Start ι) (p z F : ι → ℝ → ℝ) : Prop where
  p_continuous : ∀ i, ContinuousOn (p i) (Ici 0)
  z_continuous : ∀ i, ContinuousOn (z i) (Ici 0)
  F_measurable : ∀ i, Measurable (F i)
  /-- `F` is bounded in every bounded period of time. -/
  F_bounded : ∀ i T, ∃ C, ∀ t ∈ Icc 0 T, |F i t| ≤ C
  /-- `(p i)' = c i * z i - d i * p i - σ i * F i * p i` -/
  p_eq : ∀ i t, 0 ≤ t →
    p i t = (A i).p₀ + ∫ s in 0..t, (N.c i * z i s - N.d i * p i s - N.σ i * F i s * p i s)
  /-- `(z i)' = (1 - p i - z i + σ i * p i) * F i - c i * z i` -/
  z_eq : ∀ i t, 0 ≤ t → z i t = (A i).z₀ + ∫ s in 0..t, (N.susceptibility i (p i s) (z i s) * F i s - N.c i * z i s)
  /-- Those infected in city `j` at time `s` contribute `lam i j (t - s)` in city `i` at time `t`. -/
  F_eq : ∀ i t, 0 ≤ t →
    F i t = (A i).F₀ t + ∑ j, ∫ s in 0..t, N.lam i j (t - s) * (N.susceptibility j (p j s) (z j s) * F j s)

/-- A constant state of the network with infection: the three fractions are not negative, everything flows in as fast as it
flows out, `F` is the force of infection of the constant numbers `N.susceptibility j (p j) (z j) * F j` of infections per
unit of time, and `F` is not zero in every city. -/
structure IsEndemic (N : Net ι) (p z F : ι → ℝ) : Prop where
  p_nonneg : ∀ i, 0 ≤ p i
  z_nonneg : ∀ i, 0 ≤ z i
  sum_le_one : ∀ i, p i + z i ≤ 1
  p_eq : ∀ i, N.c i * z i = N.d i * p i + N.σ i * F i * p i
  z_eq : ∀ i, N.susceptibility i (p i) (z i) * F i = N.c i * z i
  F_eq : ∀ i, F i = ∑ j, N.nextGen i j * (N.susceptibility j (p j) (z j) * F j)
  F_ne_zero : F ≠ 0

/-! ## The statements -/

/-- **Every start has exactly one course.** In it the three fractions and the force of infection are never negative. The
network need not be irreducible. -/
def ExactlyOneCourse : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → ∀ A : Start (Fin n), (∀ i, (A i).Valid) →
    ∃ p z F : Fin n → ℝ → ℝ, IsCourse N A p z F ∧
      (∀ i t, 0 ≤ t → 0 ≤ p i t ∧ 0 ≤ z i t ∧ 0 ≤ 1 - p i t - z i t ∧ 0 ≤ F i t) ∧
      ∀ p' z' F' : Fin n → ℝ → ℝ, IsCourse N A p' z' F' →
        ∀ i, EqOn (p' i) (p i) (Ici 0) ∧ EqOn (z' i) (z i) (Ici 0) ∧ EqOn (F' i) (F i) (Ici 0)

/-- **Exactly one equilibrium with infection.** For an irreducible network with `1 < R0` there is exactly one, and there
the infection and all three groups of people are present in every city. -/
def EndemicLevel : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → N.nextGen.IsIrreducible → 1 < N.R0 →
    ∃ p z F : Fin n → ℝ, IsEndemic N p z F ∧ (∀ i, 0 < p i ∧ 0 < z i ∧ 0 < 1 - p i - z i ∧ 0 < F i) ∧
      ∀ p' z' F' : Fin n → ℝ, IsEndemic N p' z' F' → p' = p ∧ z' = z ∧ F' = F

/-- **The infection always settles.** Let the network be irreducible and `1 < R0`. Whatever the courses of infectivity,
every course whose start contains infection that reaches at least one city tends to the equilibrium with infection in
every city. By `EndemicLevel` there is exactly one `pE`, `zE`, `FE`. Infection at the start is a property of the forces of
infection `F₀`: only if they are zero at almost every time in all cities, nobody is ever infected. -/
def Settling : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → N.nextGen.IsIrreducible → 1 < N.R0 →
    ∀ pE zE FE : Fin n → ℝ, IsEndemic N pE zE FE →
      ∀ A : Start (Fin n), (∀ i, (A i).Valid) → (∃ i, (A i).Infected) →
        ∀ p z F : Fin n → ℝ → ℝ, IsCourse N A p z F → ∀ i,
          Tendsto (p i) atTop (𝓝 (pE i)) ∧ Tendsto (z i) atTop (𝓝 (zE i)) ∧ Tendsto (F i) atTop (𝓝 (FE i))

/-- One city whose people infect only each other. -/
def single (P : PartialProtection.Params) : Net (Fin 1) :=
  ⟨fun _ => P.c, fun _ => P.d, fun _ => P.σ, fun _ _ => P.lam⟩

/-- A single city is the model for one population: the same assumptions, the same `R0`, the same courses, and the same
equilibria with infection. A positive `R0` makes the network irreducible. -/
def OnePopulation : Prop :=
  ∀ P : PartialProtection.Params, ((single P).Valid ↔ P.Valid) ∧ (single P).R0 = ENNReal.ofReal |P.R0| ∧
    (0 < P.R0 → (single P).nextGen.IsIrreducible) ∧
    (∀ (A : PartialProtection.Start) (p z F : ℝ → ℝ),
      IsCourse (single P) (fun _ => A) (fun _ => p) (fun _ => z) (fun _ => F) ↔ PartialProtection.IsCourse P A p z F) ∧
    (P.Valid → 1 < P.R0 → ∀ p z F : ℝ,
      IsEndemic (single P) (fun _ => p) (fun _ => z) (fun _ => F) ↔ PartialProtection.IsEquilibrium P p z F ∧ 0 < F)

/-- If before time `0` people in every city `j` were infected at the constant rate of the equilibrium, the start is
admissible and contains infection, and its course is constant. -/
def ConstantCourse : Prop :=
  ∀ (n : ℕ) (N : Net (Fin n)), N.Valid → ∀ p z F : Fin n → ℝ, IsEndemic N p z F →
    let A : Start (Fin n) := fun i =>
      ⟨p i, z i, fun t => ∑ j, N.susceptibility j (p j) (z j) * F j * ∫ a in Ioi t, N.lam i j a⟩
    (∀ i, (A i).Valid) ∧ (∃ i, (A i).Infected) ∧
      IsCourse N A (fun i _ => p i) (fun i _ => z i) (fun i _ => F i)

/-- The assumptions can be satisfied together. For all rates `0 < c i`, `0 < d i` and all `0 < σ i < 1` every matrix `K`
without negative entries is the next-generation matrix of an admissible network in which the infectivity towards city `i`
of the people of city `j` is zero up to any given time `τ i j` after the infection. If there is a city, there is a start with
infection and with people in all three groups in every city. -/
def ExampleTheorem : Prop :=
  ∀ (n : ℕ) (c d σ : Fin n → ℝ), (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 < σ i ∧ σ i < 1) →
    ∀ K : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ K i j) → ∀ τ : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ τ i j) →
      (∃ N : Net (Fin n), N.Valid ∧ N.c = c ∧ N.d = d ∧ N.σ = σ ∧ N.nextGen = K ∧
        ∀ i j, ∀ a ∈ Ico 0 (τ i j), N.lam i j a = 0) ∧
      (0 < n → ∃ A : Start (Fin n),
        (∀ i, (A i).Valid ∧ 0 < (A i).p₀ ∧ 0 < (A i).z₀ ∧ (A i).p₀ + (A i).z₀ < 1) ∧ ∃ i, (A i).Infected)

end SIRS.PartialProtectionNetwork
