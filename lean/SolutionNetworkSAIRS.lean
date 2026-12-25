module

public import SIRS.FatalNetwork.WiderMain
public import SIRS.FatalNetwork.Counterexample.Final

/-!
# The proofs for `ChallengeNetworkSAIRS.lean`

The proof development is the folder `SIRS/FatalNetwork/` of this project. It proves the threshold theorem in other
letters: `FatalNetwork.widerFatalTheorem`, `FatalNetwork.widerExtinctionTheorem`, and
`FatalNetwork.unconditionalTheorem` for the parts without a condition on the cities. The last theorem comes from
`FatalNetwork.Counterexample.counterexample`. This file repeats the definitions of `ChallengeNetworkSAIRS.lean` word for
word and translates.
-/

@[expose] public section

open Set Filter Topology

namespace NetworkSAIRS

/-! ## The model -/

/-- The rates of the model with `n` cities. All of them may differ from city to city. -/
structure Rates (n : ℕ) where
  /-- `βA i j` is the infection rate from people in stage `A` in city `j` to people in city `i`. -/
  βA : Matrix (Fin n) (Fin n) ℝ
  /-- `βI i j` is the infection rate from people in stage `I` in city `j` to people in city `i`. -/
  βI : Matrix (Fin n) (Fin n) ℝ
  /-- Rates of the step from stage `A` to stage `I`. -/
  α : Fin n → ℝ
  /-- Recovery rates from stage `A`. -/
  δA : Fin n → ℝ
  /-- Recovery rates from stage `I`. -/
  δI : Fin n → ℝ
  /-- Rates at which immunity is lost. For `γ i = 0` it lasts for life. -/
  γ : Fin n → ℝ
  /-- Vaccination rates of the susceptible. -/
  ν : Fin n → ℝ
  /-- Birth rates, equal to the natural death rates. -/
  μ : Fin n → ℝ
  /-- The vaccinated fraction of the newborn. -/
  p : Fin n → ℝ
  /-- Additional death rates in stage `A`. -/
  mA : Fin n → ℝ
  /-- Additional death rates in stage `I`. -/
  mI : Fin n → ℝ
  /-- Additional death rates of the immune, the recovered and the vaccinated alike. -/
  mR : Fin n → ℝ

variable {n : ℕ}

namespace Rates

/-- The standing assumptions: no rate is negative, `p i ≤ 1`, `α i` and `δI i + μ i` are positive, and the network is
connected in the sense that an infection can get from every city to every city, directly or through others, by people
in either stage. For one city this means `0 < βA + βI`. `renewal` says that some people become susceptible: immunity
is lost, or there are births and not all newborn are vaccinated. `closed`: without births nobody dies. -/
structure Valid (r : Rates n) : Prop where
  βA_nonneg : ∀ i j, 0 ≤ r.βA i j
  βI_nonneg : ∀ i j, 0 ≤ r.βI i j
  irreducible : (r.βA + r.βI).IsIrreducible
  α_pos : ∀ i, 0 < r.α i
  δA_nonneg : ∀ i, 0 ≤ r.δA i
  δI_nonneg : ∀ i, 0 ≤ r.δI i
  γ_nonneg : ∀ i, 0 ≤ r.γ i
  ν_nonneg : ∀ i, 0 ≤ r.ν i
  μ_nonneg : ∀ i, 0 ≤ r.μ i
  p_nonneg : ∀ i, 0 ≤ r.p i
  p_le_one : ∀ i, r.p i ≤ 1
  mA_nonneg : ∀ i, 0 ≤ r.mA i
  mI_nonneg : ∀ i, 0 ≤ r.mI i
  mR_nonneg : ∀ i, 0 ≤ r.mR i
  leave_I : ∀ i, 0 < r.δI i + r.μ i
  renewal : ∀ i, 0 < r.γ i + r.μ i * (1 - r.p i)
  closed : ∀ i, r.μ i = 0 → r.mA i = 0 ∧ r.mI i = 0 ∧ r.mR i = 0

/-- **The condition on city `i`** for stability and convergence if `1 < R0`. One of three things holds.

* There are no additional deaths.
* Immunity lasts for life.
* People recover from stage `I`, and either the susceptible are not vaccinated, or the immune have at most as high an
  additional death rate as the infected of each of the two stages and one of two inequalities holds. The first one
  holds, for example, if stage `A` lasts on average at least as long as stage `I`, the second one if immunity does. Here
  deaths count as leaving, so this means `α i + δA i + mA i ≤ δI i + mI i` and `γ i + mR i ≤ δI i + mI i`. The first one
  also holds if `δA i ≤ δI i` and `mA i ≤ mI i`, or if `δA i = 0`. For the second one `γ i ≤ δI i` is enough, because
  `mR i ≤ mI i`. -/
def Covered (r : Rates n) (i : Fin n) : Prop :=
  (r.mA i = 0 ∧ r.mI i = 0 ∧ r.mR i = 0) ∨ r.γ i = 0 ∨
    (0 < r.δI i ∧ (r.ν i = 0 ∨ (r.mR i ≤ r.mA i ∧ r.mR i ≤ r.mI i ∧
      (r.δA i * (r.α i + r.δA i + r.mA i) ≤ r.δA i * (r.δI i + r.mI i) + r.α i * r.δI i ∨
        r.δA i * (r.γ i + r.mR i) ≤ r.δA i * (r.δI i + r.mI i) + r.α i * r.δI i))))

/-- The number of susceptible people in city `i` without infection. -/
noncomputable def S₀ (r : Rates n) (i : Fin n) : ℝ :=
  if r.μ i = 0 then r.γ i / (r.γ i + r.ν i)
  else r.μ i * (r.γ i + r.μ i + r.mR i - r.p i * (r.μ i + r.mR i))
    / (r.μ i * (r.γ i + r.μ i + r.mR i) + r.ν i * (r.μ i + r.mR i))

/-- The number of immune people in city `i` without infection, due to vaccination alone. -/
noncomputable def R₀ (r : Rates n) (i : Fin n) : ℝ :=
  (r.μ i * r.p i + r.ν i * r.S₀ i) / (r.γ i + r.μ i + r.mR i)

/-- The next-generation matrix: the expected number of infections in city `i`, where `S₀ i` people are susceptible,
caused by one newly infected person of city `j` during both stages, in the units of the two cities. -/
noncomputable def nextGen (r : Rates n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => r.S₀ i * (r.βA i j / (r.α j + r.δA j + r.μ j + r.mA j)
    + r.βI i j * r.α j / ((r.α j + r.δA j + r.μ j + r.mA j) * (r.δI j + r.μ j + r.mI j)))

/-- The basic reproduction number: the spectral radius of the next-generation matrix. -/
noncomputable def R0 (r : Rates n) : ENNReal :=
  spectralRadius ℂ (r.nextGen.map (algebraMap ℝ ℂ))

/-- New infections in city `i` per susceptible person and unit of time. -/
def force (r : Rates n) (A I : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (r.βA i j * A j + r.βI i j * I j)

/-- Right-hand side of the equation for `S i`, the susceptible of city `i`. -/
def dS (r : Rates n) (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.μ i * (1 - r.p i) - r.force A I i * S i - (r.μ i + r.ν i) * S i + r.γ i * R i

/-- Right-hand side of the equation for `A i`, the first stage of the infection. -/
def dA (r : Rates n) (S A I _R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.force A I i * S i - (r.α i + r.δA i + r.μ i + r.mA i) * A i

/-- Right-hand side of the equation for `I i`, the second stage of the infection. -/
def dI (r : Rates n) (_S A I _R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.α i * A i - (r.δI i + r.μ i + r.mI i) * I i

/-- Right-hand side of the equation for `R i`, the immune. -/
def dR (r : Rates n) (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.μ i * r.p i + r.δA i * A i + r.δI i * I i + r.ν i * S i - (r.γ i + r.μ i + r.mR i) * R i

/-- The functions of time `S A I R` solve the `4 n` equations for all `t ≥ 0`. At `t = 0` the derivative is
one-sided, and values at `t < 0` play no role. -/
def Solves (r : Rates n) (S A I R : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun t => S t i) (r.dS (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => A t i) (r.dA (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => I t i) (r.dI (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun t => R t i) (r.dR (S t) (A t) (I t) (R t) i) (Ici 0) t

/-- Somebody can still infect others: somebody is in stage `A`, or somebody is in stage `I` in a city whose
stage `I` infects people anywhere. -/
def Infectious (r : Rates n) (A I : Fin n → ℝ) : Prop :=
  ∃ i, 0 < A i ∨ (0 < I i ∧ ∃ k, 0 < r.βI k i)

/-- **Admissible states**: no number is negative, and a closed city has the size `1`. A city with births may start with
any size. -/
def Admissible (r : Rates n) (S A I R : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ S i ∧ 0 ≤ A i ∧ 0 ≤ I i ∧ 0 ≤ R i ∧ (r.μ i = 0 → S i + A i + I i + R i = 1)

/-- An equilibrium with infection: an admissible state in which nothing changes and somebody is infected. -/
def Endemic (r : Rates n) (S A I R : Fin n → ℝ) : Prop :=
  r.Admissible S A I R ∧
  (∀ i, r.dS S A I R i = 0 ∧ r.dA S A I R i = 0 ∧ r.dI S A I R i = 0 ∧ r.dR S A I R i = 0) ∧
  ∃ i, A i ≠ 0 ∨ I i ≠ 0

/-- **Stability** of the state `(Sₑ, Aₑ, Iₑ, Rₑ)`: a solution with an admissible start close enough to this state
stays as close to it as desired at all times `t ≥ 0`. -/
def Stable (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → r.Admissible (S 0) (A 0) (I 0) (R 0) →
    (∀ i, |S 0 i - Sₑ i| < η ∧ |A 0 i - Aₑ i| < η ∧ |I 0 i - Iₑ i| < η ∧ |R 0 i - Rₑ i| < η) →
    ∀ t, 0 ≤ t → ∀ i,
      |S t i - Sₑ i| < ε ∧ |A t i - Aₑ i| < ε ∧ |I t i - Iₑ i| < ε ∧ |R t i - Rₑ i| < ε

/-- **Attraction**: every solution with an admissible start and somebody who can still infect others converges to
the state `(Sₑ, Aₑ, Iₑ, Rₑ)`. All starts with only positive numbers are among them, if there is a city. -/
def Attracts (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → r.Admissible (S 0) (A 0) (I 0) (R 0) → r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ)

/-- **The other starts**: every solution with an admissible start and nobody who can still infect others converges to the
state without infection. The starts here and in `Attracts` are together all admissible starts. -/
def Fades (r : Rates n) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → r.Admissible (S 0) (A 0) (I 0) (R 0) → ¬ r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 r.S₀) ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 r.R₀)

/-- **Extinction**: every solution with an admissible start converges to the state without infection. -/
def DiesOut (r : Rates n) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ, r.Solves S A I R → r.Admissible (S 0) (A 0) (I 0) (R 0) →
    Tendsto S atTop (𝓝 r.S₀) ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 r.R₀)

end Rates

/-! ## Translation to the library -/

open SIRS.FatalNetwork (Params State widerFatalTheorem widerExtinctionTheorem unconditionalTheorem)

namespace Rates

/-- The same rates in the letters of the library. -/
def toParams (r : Rates n) : Params (Fin n) :=
  ⟨r.βA, r.βI, r.α, r.δA, r.δI, r.γ, r.ν, r.μ, r.p, r.mA, r.mI, r.mR⟩

theorem Valid.toParams {r : Rates n} (h : r.Valid) : r.toParams.Valid :=
  ⟨h.βA_nonneg, h.βI_nonneg, h.irreducible, h.α_pos, h.δA_nonneg, h.δI_nonneg, h.γ_nonneg, h.ν_nonneg, h.μ_nonneg,
    h.p_nonneg, h.p_le_one, h.mA_nonneg, h.mI_nonneg, h.mR_nonneg, h.leave_I, h.renewal, h.closed⟩

variable {r : Rates n}

/-- `Covered` is the condition of the library. -/
theorem covered_iff {i : Fin n} :
    r.Covered i ↔ r.toParams.CondA i ∨ r.toParams.WiderB i ∨ r.toParams.CondC i :=
  or_congr_right (or_comm.trans (or_congr_left (and_congr_right' (or_congr_right and_assoc.symm))))

/-- The four families of equations are the vector field of the library. -/
theorem field_eq (S A I R : Fin n → ℝ) :
    r.toParams.field (S, A, I, R) = (r.dS S A I R, r.dA S A I R, r.dI S A I R, r.dR S A I R) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · change r.μ i * (1 - r.p i) - r.μ i * S i + r.γ i * R i - r.ν i * S i - S i * r.force A I i = r.dS S A I R i
    simp only [dS]; ring
  · change S i * r.force A I i - _ = r.force A I i * S i - _
    rw [mul_comm]; rfl

/-- The solutions are the same. -/
theorem solves_iff {S A I R : ℝ → Fin n → ℝ} :
    r.Solves S A I R ↔ SIRS.Solves r.toParams.field fun t => (S t, A t, I t, R t) := by
  refine forall₂_congr fun t _ => ?_
  rw [field_eq]
  constructor
  · intro h
    exact (hasDerivWithinAt_pi.2 fun i => (h i).1).prodMk ((hasDerivWithinAt_pi.2 fun i => (h i).2.1).prodMk
      ((hasDerivWithinAt_pi.2 fun i => (h i).2.2.1).prodMk (hasDerivWithinAt_pi.2 fun i => (h i).2.2.2)))
  · intro h i
    exact ⟨hasDerivWithinAt_pi.1 h.fst i, hasDerivWithinAt_pi.1 h.snd.fst i, hasDerivWithinAt_pi.1 h.snd.snd.fst i,
      hasDerivWithinAt_pi.1 h.snd.snd.snd i⟩

/-- The admissible states are the same. -/
theorem admissible_iff {S A I R : Fin n → ℝ} : r.Admissible S A I R ↔ (S, A, I, R) ∈ r.toParams.admissible := Iff.rfl

/-- Among admissible states, the states with somebody who can still infect others are the same. -/
theorem infectious_iff {S A I R : Fin n → ℝ} (h : r.Admissible S A I R) :
    r.Infectious A I ↔ (S, A, I, R) ∈ r.toParams.infected :=
  exists_congr fun i => or_congr ((h i).2.1.lt_iff_ne'.trans Iff.rfl)
    (and_congr_left' ((h i).2.2.1.lt_iff_ne'.trans Iff.rfl))

/-- The equilibria with infection are the same. -/
theorem endemic_iff (hr : r.Valid) {S A I R : Fin n → ℝ} : r.Endemic S A I R ↔
    (S, A, I, R) ∈ r.toParams.admissible ∧ (S, A, I, R) ∈ r.toParams.infected ∧ r.toParams.field (S, A, I, R) = 0 := by
  have h0 : (∀ i, r.dS S A I R i = 0 ∧ r.dA S A I R i = 0 ∧ r.dI S A I R i = 0 ∧ r.dR S A I R i = 0) ↔
      r.toParams.field (S, A, I, R) = 0 := by
    rw [field_eq]
    simp only [forall_and, Prod.ext_iff, funext_iff]
    rfl
  constructor
  · rintro ⟨h1, h2, i, h3⟩
    refine ⟨h1, ⟨i, Or.inl fun h4 => ?_⟩, h0.1 h2⟩
    have h4 : A i = 0 := h4
    have h5 : r.α i * A i - (r.δI i + r.μ i + r.mI i) * I i = 0 := (h2 i).2.2.1
    rw [h4, mul_zero, zero_sub, neg_eq_zero] at h5
    exact h3.elim (fun h => h h4) fun h => h ((mul_eq_zero.1 h5).resolve_left (by
      linarith [hr.leave_I i, hr.mI_nonneg i] : 0 < r.δI i + r.μ i + r.mI i).ne')
  · rintro ⟨h1, ⟨i, h2⟩, h3⟩
    exact ⟨h1, h0.2 h3, i, h2.imp id And.left⟩

theorem dist_lt {s e : State (Fin n)} {η : ℝ} (hη : 0 < η) : dist s e < η ↔
    ∀ i, |s.x i - e.x i| < η ∧ |s.a i - e.a i| < η ∧ |s.y i - e.y i| < η ∧ |s.z i - e.z i| < η := by
  simp only [forall_and]
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hη,
    dist_pi_lt_iff hη, dist_pi_lt_iff hη, dist_pi_lt_iff hη]
  rfl

/-- Stability in the library is stability in the sense of this file. -/
theorem stable_iff {Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ} : r.Stable Sₑ Aₑ Iₑ Rₑ ↔
    SIRS.StableIn r.toParams.field r.toParams.admissible (Sₑ, Aₑ, Iₑ, Rₑ) := by
  constructor
  · intro h ε hε
    obtain ⟨η, hη, h1⟩ := h ε hε
    exact ⟨η, hη, fun u hu h0 hd t ht => (dist_lt hε).2
      (h1 _ _ _ _ (solves_iff.2 hu) (admissible_iff.2 h0) ((dist_lt hη).1 hd) t ht)⟩
  · intro h ε hε
    obtain ⟨η, hη, h1⟩ := h ε hε
    exact ⟨η, hη, fun S A I R hu h0 hd t ht => (dist_lt hε).1
      (h1 _ (solves_iff.1 hu) (admissible_iff.1 h0) ((dist_lt hη).2 hd) t ht)⟩

/-- Convergence in the library is convergence of the four families of functions. -/
theorem tendsto_of_library {S A I R : ℝ → Fin n → ℝ} {Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ}
    (h : Tendsto (fun t => ((S t, A t, I t, R t) : State (Fin n))) atTop (𝓝 (Sₑ, Aₑ, Iₑ, Rₑ))) :
    Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ) := by
  simpa only [nhds_prod_eq, tendsto_prod_iff', Function.comp_def] using h

/-- In an equilibrium with infection people are in all states, and fewer are susceptible than without infection. -/
theorem Endemic.pos (hr : r.Valid) {S A I R : Fin n → ℝ} (h : r.Endemic S A I R) (i : Fin n) :
    0 < S i ∧ S i < r.S₀ i ∧ 0 < A i ∧ 0 < I i ∧
      (0 < r.μ i * r.p i ∨ 0 < r.δA i ∨ 0 < r.δI i ∨ 0 < r.ν i → 0 < R i) := by
  obtain ⟨h1, h2, h3⟩ := (endemic_iff hr).1 h
  have hP := hr.toParams
  have hσ := hP.σ_pos i
  -- the equilibrium as a constant solution in the coordinates of the proof
  have hu : SIRS.Solves r.toParams.toNet.field fun _ => r.toParams.toState (S, A, I, R) := fun t _ => by
    rw [hP.conj.zero h3]; exact hasDerivWithinAt_const _ _ _
  have p1 : 0 < S i := (div_pos_iff_of_pos_right hσ).1
    (hP.toNet_valid.x_pos hu ((hP.conj.adm _).2 h1) one_pos i)
  obtain ⟨p2, p3⟩ := hP.toNet_valid.pos_of_infected hu ((hP.conj.adm _).2 h1) ((hP.conj.inf _).2 h2) one_pos i
  have p2 : 0 < A i := (div_pos_iff_of_pos_right hσ).1 p2
  have p3 : 0 < I i := (div_pos_iff_of_pos_right hσ).1 p3
  obtain ⟨e1, e2, e3, e4⟩ := h.2.1 i
  simp only [dS, dA, dI, dR] at e1 e2 e3 e4
  have q1 := mul_nonneg (hr.δA_nonneg i) p2.le
  have q2 := mul_nonneg (hr.δI_nonneg i) p3.le
  have q3 := mul_nonneg (hr.ν_nonneg i) p1.le
  have q4 := mul_nonneg (hr.μ_nonneg i) (hr.p_nonneg i)
  have k1 := hr.μ_nonneg i
  have k2 := hr.mR_nonneg i
  have k3 := hr.γ_nonneg i
  have k4 := hr.ν_nonneg i
  -- new infections, at least as many as recoveries
  have hJ : 0 < r.force A I i * S i := by
    have : 0 < (r.α i + r.δA i + r.μ i + r.mA i) * A i :=
      mul_pos (by linarith [hr.α_pos i, hr.δA_nonneg i, hr.mA_nonneg i]) p2
    linarith
  have hrec : r.δA i * A i + r.δI i * I i ≤ r.force A I i * S i := by
    linarith [mul_nonneg (add_nonneg k1 (hr.mA_nonneg i)) p2.le, mul_nonneg (add_nonneg k1 (hr.mI_nonneg i)) p3.le]
  refine ⟨p1, ?_, p2, p3, fun hi => lt_of_le_of_ne (h.1 i).2.2.2.1 fun hz => ?_⟩
  · unfold S₀
    split_ifs with hμ
    · have hγ : 0 < r.γ i := by have := hr.renewal i; rwa [hμ, zero_mul, add_zero] at this
      have hsum := (h.1 i).2.2.2.2 hμ
      rw [lt_div_iff₀ (by linarith)]
      rw [hμ] at e1
      have hR : R i = 1 - S i - A i - I i := by linarith
      rw [hR] at e1
      nlinarith [mul_pos hγ p2, mul_pos hγ p3]
    · have hμ : 0 < r.μ i := lt_of_le_of_ne k1 (Ne.symm hμ)
      have he : 0 < r.γ i + r.μ i + r.mR i := by linarith
      rw [lt_div_iff₀ (add_pos_of_pos_of_nonneg (mul_pos hμ he) (mul_nonneg k4 (by linarith)))]
      have j1 := mul_le_mul_of_nonneg_left hrec k3
      have j2 : 0 < (r.μ i + r.mR i) * (r.force A I i * S i) := mul_pos (by linarith) hJ
      linear_combination j1 + j2 - (r.γ i + r.μ i + r.mR i) * e1 - r.γ i * e4
  · rw [← hz] at e4
    rcases hi with hi | hi | hi | hi
    · linarith
    · linarith [mul_pos hi p2]
    · linarith [mul_pos hi p3]
    · linarith [mul_pos hi p1]

end Rates

/-! ## The theorems -/

theorem solutions (r : Rates n) (hr : r.Valid) (s a i q : Fin n → ℝ) (h : r.Admissible s a i q) :
    ∃ S A I R : ℝ → Fin n → ℝ, (S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = q) ∧ r.Solves S A I R ∧
      (∀ t, 0 ≤ t → r.Admissible (S t) (A t) (I t) (R t)) ∧
      ∀ S' A' I' R' : ℝ → Fin n → ℝ, S' 0 = s ∧ A' 0 = a ∧ I' 0 = i ∧ R' 0 = q → r.Solves S' A' I' R' →
        ∀ t, 0 ≤ t → S' t = S t ∧ A' t = A t ∧ I' t = I t ∧ R' t = R t := by
  obtain ⟨u, hu0, hu, hadm, huni⟩ := (unconditionalTheorem n r.toParams hr.toParams).1 (s, a, i, q) h
  refine ⟨fun t => (u t).x, fun t => (u t).a, fun t => (u t).y, fun t => (u t).z,
    by simp only [hu0]; exact ⟨rfl, rfl, rfl, rfl⟩, Rates.solves_iff.2 hu, hadm, ?_⟩
  rintro S' A' I' R' ⟨b1, b2, b3, b4⟩ hS t ht
  have h1 := huni _ (by simp only [b1, b2, b3, b4]) (Rates.solves_iff.1 hS) t ht
  simp only [← h1]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem extinction (r : Rates n) (hr : r.Valid) (hR0 : r.R0 ≤ 1) :
    (∀ S A I R : Fin n → ℝ, ¬ r.Endemic S A I R) ∧
      ((∀ i, r.ν i = 0 ∨ r.γ i = 0 ∨ (r.mR i ≤ r.mA i ∧ r.mR i ≤ r.mI i)) → r.Stable r.S₀ 0 0 r.R₀ ∧ r.DiesOut) := by
  have h1 := ((unconditionalTheorem n r.toParams hr.toParams).2.1 hR0).1
  refine ⟨fun S A I R h => ?_, fun hc => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := (Rates.endemic_iff hr).1 h
    exact h1 _ k1 k2 k3
  · obtain ⟨h3, h4⟩ := widerExtinctionTheorem n r.toParams hr.toParams hR0 hc
    exact ⟨Rates.stable_iff.2 h3, fun S A I R h h0 => Rates.tendsto_of_library (h4 _ (Rates.solves_iff.1 h) h0)⟩

theorem convergence (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0) :
    ¬ r.Stable r.S₀ 0 0 r.R₀ ∧ r.Fades ∧
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧
      (∀ S' A' I' R' : Fin n → ℝ, r.Endemic S' A' I' R' → S' = S ∧ A' = A ∧ I' = I ∧ R' = R) ∧
      (∀ i, 0 < S i ∧ S i < r.S₀ i ∧ 0 < A i ∧ 0 < I i ∧
        (0 < r.μ i * r.p i ∨ 0 < r.δA i ∨ 0 < r.δI i ∨ 0 < r.ν i → 0 < R i)) ∧
      ((∀ i, r.Covered i) → r.Stable S A I R ∧ r.Attracts S A I R) := by
  obtain ⟨⟨e, he, huniq⟩, h1, h2⟩ := (unconditionalTheorem n r.toParams hr.toParams).2.2 hR0
  have ha : r.Endemic e.x e.a e.y e.z := (Rates.endemic_iff hr).2 he
  refine ⟨fun h => h1 (Rates.stable_iff.1 h), fun S A I R h h0 hI => Rates.tendsto_of_library
    (h2 _ (Rates.solves_iff.1 h) h0 fun h3 => hI ((Rates.infectious_iff h0).2 h3)), e.x, e.a, e.y, e.z, ha,
    fun S A I R h => ?_, ha.pos hr, fun hc => ?_⟩
  · have h3 := huniq _ ((Rates.endemic_iff hr).1 h)
    exact ⟨congrArg State.x h3, congrArg State.a h3, congrArg State.y h3, congrArg State.z h3⟩
  · obtain ⟨-, -, e', k1, k2, k3, -, k4, k5⟩ :=
      (widerFatalTheorem n r.toParams hr.toParams fun i => Rates.covered_iff.1 (hc i)).2.2 hR0
    obtain rfl := huniq e' ⟨k1, k2, k3⟩
    exact ⟨Rates.stable_iff.2 k4, fun S A I R h h0 hI => Rates.tendsto_of_library
      (k5 _ (Rates.solves_iff.1 h) h0 ((Rates.infectious_iff h0).1 hI))⟩

theorem not_every_solution_converges : ∃ (n : ℕ) (r : Rates n), r.Valid ∧ 1 < r.R0 ∧
    (∀ i, r.p i = 0 ∧ r.mA i = 0 ∧ r.mI i = 0 ∧ 0 < r.δI i ∧ r.δA i = r.δI i) ∧
    (∀ i, r.Covered i ∨ (0 < r.γ i ∧ 0 < r.ν i ∧ 0 < r.mR i)) ∧
    ∃ S A I R : ℝ → Fin n → ℝ, r.Solves S A I R ∧ r.Admissible (S 0) (A 0) (I 0) (R 0) ∧
      r.Infectious (A 0) (I 0) ∧ ∀ Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ,
        ¬ (Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ)) := by
  obtain ⟨n, P, hP, hR, hr, -, hk, u, hu, h0, hI, hn⟩ := SIRS.FatalNetwork.Counterexample.counterexample
  let r : Rates n := ⟨P.WA, P.WI, P.α, P.κ, P.γ, P.δ, P.ν, P.μ, P.p, P.dA, P.dY, P.dZ⟩
  have ha : r.Admissible (u 0).x (u 0).a (u 0).y (u 0).z := h0
  refine ⟨n, r, ⟨hP.WA_nonneg, hP.WI_nonneg, hP.irreducible, hP.α_pos, hP.κ_nonneg, hP.γ_nonneg, hP.δ_nonneg,
    hP.ν_nonneg, hP.μ_nonneg, hP.p_nonneg, hP.p_le_one, hP.dA_nonneg, hP.dY_nonneg, hP.dZ_nonneg, hP.γμ_pos,
    hP.δμ_pos, hP.closed⟩, hR, fun i => ⟨(hr i).2.1, (hr i).2.2.1, (hr i).2.2.2.1, (hr i).2.2.2.2⟩,
    fun i => (hk i).elim Or.inr fun h => Or.inl (Or.inr (Or.inl h.1)), fun t => (u t).x, fun t => (u t).a,
    fun t => (u t).y, fun t => (u t).z, Rates.solves_iff.2 hu, ha, (Rates.infectious_iff ha).2 hI, ?_⟩
  rintro Sₑ Aₑ Iₑ Rₑ ⟨h1, h2, h3, h4⟩
  exact hn (Sₑ, Aₑ, Iₑ, Rₑ) (h1.prodMk_nhds (h2.prodMk_nhds (h3.prodMk_nhds h4)))

end NetworkSAIRS
