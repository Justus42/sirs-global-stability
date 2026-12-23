module

public import SIRS.VaccinatedNetwork.Main

/-!
# The proofs for `ChallengeNetworkSAIRS.lean`

The proof development is the folder `SIRS/VaccinatedNetwork/` of this project. It proves the main theorem in other
letters and for the fractions `a`, `y`, `z` (here `A`, `I`, `R`), with `x = 1 - a - y - z` (here `S`):
`VaccinatedNetwork.networkTheorem` and `VaccinatedNetwork.ratesTheorem`. This file repeats the definitions of
`ChallengeNetworkSAIRS.lean` word for word, translates, and derives the two simple cases.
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
  /-- Rates at which immunity is lost. -/
  γ : Fin n → ℝ
  /-- Vaccination rates of the susceptible. -/
  ν : Fin n → ℝ
  /-- Birth rates, equal to the death rates. -/
  μ : Fin n → ℝ

variable {n : ℕ}

namespace Rates

/-- The standing assumptions: no rate is negative, `α i`, `γ i` and `δI i + μ i` are positive, and the network
is connected in the sense that an infection can get from every city to every city, directly or through others,
by people in either stage. For one city this means `0 < βA + βI`. -/
structure Valid (r : Rates n) : Prop where
  βA_nonneg : ∀ i j, 0 ≤ r.βA i j
  βI_nonneg : ∀ i j, 0 ≤ r.βI i j
  irreducible : (r.βA + r.βI).IsIrreducible
  α_pos : ∀ i, 0 < r.α i
  δA_nonneg : ∀ i, 0 ≤ r.δA i
  δI_nonneg : ∀ i, 0 ≤ r.δI i
  γ_pos : ∀ i, 0 < r.γ i
  ν_nonneg : ∀ i, 0 ≤ r.ν i
  μ_nonneg : ∀ i, 0 ≤ r.μ i
  leave_I : ∀ i, 0 < r.δI i + r.μ i

/-- The fraction of susceptible people in city `i` without infection. -/
noncomputable def S₀ (r : Rates n) (i : Fin n) : ℝ :=
  (r.γ i + r.μ i) / (r.γ i + r.μ i + r.ν i)

/-- The next-generation matrix: the expected number of infections in city `i`, where the fraction `S₀ i` is
susceptible, caused by one newly infected person of city `j` during both stages. -/
noncomputable def nextGen (r : Rates n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => r.S₀ i * (r.βA i j / (r.α j + r.δA j + r.μ j)
    + r.βI i j * r.α j / ((r.α j + r.δA j + r.μ j) * (r.δI j + r.μ j)))

/-- The basic reproduction number: the spectral radius of the next-generation matrix. -/
noncomputable def R0 (r : Rates n) : ENNReal :=
  spectralRadius ℂ (r.nextGen.map (algebraMap ℝ ℂ))

/-- New infections in city `i` per susceptible person and unit of time. -/
def force (r : Rates n) (A I : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (r.βA i j * A j + r.βI i j * I j)

/-- Right-hand side of the equation for `S i`, the susceptible of city `i`. -/
def dS (r : Rates n) (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.μ i - r.force A I i * S i - (r.μ i + r.ν i) * S i + r.γ i * R i

/-- Right-hand side of the equation for `A i`, the first stage of the infection. -/
def dA (r : Rates n) (S A I _R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.force A I i * S i - (r.α i + r.δA i + r.μ i) * A i

/-- Right-hand side of the equation for `I i`, the second stage of the infection. -/
def dI (r : Rates n) (_S A I _R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.α i * A i - (r.δI i + r.μ i) * I i

/-- Right-hand side of the equation for `R i`, the immune. -/
def dR (r : Rates n) (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.δA i * A i + r.δI i * I i + r.ν i * S i - (r.γ i + r.μ i) * R i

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

end Rates

/-- The set `Γ̄` of the paper: in every city four fractions, none negative, with sum `1`. -/
def Admissible (S A I R : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ S i ∧ 0 ≤ A i ∧ 0 ≤ I i ∧ 0 ≤ R i ∧ S i + A i + I i + R i = 1

namespace Rates

/-- An equilibrium with infection: an admissible state in which nothing changes and somebody is infected. -/
def Endemic (r : Rates n) (S A I R : Fin n → ℝ) : Prop :=
  Admissible S A I R ∧
  (∀ i, r.dS S A I R i = 0 ∧ r.dA S A I R i = 0 ∧ r.dI S A I R i = 0 ∧ r.dR S A I R i = 0) ∧
  ∃ i, A i ≠ 0 ∨ I i ≠ 0

/-- **Stability** of the state `(Sₑ, Aₑ, Iₑ, Rₑ)`: a solution that starts in `Γ̄` close enough to this state
stays as close to it as desired at all times `t ≥ 0`. -/
def Stable (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) →
    (∀ i, |S 0 i - Sₑ i| < η ∧ |A 0 i - Aₑ i| < η ∧ |I 0 i - Iₑ i| < η ∧ |R 0 i - Rₑ i| < η) →
    ∀ t, 0 ≤ t → ∀ i,
      |S t i - Sₑ i| < ε ∧ |A t i - Aₑ i| < ε ∧ |I t i - Iₑ i| < ε ∧ |R t i - Rₑ i| < ε

/-- **Attraction**: every solution that starts in `Γ̄` with somebody who can still infect others converges to
the state `(Sₑ, Aₑ, Iₑ, Rₑ)`. All starts in the interior of `Γ̄` are among them, if there is a city. -/
def Attracts (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) → r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ)

/-- **Global stability**: the state is the only equilibrium with infection, it is stable, and every solution
that starts with somebody who can still infect others converges to it. -/
def GloballyStable (r : Rates n) (Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ) : Prop :=
  (∀ S A I R : Fin n → ℝ, r.Endemic S A I R → S = Sₑ ∧ A = Aₑ ∧ I = Iₑ ∧ R = Rₑ) ∧
  r.Stable Sₑ Aₑ Iₑ Rₑ ∧ r.Attracts Sₑ Aₑ Iₑ Rₑ

/-! ## The conditions -/

/-- `1 / ω i` is the mean duration of an infection in city `i`: `1 / (α + δA + μ)` in stage `A`, and then, with
probability `α / (α + δA + μ)`, on average `1 / (δI + μ)` in stage `I`. People who die are included. -/
noncomputable def ω (r : Rates n) (i : Fin n) : ℝ :=
  (r.δI i + r.μ i) * (r.α i + r.δA i + r.μ i) / (r.α i + r.δI i + r.μ i)

/-- The number `Λ i` measures how much the recovery rates differ and how fast immunity is lost. -/
noncomputable def Λ (r : Rates n) (i : Fin n) : ℝ :=
  r.γ i * (r.δI i - r.δA i) / (r.ω i * min (r.α i + r.δA i + r.μ i) (r.δI i + r.μ i))

/-- **Condition (d).** Recovery from stage `I` is at least as fast as from stage `A`, and `Λ i ≤ 1`. If
vaccination and deaths together are faster than `ω i`, immunity must also last at least as long as an infection,
on average. -/
def CondD (r : Rates n) (i : Fin n) : Prop :=
  r.δA i ≤ r.δI i ∧
  r.γ i * (r.δI i - r.δA i) ≤ r.ω i * min (r.α i + r.δA i + r.μ i) (r.δI i + r.μ i) ∧
  (r.ω i < r.ν i + r.μ i → r.γ i ≤ r.ω i)

/-- An auxiliary number for condition (e). -/
noncomputable def m (r : Rates n) (i : Fin n) (ξ : ℝ) : ℝ :=
  (r.ν i + r.μ i) * (r.ω i + r.γ i) * ξ / (r.ω i * (r.ν i + r.μ i + r.γ i) * (1 - ξ))

/-- Another auxiliary number for condition (e). -/
noncomputable def Ξ (r : Rates n) (i : Fin n) (ξ : ℝ) : ℝ :=
  r.Λ i ^ 2 * (1 - ξ) / (1 + r.γ i / r.ω i) ^ 2

/-- **Condition (e)**, for vaccination and deaths together not faster than `ω i`. It allows shorter immunity than
(d). Here `ξ` is `S i / S₀ i` at the equilibrium with infection, so (e) depends on the whole network. -/
def CondE (r : Rates n) (i : Fin n) (ξ : ℝ) : Prop :=
  r.δA i ≤ r.δI i ∧ r.ν i + r.μ i ≤ r.ω i ∧
  r.Ξ i ξ ≤ 2 - (1 + r.m i ξ) * (1 - ξ) ∧
  r.Λ i * r.γ i * ξ / (r.ν i + r.μ i + r.γ i)
    ≤ r.γ i / r.ω i * ((1 + r.m i ξ) * (1 - ξ)) + √((1 + 2 * r.m i ξ) * (1 - r.Ξ i ξ / 2))

/-- **Condition (e')**, a version of (e) that involves only the rates of city `i`. -/
def CondE' (r : Rates n) (i : Fin n) : Prop :=
  r.δA i ≤ r.δI i ∧ r.ν i + r.μ i ≤ r.ω i ∧ r.Λ i ≤ 1 + r.γ i / r.ω i ∧
  r.γ i ^ 2 * (r.ω i + r.γ i) ≤ 4 * r.ω i * (r.ν i + r.μ i) * (r.ν i + r.μ i + r.γ i)

end Rates

/-! ## Translation to the library -/

open SIRS.VaccinatedNetwork (Params networkTheorem ratesTheorem)
open SIRS.Latency (admissible State)

namespace Rates

/-- The same rates in the letters of the library. -/
def toParams (r : Rates n) : Params (Fin n) := ⟨⟨r.βA, r.βI, r.α, r.δA, r.δI, r.γ, r.μ⟩, r.ν⟩

theorem Valid.toParams {r : Rates n} (h : r.Valid) : r.toParams.Valid :=
  ⟨h.βA_nonneg, h.βI_nonneg, h.irreducible, h.α_pos, h.δA_nonneg, h.δI_nonneg, h.γ_pos, h.ν_nonneg,
    h.μ_nonneg, h.leave_I⟩

variable {r : Rates n} {S A I R : ℝ → Fin n → ℝ}

/-- The sum of the fractions stays `1` in every city. -/
theorem Solves.sum_eq (h : r.Solves S A I R) (h0 : Admissible (S 0) (A 0) (I 0) (R 0)) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : S t i + A t i + I t i + R t i = 1 := by
  let g : ℝ → ℝ := fun t => (S t i + A t i + I t i + R t i - 1) * Real.exp (r.μ i * t)
  have hg : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) x := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := h x hx i
    have he : HasDerivWithinAt (fun t => Real.exp (r.μ i * t)) (Real.exp (r.μ i * x) * r.μ i) (Ici 0) x := by
      simpa using ((hasDerivAt_id x).const_mul (r.μ i)).exp.hasDerivWithinAt
    exact ((((h1.add h2).add h3).add h4).sub_const 1 |>.mul he).congr_deriv (by
      simp only [Pi.add_apply, dS, dA, dI, dR]; ring)
  have h1 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
    (fun _ _ => by simp) (mem_Ici.2 le_rfl) (mem_Ici.2 ht)
  have h2 : g 0 = 0 := by simp [g, (h0 i).2.2.2.2]
  rw [zero_mul, norm_le_zero_iff, h2, sub_zero] at h1
  linarith [(mul_eq_zero.1 h1).resolve_right (Real.exp_pos _).ne']

theorem Solves.x_eq (h : r.Solves S A I R) (h0 : Admissible (S 0) (A 0) (I 0) (R 0)) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : State.x (A t, I t, R t) i = S t i := by
  change 1 - A t i - I t i - R t i = S t i
  linarith [h.sum_eq h0 ht i]

/-- A solution of the four families of equations gives a solution in the library. -/
theorem Solves.toLibrary (h : r.Solves S A I R) (h0 : Admissible (S 0) (A 0) (I 0) (R 0)) :
    SIRS.Solves r.toParams.field fun t => (A t, I t, R t) := by
  intro t ht
  have hx := h.x_eq h0 ht
  refine (hasDerivWithinAt_pi.2 fun i => ?_).prodMk
    ((hasDerivWithinAt_pi.2 fun i => ?_).prodMk (hasDerivWithinAt_pi.2 fun i => ?_))
  · refine (h t ht i).2.1.congr_deriv ?_
    change r.force (A t) (I t) i * S t i - _ = State.x (A t, I t, R t) i * r.force (A t) (I t) i - _
    rw [hx, mul_comm]; rfl
  · exact (h t ht i).2.2.1
  · refine (h t ht i).2.2.2.congr_deriv ?_
    change _ = r.δA i * A t i + r.δI i * I t i + r.ν i * State.x (A t, I t, R t) i - (r.γ i + r.μ i) * R t i
    rw [hx]; rfl

/-- A solution in the library gives a solution of the four families of equations. -/
theorem solves_of_library {u : ℝ → State (Fin n)} (h : SIRS.Solves r.toParams.field u) :
    r.Solves (fun t => (u t).x) (fun t => (u t).a) (fun t => (u t).y) fun t => (u t).z := by
  intro t ht i
  have hx := State.hasDerivWithinAt_x (h t ht) i
  have ha := State.hasDerivWithinAt_a (h t ht) i
  have hy := State.hasDerivWithinAt_y (h t ht) i
  have hz := State.hasDerivWithinAt_z (h t ht) i
  refine ⟨hx.congr_deriv ?_, ha.congr_deriv ?_, hy.congr_deriv ?_, hz.congr_deriv ?_⟩
  · refine (Params.dx_eq r.toParams (u t) i).trans ?_
    change r.μ i * (1 - (u t).x i) + r.γ i * (u t).z i - r.ν i * (u t).x i
      - (u t).x i * r.force (u t).a (u t).y i = r.μ i - r.force (u t).a (u t).y i * (u t).x i
        - (r.μ i + r.ν i) * (u t).x i + r.γ i * (u t).z i
    ring
  · change (u t).x i * r.force (u t).a (u t).y i - _ = r.force (u t).a (u t).y i * (u t).x i - _
    rw [mul_comm]; rfl
  · rfl
  · rfl

end Rates

/-- An admissible state in the library. -/
theorem Admissible.toLibrary {S A I R : Fin n → ℝ} (h : Admissible S A I R) :
    ((A, I, R) : State (Fin n)) ∈ admissible (Fin n) ∧ State.x (A, I, R) = S := by
  have hx : ∀ i, State.x (A, I, R) i = S i := fun i => by
    change 1 - A i - I i - R i = S i
    linarith [(h i).2.2.2.2]
  exact ⟨fun i => ⟨(hx i).symm ▸ (h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2.1⟩, funext hx⟩

theorem admissible_of_library {s : State (Fin n)} (h : s ∈ admissible (Fin n)) :
    Admissible s.x s.a s.y s.z :=
  fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2, s.sum_eq_one i⟩

namespace Rates

variable {r : Rates n}

theorem Endemic.toLibrary (hr : r.Valid) {S A I R : Fin n → ℝ} (h : r.Endemic S A I R) :
    r.toParams.IsEndemic (A, I, R) := by
  obtain ⟨h1, h2, i₀, h3⟩ := h
  obtain ⟨g1, g2⟩ := h1.toLibrary
  refine ⟨g1, ⟨i₀, Or.inl fun h4 => ?_⟩, (Params.Valid.field_eq_zero_iff).2 fun i => ?_⟩
  · have h4 : A i₀ = 0 := h4
    have h5 : r.α i₀ * A i₀ - (r.δI i₀ + r.μ i₀) * I i₀ = 0 := (h2 i₀).2.2.1
    rw [h4, mul_zero, zero_sub, neg_eq_zero] at h5
    exact h3.elim (fun h => h h4) fun h => h ((mul_eq_zero.1 h5).resolve_left (hr.leave_I i₀).ne')
  · obtain ⟨-, k2, k3, k4⟩ := h2 i
    simp only [dA, dI, dR] at k2 k3 k4
    rw [g2]
    change S i * r.force A I i = (r.α i + r.δA i + r.μ i) * A i ∧ r.α i * A i = (r.δI i + r.μ i) * I i ∧
      r.δA i * A i + r.δI i * I i + r.ν i * S i = (r.γ i + r.μ i) * R i
    exact ⟨by linarith, by linarith, by linarith⟩

theorem endemic_of_library {e : State (Fin n)} (h : r.toParams.IsEndemic e) :
    r.Endemic e.x e.a e.y e.z := by
  refine ⟨admissible_of_library h.1, fun i => ?_, h.2.1.imp fun i h => h.imp id fun h => h.1⟩
  obtain ⟨h1, h2, h3⟩ := (Params.Valid.field_eq_zero_iff).1 h.2.2 i
  change e.x i * r.force e.a e.y i = (r.α i + r.δA i + r.μ i) * e.a i at h1
  change r.α i * e.a i = (r.δI i + r.μ i) * e.y i at h2
  change r.δA i * e.a i + r.δI i * e.y i + r.ν i * e.x i = (r.γ i + r.μ i) * e.z i at h3
  have h4 := e.sum_eq_one i
  simp only [dS, dA, dI, dR]
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  linear_combination -h1 - h2 - h3 - r.μ i * h4

theorem dist_lt {s e : State (Fin n)} {η : ℝ} (hη : 0 < η) : dist s e < η ↔
    (∀ i, |s.a i - e.a i| < η) ∧ (∀ i, |s.y i - e.y i| < η) ∧ ∀ i, |s.z i - e.z i| < η := by
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hη, dist_pi_lt_iff hη,
    dist_pi_lt_iff hη]
  rfl

/-- Global stability in the library gives global stability in the sense of this file. -/
theorem globallyStable_of_library (hr : r.Valid) {Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ} (he : r.Endemic Sₑ Aₑ Iₑ Rₑ)
    (h : r.toParams.GloballyStable (Aₑ, Iₑ, Rₑ)) : r.GloballyStable Sₑ Aₑ Iₑ Rₑ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hS := he.1.toLibrary.2
  have hSi : ∀ i, Sₑ i + Aₑ i + Iₑ i + Rₑ i = 1 := fun i => (he.1 i).2.2.2.2
  refine ⟨fun S A I R h => ?_, fun ε hε => ?_, fun S A I R h h0 hI => ?_⟩
  · have h4 := h1 _ (h.toLibrary hr)
    have h5 : S = Sₑ := by rw [← h.1.toLibrary.2, ← hS, h4]
    simp only [Prod.mk.injEq] at h4
    exact ⟨h5, h4⟩
  · obtain ⟨η, hη, h4⟩ := h2 (ε / 3) (by positivity)
    refine ⟨η, hη, fun S A I R h h0 hd t ht i => ?_⟩
    obtain ⟨a1, a2, a3⟩ := (dist_lt (by positivity)).1 (h4 _ (h.toLibrary h0) h0.toLibrary.1
      ((dist_lt hη).2 ⟨fun i => (hd i).2.1, fun i => (hd i).2.2.1, fun i => (hd i).2.2.2⟩) t ht)
    have a1 : |A t i - Aₑ i| < ε / 3 := a1 i
    have a2 : |I t i - Iₑ i| < ε / 3 := a2 i
    have a3 : |R t i - Rₑ i| < ε / 3 := a3 i
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    have a4 := h.sum_eq h0 ht i
    have a5 := hSi i
    rw [abs_lt] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · have h4 := h3 _ (h.toLibrary h0) h0.toLibrary.1
      (hI.imp fun i h => h.imp (fun h => h.ne') fun h => ⟨h.1.ne', h.2⟩)
    have b1 : Tendsto A atTop (𝓝 Aₑ) := (continuous_fst.tendsto _).comp h4
    have b2 : Tendsto I atTop (𝓝 Iₑ) := ((continuous_fst.comp continuous_snd).tendsto _).comp h4
    have b3 : Tendsto R atTop (𝓝 Rₑ) := ((continuous_snd.comp continuous_snd).tendsto _).comp h4
    refine ⟨tendsto_pi_nhds.2 fun i => ?_, b1, b2, b3⟩
    have b4 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pi_nhds.1 b1 i)).sub
      (tendsto_pi_nhds.1 b2 i)).sub (tendsto_pi_nhds.1 b3 i)
    rw [show 1 - Aₑ i - Iₑ i - Rₑ i = Sₑ i by linarith [hSi i]] at b4
    refine b4.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    linarith [h.sum_eq h0 ht i]

/-- Immunity at least as long as an infection gives (d). -/
theorem Valid.condD_of_long_immunity (hr : r.Valid) {i : Fin n}
    (h : r.γ i ≤ r.ω i ∧ r.δA i ≤ r.δI i ∧ r.δI i ≤ r.α i + 2 * r.δA i + r.μ i) : r.CondD i := by
  refine ⟨h.2.1, mul_le_mul h.1 (le_min ?_ ?_) (by linarith) ((hr.γ_pos i).le.trans h.1), fun _ => h.1⟩
  · linarith [h.2.2]
  · linarith [hr.δA_nonneg i, hr.μ_nonneg i]

/-- Equal recovery rates and vaccination not faster than recovery give (d). -/
theorem Valid.condD_of_equal_recovery (hr : r.Valid) {i : Fin n} (h : r.δA i = r.δI i ∧ r.ν i ≤ r.δI i) :
    r.CondD i := by
  have h1 := hr.leave_I i
  have h2 := hr.α_pos i
  have h3 : 0 < r.α i + r.δI i + r.μ i := by linarith
  have hω : r.ω i = r.δI i + r.μ i := by rw [ω, h.1, mul_div_assoc, div_self h3.ne', mul_one]
  refine ⟨h.1.le, ?_, fun h4 => ?_⟩
  · rw [hω, h.1, sub_self, mul_zero]
    exact mul_nonneg h1.le (le_min h3.le h1.le)
  · rw [hω] at h4; linarith [h.2]

end Rates

/-! ## The theorems -/

theorem solutions (r : Rates n) (hr : r.Valid) (s a i q : Fin n → ℝ) (h : Admissible s a i q) :
    ∃ S A I R : ℝ → Fin n → ℝ, (S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = q) ∧ r.Solves S A I R ∧
      (∀ t, 0 ≤ t → Admissible (S t) (A t) (I t) (R t)) ∧
      ∀ S' A' I' R' : ℝ → Fin n → ℝ, S' 0 = s ∧ A' 0 = a ∧ I' 0 = i ∧ R' 0 = q → r.Solves S' A' I' R' →
        ∀ t, 0 ≤ t → S' t = S t ∧ A' t = A t ∧ I' t = I t ∧ R' t = R t := by
  obtain ⟨g1, g2⟩ := h.toLibrary
  obtain ⟨u, hu0, hu, hadm, huni⟩ := (networkTheorem n r.toParams hr.toParams).1 _ g1
  refine ⟨fun t => (u t).x, fun t => (u t).a, fun t => (u t).y, fun t => (u t).z,
    ⟨by simpa only [hu0] using g2, by simp only [hu0]; rfl, by simp only [hu0]; rfl, by simp only [hu0]; rfl⟩,
    Rates.solves_of_library hu, fun t ht => admissible_of_library (hadm t ht), ?_⟩
  rintro S' A' I' R' ⟨b1, b2, b3, b4⟩ hS t ht
  have h0 : Admissible (S' 0) (A' 0) (I' 0) (R' 0) := by rw [b1, b2, b3, b4]; exact h
  have h1 := huni _ (by simp only [b2, b3, b4]) (hS.toLibrary h0) t ht
  simp only [← h1]
  exact ⟨funext fun i => (hS.x_eq h0 ht i).symm, rfl, rfl, rfl⟩

theorem globallyStable (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0) :
    (∃ S A I R : Fin n → ℝ, r.Endemic S A I R) ∧
    ∀ S A I R : Fin n → ℝ, r.Endemic S A I R →
      (∀ i, 0 < S i ∧ S i < r.S₀ i ∧ 0 < A i ∧ 0 < I i ∧
        (0 < r.δA i ∨ 0 < r.δI i ∨ 0 < r.ν i → 0 < R i)) ∧
      ((∀ i, r.CondD i ∨ r.CondE i (S i / r.S₀ i)) → r.GloballyStable S A I R) := by
  have hP := hr.toParams
  obtain ⟨⟨e, he⟩, h2⟩ := (networkTheorem n r.toParams hP).2 hR0
  refine ⟨⟨_, _, _, _, Rates.endemic_of_library he⟩, fun S A I R h => ?_⟩
  have h3 := h.toLibrary hr
  have h4 := h.1.toLibrary.2
  refine ⟨fun i => ?_, fun hC => Rates.globallyStable_of_library hr h (h2 _ h3 fun i => ?_)⟩
  · obtain ⟨p1, p2, p3, -⟩ := hP.endemic_mem_domain h3 i
    have p4 := hP.x_lt_x₀ h3 i
    rw [h4] at p1 p4
    refine ⟨p1, p4, p2, p3, fun hi => lt_of_le_of_ne (h.1 i).2.2.2.1 fun hz => ?_⟩
    have p2 : 0 < A i := p2
    have p3 : 0 < I i := p3
    have h5 := (h.2.1 i).2.2.2
    simp only [Rates.dR, ← hz] at h5
    have q1 := mul_nonneg (hr.δA_nonneg i) p2.le
    have q2 := mul_nonneg (hr.δI_nonneg i) p3.le
    have q3 := mul_nonneg (hr.ν_nonneg i) p1.le
    rcases hi with hi | hi | hi
    · linarith [mul_pos hi p2]
    · linarith [mul_pos hi p3]
    · linarith [mul_pos hi p1]
  · rw [h4]; exact hC i

theorem globallyStable_of_rates (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0)
    (h : ∀ i, r.CondD i ∨ r.CondE' i) :
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧ r.GloballyStable S A I R := by
  obtain ⟨e, he, h1⟩ := ratesTheorem n r.toParams hr.toParams h hR0
  have h2 := Rates.endemic_of_library he
  exact ⟨_, _, _, _, h2, Rates.globallyStable_of_library hr h2 h1⟩

theorem globallyStable_of_long_immunity (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0)
    (h : ∀ i, r.γ i ≤ r.ω i ∧ r.δA i ≤ r.δI i ∧ r.δI i ≤ r.α i + 2 * r.δA i + r.μ i) :
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧ r.GloballyStable S A I R := by
  exact globallyStable_of_rates r hr hR0 fun i => Or.inl (hr.condD_of_long_immunity (h i))

theorem globallyStable_of_equal_recovery (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0)
    (h : ∀ i, r.δA i = r.δI i ∧ r.ν i ≤ r.δI i) :
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧ r.GloballyStable S A I R := by
  exact globallyStable_of_rates r hr hR0 fun i => Or.inl (hr.condD_of_equal_recovery (h i))

end NetworkSAIRS
