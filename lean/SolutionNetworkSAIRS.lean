module

public import SIRS.VaccinatedNetwork.GeneralMain

/-!
# The proofs for `ChallengeNetworkSAIRS.lean`

The proof development is the folder `SIRS/VaccinatedNetwork/` of this project. It proves the threshold theorem in other
letters and for the fractions `a`, `y`, `z` (here `A`, `I`, `R`), with `x = 1 - a - y - z` (here `S`):
`VaccinatedNetwork.everyNetworkTheorem`. This file repeats the definitions of
`ChallengeNetworkSAIRS.lean` word for word and translates.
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
  /-- Birth rates, equal to the death rates. -/
  μ : Fin n → ℝ

variable {n : ℕ}

namespace Rates

/-- The standing assumptions: no rate is negative, `α i`, `δI i + μ i` and `γ i + μ i` are positive, and the network
is connected in the sense that an infection can get from every city to every city, directly or through others,
by people in either stage. For one city this means `0 < βA + βI`. Lifelong immunity, `γ i = 0`, is allowed if there are
births, `0 < μ i`. -/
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
  leave_I : ∀ i, 0 < r.δI i + r.μ i
  leave_R : ∀ i, 0 < r.γ i + r.μ i

/-- The fraction of susceptible people in city `i` without infection. -/
noncomputable def S₀ (r : Rates n) (i : Fin n) : ℝ :=
  (r.γ i + r.μ i) / (r.γ i + r.μ i + r.ν i)

/-- The fraction of immune people in city `i` without infection, due to vaccination alone. -/
noncomputable def R₀ (r : Rates n) (i : Fin n) : ℝ :=
  r.ν i / (r.γ i + r.μ i + r.ν i)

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

/-- **The other starts**: every solution that starts in `Γ̄` with nobody who can still infect others converges to the
state without infection. The starts here and in `Attracts` are together all starts in `Γ̄`. -/
def Fades (r : Rates n) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ,
    r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) → ¬ r.Infectious (A 0) (I 0) →
    Tendsto S atTop (𝓝 r.S₀) ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 r.R₀)

/-- **Extinction**: every solution that starts in `Γ̄` converges to the state without infection. -/
def DiesOut (r : Rates n) : Prop :=
  ∀ S A I R : ℝ → Fin n → ℝ, r.Solves S A I R → Admissible (S 0) (A 0) (I 0) (R 0) →
    Tendsto S atTop (𝓝 r.S₀) ∧ Tendsto A atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 r.R₀)

end Rates

/-! ## Translation to the library -/

open SIRS.VaccinatedNetwork (Params everyNetworkTheorem)
open SIRS.Latency (admissible State)

namespace Rates

/-- The same rates in the letters of the library. -/
def toParams (r : Rates n) : Params (Fin n) := ⟨⟨r.βA, r.βI, r.α, r.δA, r.δI, r.γ, r.μ⟩, r.ν⟩

theorem Valid.toParams {r : Rates n} (h : r.Valid) : r.toParams.Basic :=
  ⟨h.βA_nonneg, h.βI_nonneg, h.irreducible, h.α_pos, h.δA_nonneg, h.δI_nonneg, h.γ_nonneg, h.ν_nonneg,
    h.μ_nonneg, h.leave_I, h.leave_R⟩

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
  refine ⟨g1, ⟨i₀, Or.inl fun h4 => ?_⟩, (Params.Basic.field_eq_zero_iff).2 fun i => ?_⟩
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
  obtain ⟨h1, h2, h3⟩ := (Params.Basic.field_eq_zero_iff).1 h.2.2 i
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

/-- Stability in the library is stability in the sense of this file. -/
theorem stable_iff {Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ} (he : Admissible Sₑ Aₑ Iₑ Rₑ) :
    r.Stable Sₑ Aₑ Iₑ Rₑ ↔ SIRS.StableIn r.toParams.field (admissible (Fin n)) (Aₑ, Iₑ, Rₑ) := by
  have hSi : ∀ i, Sₑ i + Aₑ i + Iₑ i + Rₑ i = 1 := fun i => (he i).2.2.2.2
  refine ⟨fun h2 ε hε => ?_, fun h2 ε hε => ?_⟩
  · obtain ⟨η, hη, h4⟩ := h2 ε hε
    refine ⟨η / 3, by positivity, fun u hu h0 hd t ht => ?_⟩
    obtain ⟨a1, a2, a3⟩ := (dist_lt (by positivity)).1 hd
    refine (dist_lt hε).2 ?_
    have h5 := h4 _ _ _ _ (solves_of_library hu) (admissible_of_library h0) (fun i => ?_) t ht
    · exact ⟨fun i => (h5 i).2.1, fun i => (h5 i).2.2.1, fun i => (h5 i).2.2.2⟩
    have a1 : |(u 0).a i - Aₑ i| < η / 3 := a1 i
    have a2 : |(u 0).y i - Iₑ i| < η / 3 := a2 i
    have a3 : |(u 0).z i - Rₑ i| < η / 3 := a3 i
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    have a4 := (u 0).sum_eq_one i
    have a5 := hSi i
    rw [abs_lt] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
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

/-- Convergence in the library gives convergence of the four families of functions. -/
theorem tendsto_of_library {S A I R : ℝ → Fin n → ℝ} {Sₑ Aₑ Iₑ Rₑ : Fin n → ℝ} (he : Admissible Sₑ Aₑ Iₑ Rₑ)
    (h : r.Solves S A I R) (h0 : Admissible (S 0) (A 0) (I 0) (R 0))
    (h4 : Tendsto (fun t => ((A t, I t, R t) : State (Fin n))) atTop (𝓝 (Aₑ, Iₑ, Rₑ))) :
    Tendsto S atTop (𝓝 Sₑ) ∧ Tendsto A atTop (𝓝 Aₑ) ∧ Tendsto I atTop (𝓝 Iₑ) ∧ Tendsto R atTop (𝓝 Rₑ) := by
  have b1 : Tendsto A atTop (𝓝 Aₑ) := (continuous_fst.tendsto _).comp h4
  have b2 : Tendsto I atTop (𝓝 Iₑ) := ((continuous_fst.comp continuous_snd).tendsto _).comp h4
  have b3 : Tendsto R atTop (𝓝 Rₑ) := ((continuous_snd.comp continuous_snd).tendsto _).comp h4
  refine ⟨tendsto_pi_nhds.2 fun i => ?_, b1, b2, b3⟩
  have b4 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pi_nhds.1 b1 i)).sub
    (tendsto_pi_nhds.1 b2 i)).sub (tendsto_pi_nhds.1 b3 i)
  rw [show 1 - Aₑ i - Iₑ i - Rₑ i = Sₑ i by linarith [(he i).2.2.2.2]] at b4
  refine b4.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  linarith [h.sum_eq h0 ht i]

/-- The state without infection is admissible. -/
theorem Valid.free_admissible (hr : r.Valid) : Admissible r.S₀ 0 0 r.R₀ := fun i => by
  have h1 := hr.leave_R i
  have h2 := hr.ν_nonneg i
  have h3 : 0 < r.γ i + r.μ i + r.ν i := by linarith
  refine ⟨(div_pos h1 h3).le, le_rfl, le_rfl, div_nonneg h2 h3.le, ?_⟩
  simp only [S₀, R₀, Pi.zero_apply]
  field_simp
  ring

end Rates

/-! ## The theorems -/

theorem solutions (r : Rates n) (hr : r.Valid) (s a i q : Fin n → ℝ) (h : Admissible s a i q) :
    ∃ S A I R : ℝ → Fin n → ℝ, (S 0 = s ∧ A 0 = a ∧ I 0 = i ∧ R 0 = q) ∧ r.Solves S A I R ∧
      (∀ t, 0 ≤ t → Admissible (S t) (A t) (I t) (R t)) ∧
      ∀ S' A' I' R' : ℝ → Fin n → ℝ, S' 0 = s ∧ A' 0 = a ∧ I' 0 = i ∧ R' 0 = q → r.Solves S' A' I' R' →
        ∀ t, 0 ≤ t → S' t = S t ∧ A' t = A t ∧ I' t = I t ∧ R' t = R t := by
  obtain ⟨g1, g2⟩ := h.toLibrary
  obtain ⟨u, hu0, hu, hadm, huni⟩ := (everyNetworkTheorem n r.toParams hr.toParams).1 _ g1
  refine ⟨fun t => (u t).x, fun t => (u t).a, fun t => (u t).y, fun t => (u t).z,
    ⟨by simpa only [hu0] using g2, by simp only [hu0]; rfl, by simp only [hu0]; rfl, by simp only [hu0]; rfl⟩,
    Rates.solves_of_library hu, fun t ht => admissible_of_library (hadm t ht), ?_⟩
  rintro S' A' I' R' ⟨b1, b2, b3, b4⟩ hS t ht
  have h0 : Admissible (S' 0) (A' 0) (I' 0) (R' 0) := by rw [b1, b2, b3, b4]; exact h
  have h1 := huni _ (by simp only [b2, b3, b4]) (hS.toLibrary h0) t ht
  simp only [← h1]
  exact ⟨funext fun i => (hS.x_eq h0 ht i).symm, rfl, rfl, rfl⟩

theorem extinction (r : Rates n) (hr : r.Valid) (hR0 : r.R0 ≤ 1) :
    (∀ S A I R : Fin n → ℝ, ¬ r.Endemic S A I R) ∧ r.Stable r.S₀ 0 0 r.R₀ ∧ r.DiesOut := by
  obtain ⟨h1, h2, h3⟩ := (everyNetworkTheorem n r.toParams hr.toParams).2.1 hR0
  exact ⟨fun S A I R h => h1 _ (h.toLibrary hr).1 (h.toLibrary hr).2.1 (h.toLibrary hr).2.2,
    (Rates.stable_iff hr.free_admissible).2 h2,
    fun S A I R h h0 => Rates.tendsto_of_library hr.free_admissible h h0 (h3 _ (h.toLibrary h0) h0.toLibrary.1)⟩

theorem convergence (r : Rates n) (hr : r.Valid) (hR0 : 1 < r.R0) :
    ¬ r.Stable r.S₀ 0 0 r.R₀ ∧ r.Fades ∧
    ∃ S A I R : Fin n → ℝ, r.Endemic S A I R ∧
      (∀ S' A' I' R' : Fin n → ℝ, r.Endemic S' A' I' R' → S' = S ∧ A' = A ∧ I' = I ∧ R' = R) ∧
      (∀ i, 0 < S i ∧ S i < r.S₀ i ∧ 0 < A i ∧ 0 < I i ∧
        (0 < r.δA i ∨ 0 < r.δI i ∨ 0 < r.ν i → 0 < R i)) ∧
      r.Stable S A I R ∧ r.Attracts S A I R := by
  have hP := hr.toParams
  obtain ⟨h1, h6, e, e1, e2, e3, h2, h4, h5⟩ := (everyNetworkTheorem n r.toParams hP).2.2 hR0
  have he : r.toParams.IsEndemic e := ⟨e1, e2, e3⟩
  have ha := Rates.endemic_of_library he
  refine ⟨fun h => h1 ((Rates.stable_iff hr.free_admissible).1 h), fun S A I R h h0 hI => ?_, e.x, e.a, e.y, e.z, ha,
    fun S A I R h => ?_, fun i => ?_, (Rates.stable_iff ha.1).2 h4, fun S A I R h h0 hI => ?_⟩
  · exact Rates.tendsto_of_library hr.free_admissible h h0 (h6 _ (h.toLibrary h0) h0.toLibrary.1 fun ⟨i, hi⟩ =>
      hI ⟨i, hi.imp (fun k => (h0 i).2.1.lt_of_ne' k) fun k => ⟨(h0 i).2.2.1.lt_of_ne' k.1, k.2⟩⟩)
  · have h3 := h2 _ (h.toLibrary hr).1 (h.toLibrary hr).2.1 (h.toLibrary hr).2.2
    have h4 := h.1.toLibrary.2
    rw [h3] at h4
    exact ⟨h4.symm, congrArg State.a h3, congrArg State.y h3, congrArg State.z h3⟩
  · have h := Rates.endemic_of_library he
    obtain ⟨p1, p2, p3, -⟩ := hP.endemic_mem_domain he i
    refine ⟨p1, hP.x_lt_x₀ he i, p2, p3, fun hi => lt_of_le_of_ne (h.1 i).2.2.2.1 fun hz => ?_⟩
    have h5 := (h.2.1 i).2.2.2
    simp only [Rates.dR, ← hz] at h5
    have q1 := mul_nonneg (hr.δA_nonneg i) p2.le
    have q2 := mul_nonneg (hr.δI_nonneg i) p3.le
    have q3 := mul_nonneg (hr.ν_nonneg i) p1.le
    rcases hi with hi | hi | hi
    · linarith [mul_pos hi p2]
    · linarith [mul_pos hi p3]
    · linarith [mul_pos hi p1]
  · exact Rates.tendsto_of_library ha.1 h h0 (h5 _ (h.toLibrary h0) h0.toLibrary.1
      (hI.imp fun i h => h.imp (fun h => h.ne') fun h => ⟨h.1.ne', h.2⟩))

end NetworkSAIRS
