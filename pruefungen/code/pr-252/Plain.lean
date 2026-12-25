module

public import SIRS.FatalNetwork.WiderExample

/-!
Reviewer's check for pull request 252, no part of the project. Part 1 writes the two statements out again, from the
plain text of the review request, with Mathlib's notions only, and derives them from `widerFatalTheorem` and
`widerExtinctionTheorem`. Letters as in the registry entry: stages `A`, `I`, immune `R`; `dA`, `dI` recovery, `g` loss of
immunity, `v` vaccination of the susceptible, `mA`, `mI`, `mR` additional death rates, `q` vaccinated newborn.
Part 2 checks the comments: what is covered, what is not, and that the assumptions can be satisfied.
-/

@[expose] public section

open Set Filter Topology

namespace Review

/-! ### Part 1: the statements in plain terms -/

section Plain

variable {n : ℕ} (bA bI : Matrix (Fin n) (Fin n) ℝ) (α dA dI g v μ q mA mI mR : Fin n → ℝ)

/-- The rates that are allowed. -/
def Rates : Prop :=
  (∀ i j, 0 ≤ bA i j ∧ 0 ≤ bI i j) ∧ (bA + bI).IsIrreducible ∧
  (∀ i, 0 < α i ∧ 0 ≤ dA i ∧ 0 ≤ dI i ∧ 0 ≤ g i ∧ 0 ≤ v i ∧ 0 ≤ μ i ∧ 0 ≤ q i ∧ q i ≤ 1 ∧
    0 ≤ mA i ∧ 0 ≤ mI i ∧ 0 ≤ mR i) ∧
  (∀ i, 0 < dI i + μ i ∧ 0 < g i + μ i * (1 - q i)) ∧ ∀ i, μ i = 0 → mA i = 0 ∧ mI i = 0 ∧ mR i = 0

/-- The right-hand sides of the four equations of city `i`. -/
def fS (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  μ i * (1 - q i) + g i * R i - S i * ∑ j, (bA i j * A j + bI i j * I j) - v i * S i - μ i * S i
def fA (S A I : Fin n → ℝ) (i : Fin n) : ℝ :=
  S i * ∑ j, (bA i j * A j + bI i j * I j) - α i * A i - dA i * A i - μ i * A i - mA i * A i
def fI (A I : Fin n → ℝ) (i : Fin n) : ℝ := α i * A i - dI i * I i - μ i * I i - mI i * I i
def fR (S A I R : Fin n → ℝ) (i : Fin n) : ℝ :=
  μ i * q i + dA i * A i + dI i * I i + v i * S i - g i * R i - μ i * R i - mR i * R i

/-- Numbers of people: none is negative, and a city without births and deaths has the size `1`. -/
def Numbers (S A I R : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ S i ∧ 0 ≤ A i ∧ 0 ≤ I i ∧ 0 ≤ R i ∧ (μ i = 0 → S i + A i + I i + R i = 1)

/-- The equations hold for all times `t ≥ 0`, and the start consists of numbers of people. -/
def Course (S A I R : ℝ → Fin n → ℝ) : Prop :=
  Numbers μ (S 0) (A 0) (I 0) (R 0) ∧ ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s => S s i) (fS bA bI g v μ q (S t) (A t) (I t) (R t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun s => A s i) (fA bA bI α dA μ mA (S t) (A t) (I t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun s => I s i) (fI α dI μ mI (A t) (I t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun s => R s i) (fR dA dI g v μ q mR (S t) (A t) (I t) (R t) i) (Ici 0) t

/-- A state in which nothing changes. -/
def Rest (S A I R : Fin n → ℝ) : Prop :=
  Numbers μ S A I R ∧ ∀ i, fS bA bI g v μ q S A I R i = 0 ∧ fA bA bI α dA μ mA S A I i = 0 ∧
    fI α dI μ mI A I i = 0 ∧ fR dA dI g v μ q mR S A I R i = 0

/-- All numbers of `(S, A, I, R)` differ by less than `ε` from those of `(S', A', I', R')`. -/
def Near (ε : ℝ) (S A I R S' A' I' R' : Fin n → ℝ) : Prop :=
  ∀ i, |S i - S' i| < ε ∧ |A i - A' i| < ε ∧ |I i - I' i| < ε ∧ |R i - R' i| < ε

/-- Who starts near stays near. -/
def StableAt (S' A' I' R' : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ S A I R, Course bA bI α dA dI g v μ q mA mI mR S A I R →
    Near η (S 0) (A 0) (I 0) (R 0) S' A' I' R' → ∀ t, 0 ≤ t → Near ε (S t) (A t) (I t) (R t) S' A' I' R'

/-- Every single number converges. -/
def RunsTo (S A I R : ℝ → Fin n → ℝ) (S' A' I' R' : Fin n → ℝ) : Prop :=
  ∀ i, Tendsto (fun t => S t i) atTop (𝓝 (S' i)) ∧ Tendsto (fun t => A t i) atTop (𝓝 (A' i)) ∧
    Tendsto (fun t => I t i) atTop (𝓝 (I' i)) ∧ Tendsto (fun t => R t i) atTop (𝓝 (R' i))

/-- `R0`, if `S₀` are the susceptible without infection: new infections caused in the first stage, which lasts
`1 / (α + dA + μ + mA)`, and in the second one, which is reached with probability `α / (α + dA + μ + mA)`. -/
noncomputable def Rzero (S₀ : Fin n → ℝ) : ENNReal :=
  spectralRadius ℂ ((Matrix.of fun i j => S₀ i * (bA i j * (1 / (α j + dA j + μ j + mA j)) +
    bI i j * (α j / (α j + dA j + μ j + mA j) * (1 / (dI j + μ j + mI j))))).map (algebraMap ℝ ℂ))

end Plain

/-- **Claim 1 of the request**, for every state without infection in which nothing changes. -/
def PlainExtinction : Prop :=
  ∀ (n : ℕ) (bA bI : Matrix (Fin n) (Fin n) ℝ) (α dA dI g v μ q mA mI mR S₀ R₀ : Fin n → ℝ),
    Rates bA bI α dA dI g v μ q mA mI mR → Rest bA bI α dA dI g v μ q mA mI mR S₀ 0 0 R₀ →
    Rzero bA bI α dA dI μ mA mI S₀ ≤ 1 →
    (∀ i, v i = 0 ∨ mR i = 0 ∨ g i = 0 ∨ (mR i ≤ mA i ∧ mR i ≤ mI i)) →
    StableAt bA bI α dA dI g v μ q mA mI mR S₀ 0 0 R₀ ∧
      ∀ S A I R, Course bA bI α dA dI g v μ q mA mI mR S A I R → RunsTo S A I R S₀ 0 0 R₀

/-- **Claim 2 of the request.** The starts "with infection": somebody in the first stage, or somebody in the second
stage of a city whose second stage infects at least one city. The equilibrium is the only one with anybody infected. -/
def PlainConvergence : Prop :=
  ∀ (n : ℕ) (bA bI : Matrix (Fin n) (Fin n) ℝ) (α dA dI g v μ q mA mI mR S₀ R₀ : Fin n → ℝ),
    Rates bA bI α dA dI g v μ q mA mI mR → Rest bA bI α dA dI g v μ q mA mI mR S₀ 0 0 R₀ →
    1 < Rzero bA bI α dA dI μ mA mI S₀ →
    (∀ i, (mA i = 0 ∧ mI i = 0 ∧ mR i = 0) ∨ g i = 0 ∨ (0 < dI i ∧ (v i = 0 ∨ (mR i ≤ mA i ∧ mR i ≤ mI i ∧
      (dA i * (α i + dA i + mA i) ≤ dA i * (dI i + mI i) + α i * dI i ∨
        dA i * (g i + mR i) ≤ dA i * (dI i + mI i) + α i * dI i))))) →
    ∃ S' A' I' R' : Fin n → ℝ, Rest bA bI α dA dI g v μ q mA mI mR S' A' I' R' ∧ (∃ i, 0 < A' i ∧ 0 < I' i) ∧
      (∀ S A I R, Rest bA bI α dA dI g v μ q mA mI mR S A I R → (∃ i, 0 < A i ∨ 0 < I i) →
        S = S' ∧ A = A' ∧ I = I' ∧ R = R') ∧
      StableAt bA bI α dA dI g v μ q mA mI mR S' A' I' R' ∧
      ∀ S A I R, Course bA bI α dA dI g v μ q mA mI mR S A I R →
        (∃ i, 0 < A 0 i ∨ (0 < I 0 i ∧ ∃ k, 0 < bI k i)) → RunsTo S A I R S' A' I' R'

open SIRS.FatalNetwork
open SIRS (Solves StableIn ThresholdLaw)

section Bridge

variable {n : ℕ} {bA bI : Matrix (Fin n) (Fin n) ℝ} {α dA dI g v μ q mA mI mR S₀ R₀ : Fin n → ℝ}

/-- The same rates in the letters of the library. -/
abbrev lib (bA bI : Matrix (Fin n) (Fin n) ℝ) (α dA dI g v μ q mA mI mR : Fin n → ℝ) : Params (Fin n) :=
  { WA := bA, WI := bI, α := α, κ := dA, γ := dI, δ := g, ν := v, μ := μ, p := q, dA := mA, dY := mI, dZ := mR }

theorem valid_iff : (lib bA bI α dA dI g v μ q mA mI mR).Valid ↔ Rates bA bI α dA dI g v μ q mA mI mR := by
  constructor
  · intro h
    exact ⟨fun i j => ⟨h.WA_nonneg i j, h.WI_nonneg i j⟩, h.irreducible,
      fun i => ⟨h.α_pos i, h.κ_nonneg i, h.γ_nonneg i, h.δ_nonneg i, h.ν_nonneg i, h.μ_nonneg i, h.p_nonneg i,
        h.p_le_one i, h.dA_nonneg i, h.dY_nonneg i, h.dZ_nonneg i⟩, fun i => ⟨h.γμ_pos i, h.δμ_pos i⟩, h.closed⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun i j => (h1 i j).1, fun i j => (h1 i j).2, h2, fun i => (h3 i).1, fun i => (h3 i).2.1,
      fun i => (h3 i).2.2.1, fun i => (h3 i).2.2.2.1, fun i => (h3 i).2.2.2.2.1, fun i => (h3 i).2.2.2.2.2.1,
      fun i => (h3 i).2.2.2.2.2.2.1, fun i => (h3 i).2.2.2.2.2.2.2.1, fun i => (h3 i).2.2.2.2.2.2.2.2.1,
      fun i => (h3 i).2.2.2.2.2.2.2.2.2.1, fun i => (h3 i).2.2.2.2.2.2.2.2.2.2, fun i => (h4 i).1, fun i => (h4 i).2, h5⟩

theorem field_eq (S A I R : Fin n → ℝ) : (lib bA bI α dA dI g v μ q mA mI mR).field (S, A, I, R) =
    (fS bA bI g v μ q S A I R, fA bA bI α dA μ mA S A I, fI α dI μ mI A I, fR dA dI g v μ q mR S A I R) := by
  refine State.ext' fun i => ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Params.field, Params.force, State.x, State.a, State.y, State.z, fS, fA, fI, fR] <;> ring

theorem course_iff {S A I R : ℝ → Fin n → ℝ} : Course bA bI α dA dI g v μ q mA mI mR S A I R ↔
    Solves (lib bA bI α dA dI g v μ q mA mI mR).field (fun t => (S t, A t, I t, R t)) ∧
      (S 0, A 0, I 0, R 0) ∈ (lib bA bI α dA dI g v μ q mA mI mR).admissible := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, h1⟩
    change HasDerivWithinAt _ ((lib bA bI α dA dI g v μ q mA mI mR).field (S t, A t, I t, R t)) _ _
    rw [field_eq]
    exact Params.Valid.hasDerivWithinAt_state (h2 t ht)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun t ht i => ?_⟩
    have h := h1 t ht
    change HasDerivWithinAt _ ((lib bA bI α dA dI g v μ q mA mI mR).field (S t, A t, I t, R t)) _ _ at h
    rw [field_eq] at h
    exact ⟨hasDerivWithinAt_pi.1 h.fst i, hasDerivWithinAt_pi.1 h.snd.fst i, hasDerivWithinAt_pi.1 h.snd.snd.fst i,
      hasDerivWithinAt_pi.1 h.snd.snd.snd i⟩

theorem rest_iff {S A I R : Fin n → ℝ} : Rest bA bI α dA dI g v μ q mA mI mR S A I R ↔
    (S, A, I, R) ∈ (lib bA bI α dA dI g v μ q mA mI mR).admissible ∧
      (lib bA bI α dA dI g v μ q mA mI mR).field (S, A, I, R) = 0 := by
  refine and_congr Iff.rfl ?_
  rw [field_eq]
  constructor
  · intro h
    exact Prod.ext (funext fun i => (h i).1) (Prod.ext (funext fun i => (h i).2.1)
      (Prod.ext (funext fun i => (h i).2.2.1) (funext fun i => (h i).2.2.2)))
  · intro h i
    exact ⟨congrFun (congrArg (fun s : State (Fin n) => s.1) h) i, congrFun (congrArg (fun s : State (Fin n) => s.2.1) h) i,
      congrFun (congrArg (fun s : State (Fin n) => s.2.2.1) h) i, congrFun (congrArg (fun s : State (Fin n) => s.2.2.2) h) i⟩

theorem stable_of {S' A' I' R' : Fin n → ℝ} (h : StableIn (lib bA bI α dA dI g v μ q mA mI mR).field
    (lib bA bI α dA dI g v μ q mA mI mR).admissible (S', A', I', R')) :
    StableAt bA bI α dA dI g v μ q mA mI mR S' A' I' R' := fun ε hε => by
  obtain ⟨η, hη, h1⟩ := h ε hε
  refine ⟨η, hη, fun S A I R hu h0 t ht => ?_⟩
  obtain ⟨h2, h3⟩ := course_iff.1 hu
  exact (State.dist_lt_iff hε).1 (h1 _ h2 h3 ((State.dist_lt_iff hη).2 h0) t ht)

theorem runs_of {S A I R : ℝ → Fin n → ℝ} {S' A' I' R' : Fin n → ℝ}
    (h : Tendsto (fun t => ((S t, A t, I t, R t) : State (Fin n))) atTop (𝓝 (S', A', I', R'))) :
    RunsTo S A I R S' A' I' R' := fun i =>
  ⟨tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h) i,
    tendsto_pi_nhds.1 (((continuous_fst.comp continuous_snd).tendsto _).comp h) i,
    tendsto_pi_nhds.1 (((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h) i,
    tendsto_pi_nhds.1 (((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h) i⟩

/-- The library's formulas for the state without infection are the only solution of the equations without infection. -/
theorem free_eq (hV : Rates bA bI α dA dI g v μ q mA mI mR)
    (h : Rest bA bI α dA dI g v μ q mA mI mR S₀ 0 0 R₀) :
    (lib bA bI α dA dI g v μ q mA mI mR).diseaseFree = (S₀, 0, 0, R₀) := by
  obtain ⟨h1, h2⟩ := h
  have key : ∀ i, (lib bA bI α dA dI g v μ q mA mI mR).x₀ i = S₀ i ∧
      (μ i * q i + v i * S₀ i) / (g i + μ i + mR i) = R₀ i := fun i => by
    obtain ⟨-, -, h3, h4, h5⟩ := hV
    obtain ⟨-, -, -, k1, k2, k3, k4, k5, -, -, k6⟩ := h3 i
    obtain ⟨-, k7⟩ := h4 i
    obtain ⟨e1, -, -, e2⟩ := h2 i
    simp only [fS, fR, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, sub_zero] at e1 e2
    have k8 : 0 < g i + μ i + mR i := by
      rcases k1.eq_or_lt with h | h
      · have : 0 < μ i := k3.lt_of_ne' fun h0 => by rw [← h, h0] at k7; simp at k7
        linarith
      · linarith
    refine ⟨?_, by rw [div_eq_iff k8.ne']; linarith⟩
    rcases k3.eq_or_lt with hμ | hμ
    · have hm := (h5 i hμ.symm).2.2
      have hs := (h1 i).2.2.2.2 hμ.symm
      simp only [Pi.zero_apply, add_zero] at hs
      rw [← hμ, hm] at k8
      simp only [add_zero] at k8
      have k9 : g i + v i ≠ 0 := by linarith
      rw [Params.x₀, ite_eq_left hμ.symm, div_eq_iff k9]
      rw [← hμ] at e1
      linear_combination e1 - g i * hs
    · have k9 : 0 < μ i * (g i + μ i + mR i) + v i * (μ i + mR i) :=
        add_pos_of_pos_of_nonneg (mul_pos hμ k8) (mul_nonneg k2 (by linarith))
      rw [Params.x₀, ite_eq_right hμ.ne', div_eq_iff k9.ne']
      linear_combination (g i + μ i + mR i) * e1 + g i * e2
  exact State.ext' fun i => ⟨(key i).1, rfl, rfl, by
    change (μ i * q i + v i * (lib bA bI α dA dI g v μ q mA mI mR).x₀ i) / (g i + μ i + mR i) = R₀ i
    rw [(key i).1]; exact (key i).2⟩

theorem R0_eq (hx : (lib bA bI α dA dI g v μ q mA mI mR).x₀ = S₀) :
    (lib bA bI α dA dI g v μ q mA mI mR).R0 = Rzero bA bI α dA dI μ mA mI S₀ := by
  have e : (lib bA bI α dA dI g v μ q mA mI mR).nextGen =
      Matrix.of fun i j => S₀ i * (bA i j * (1 / (α j + dA j + μ j + mA j)) +
        bI i j * (α j / (α j + dA j + μ j + mA j) * (1 / (dI j + μ j + mI j)))) := by
    ext i j
    simp only [Params.nextGen, Matrix.of_apply, hx]
    congr 1; congr 1
    · ring
    · rw [mul_div_assoc, div_mul_div_comm, mul_one]
  rw [Params.R0, Rzero, e]

end Bridge

theorem plain_extinction : PlainExtinction := by
  intro n bA bI α dA dI g v μ q mA mI mR S₀ R₀ hV h0 hR hc
  have hf := free_eq hV h0
  have hx := congrArg (fun s : State (Fin n) => s.1) hf
  obtain ⟨h1, h2⟩ := widerExtinctionTheorem n (lib bA bI α dA dI g v μ q mA mI mR) (valid_iff.2 hV)
    (by rw [R0_eq hx]; exact hR) fun i => by
      obtain ⟨-, -, h3, -, -⟩ := hV
      obtain ⟨-, -, -, -, -, -, -, -, k1, k2, -⟩ := h3 i
      rcases hc i with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h.trans_le k1, h.trans_le k2⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  rw [hf] at h1 h2
  refine ⟨stable_of h1, fun S A I R hu => runs_of ?_⟩
  obtain ⟨h3, h4⟩ := course_iff.1 hu
  exact h2 _ h3 h4

theorem plain_convergence : PlainConvergence := by
  intro n bA bI α dA dI g v μ q mA mI mR S₀ R₀ hV h0 hR hc
  have hx := congrArg (fun s : State (Fin n) => s.1) (free_eq hV h0)
  obtain ⟨-, -, h1⟩ := widerFatalTheorem n (lib bA bI α dA dI g v μ q mA mI mR) (valid_iff.2 hV) fun i => by
    rcases hc i with h | h | ⟨h, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨h, h2.imp_right fun h3 => ⟨⟨h3.1, h3.2.1⟩, h3.2.2⟩⟩)
  obtain ⟨-, -, ⟨S', A', I', R'⟩, ha, hi, he, hu, hs, ht⟩ := h1 (by rw [R0_eq hx]; exact hR)
  obtain ⟨-, -, hr, hr', -⟩ := hV
  -- at rest, a city has people in the first stage if and only if it has people in the second one
  have hAI : ∀ S A I R, Rest bA bI α dA dI g v μ q mA mI mR S A I R → ∀ i, 0 < A i ↔ 0 < I i := by
    intro S A I R h i
    have e := (h.2 i).2.2.1
    obtain ⟨k1, -, -, -, -, -, -, -, -, k2, -⟩ := hr i
    have k3 := (hr' i).1
    have e' : α i * A i = (dI i + μ i + mI i) * I i := by unfold fI at e; linarith
    constructor <;> intro h
    · exact pos_of_mul_pos_right (e' ▸ mul_pos k1 h) (by linarith)
    · exact pos_of_mul_pos_right (e'.symm ▸ mul_pos (by linarith) h) k1.le
  have hrest : Rest bA bI α dA dI g v μ q mA mI mR S' A' I' R' := rest_iff.2 ⟨ha, he⟩
  refine ⟨S', A', I', R', hrest, ?_, fun S A I R h ⟨i, hi⟩ => ?_, stable_of hs, fun S A I R h hi => runs_of ?_⟩
  · obtain ⟨i, hi⟩ := hi
    have h2 := hAI _ _ _ _ hrest i
    rcases hi with hi | hi
    · have h3 : 0 < A' i := lt_of_le_of_ne (ha i).2.1 (Ne.symm hi)
      exact ⟨i, h3, h2.1 h3⟩
    · have h3 : 0 < I' i := lt_of_le_of_ne (ha i).2.2.1 (Ne.symm hi.1)
      exact ⟨i, h2.2 h3, h3⟩
  · have h2 : 0 < A i := hi.elim id (hAI _ _ _ _ h i).2
    obtain ⟨h3, h4⟩ := rest_iff.1 h
    have h5 := hu (S, A, I, R) h3 ⟨i, Or.inl h2.ne'⟩ h4
    simpa only [Prod.mk.injEq] using h5
  · obtain ⟨h2, h3⟩ := course_iff.1 h
    obtain ⟨i, hi⟩ := hi
    exact ht _ h2 h3 ⟨i, hi.imp (fun h => h.ne') fun h => ⟨h.1.ne', h.2⟩⟩

/-! ### Part 2: the comments -/

variable {ι : Type*} {P : Params ι}

/-- "Not covered by `WiderFatalTheorem` are …": this list is complete and exact. -/
theorem not_covered_iff (hP : P.Valid) (i : ι) : ¬ (P.CondA i ∨ P.WiderB i ∨ P.CondC i) ↔
    ¬ P.CondA i ∧ 0 < P.δ i ∧ (P.γ i = 0 ∨ (0 < P.ν i ∧ (P.dA i < P.dZ i ∨ P.dY i < P.dZ i)) ∨
      (0 < P.ν i ∧ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i < P.κ i * (P.α i + P.κ i + P.dA i) ∧
        P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i < P.κ i * (P.δ i + P.dZ i))) := by
  have h1 : 0 < P.δ i ↔ ¬ P.δ i = 0 := (hP.δ_nonneg i).lt_iff_ne'
  have h2 : 0 < P.ν i ↔ ¬ P.ν i = 0 := (hP.ν_nonneg i).lt_iff_ne'
  have h3 : P.γ i = 0 ↔ ¬ 0 < P.γ i := by rw [(hP.γ_nonneg i).lt_iff_ne', ne_eq, not_not]
  simp only [Params.WiderB, Params.CondC, Params.Milder, h1, h2, h3, ← not_le]
  tauto

/-- The older theorem and the older condition for extinction are contained in the new ones. -/
theorem old_fatal (h : WiderFatalTheorem) : FatalTheorem := fun n P hP hc =>
  h n P hP fun i => (hc i).imp_right (Or.imp_left hP.widerB_of_condB)

/-- The examples in the comment on (B). -/
theorem example_first (hP : P.Valid) {i : ι} (h : P.κ i ≤ P.γ i ∧ P.dA i ≤ P.dY i ∨ P.κ i = 0) :
    P.κ i * (P.α i + P.κ i + P.dA i) ≤ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i := by
  have h1 := hP.κ_nonneg i; have h2 := (hP.α_pos i).le; have h3 := hP.γ_nonneg i
  rcases h with ⟨h4, h5⟩ | h
  · nlinarith [mul_le_mul_of_nonneg_left h4 h2, mul_le_mul_of_nonneg_left h4 h1, mul_le_mul_of_nonneg_left h5 h1]
  · rw [h]; nlinarith [mul_nonneg h2 h3]

theorem example_second (hP : P.Valid) {i : ι} (hM : P.Milder i) (h : P.δ i ≤ P.γ i) :
    P.κ i * (P.δ i + P.dZ i) ≤ P.κ i * (P.γ i + P.dY i) + P.α i * P.γ i := by
  have h1 := hP.κ_nonneg i; have h2 := (hP.α_pos i).le; have h3 := hP.γ_nonneg i
  nlinarith [mul_nonneg h2 h3, mul_le_mul_of_nonneg_left h h1, mul_le_mul_of_nonneg_left hM.2 h1]

/-- One city in which nobody recovers from the second stage, immunity is lost, the susceptible are vaccinated and the
immune have additional deaths, as many as the infected. -/
noncomputable def small : Params (Fin 1) :=
  { WA := Matrix.of fun _ _ => 1, WI := Matrix.of fun _ _ => 1, α := fun _ => 1, κ := fun _ => 1, γ := fun _ => 0,
    δ := fun _ => 1, ν := fun _ => 1, μ := fun _ => 1, p := fun _ => 1 / 2, dA := fun _ => 1, dY := fun _ => 1,
    dZ := fun _ => 1 }

/-- **The assumptions of `widerExtinctionTheorem` can be satisfied** where the older theorem says nothing, also with
`γ = 0`. The pull request has an example with `1 < R0` only. -/
theorem small_ok : small.Valid ∧ small.R0 ≤ 1 ∧ (∀ i, small.ν i = 0 ∨ small.δ i = 0 ∨ small.Milder i) ∧
    ∀ i, small.γ i = 0 ∧ ¬ (small.ν i = 0 ∨ small.dZ i = 0 ∨ small.δ i = 0) := by
  refine ⟨?_, ?_, fun i => Or.inr (Or.inr ⟨le_rfl, le_rfl⟩), fun i => ⟨rfl, by norm_num [small]⟩⟩
  · refine valid_iff.2 ⟨fun _ _ => by norm_num, (Matrix.isIrreducible_iff_exists_pow_pos fun _ _ => by
        norm_num [small]).2 fun _ _ => ⟨1, one_pos, by norm_num [small]⟩, fun _ => by norm_num, fun _ => by norm_num,
      fun _ h => by norm_num at h⟩
  · have e : small.nextGen.map (algebraMap ℝ ℂ) = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (3 / 20) := by
      ext i j
      rw [Subsingleton.elim i j, Matrix.algebraMap_matrix_apply]
      norm_num [Params.nextGen, Params.x₀, small]
    rw [Params.R0, e, spectralRadius_eq_of_unital, spectrum.scalar_eq]
    simp only [mem_singleton_iff, iSup_iSup_eq_left]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (by norm_num)

theorem small_dies_out {u : ℝ → State (Fin 1)} (hu : Solves small.field u) (h0 : u 0 ∈ small.admissible) :
    Tendsto u atTop (𝓝 small.diseaseFree) :=
  (widerExtinctionTheorem 1 small small_ok.1 small_ok.2.1 small_ok.2.2.1).2 u hu h0

end Review

#print axioms Review.plain_extinction
#print axioms Review.plain_convergence
#print axioms Review.not_covered_iff
#print axioms Review.small_dies_out
#print axioms SIRS.FatalNetwork.widerFatalTheorem
#print axioms SIRS.FatalNetwork.widerExtinctionTheorem
#print axioms SIRS.FatalNetwork.Examples.ringMilder_thresholdLaw
#print axioms SIRS.FatalNetwork.Examples.ringMilder_R0
