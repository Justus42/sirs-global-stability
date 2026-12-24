module

public import SIRS.FatalNetwork.Counterexample.Final

/-!
Reviewer's check, no part of the project. The statement of `counterexample`, written out again with Mathlib's
notions only, and what the project proves in addition to the statement (number of cities of each kind).
-/

@[expose] public section

open Set Filter Topology

namespace Review

/-- The counterexample in plain terms: no definition of the project occurs. `W i j` is the infection rate of both
stages from city `j` to city `i`, `r` the recovery rate from both stages, `x₀`, `z₀` the state without infection. -/
def PlainCounterexample : Prop :=
  ∃ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (α r δ ν μ d x₀ z₀ : Fin n → ℝ),
    (∀ i j, 0 ≤ W i j) ∧ (W + W).IsIrreducible ∧ (∀ i, 0 < α i ∧ 0 < r i ∧ 0 < μ i) ∧
    -- two kinds of cities
    (∀ i, (0 < δ i ∧ 0 < ν i ∧ 0 < d i) ∨ (δ i = 0 ∧ ν i = 0 ∧ d i = 0)) ∧
    -- the state without infection
    (∀ i, 0 < x₀ i ∧ 0 ≤ z₀ i ∧ μ i - μ i * x₀ i + δ i * z₀ i - ν i * x₀ i = 0 ∧
      ν i * x₀ i - (δ i + μ i + d i) * z₀ i = 0) ∧
    -- the basic reproduction number
    1 < spectralRadius ℂ ((Matrix.of fun i j => x₀ i * (W i j * (1 / (α j + r j + μ j)) +
      W i j * (α j / (α j + r j + μ j) * (1 / (r j + μ j))))).map (algebraMap ℝ ℂ)) ∧
    ∃ x a y z : ℝ → Fin n → ℝ,
      -- the equations, for all times
      (∀ t, 0 ≤ t → ∀ i,
        HasDerivWithinAt (fun s => x s i)
          (μ i - μ i * x t i + δ i * z t i - ν i * x t i - x t i * ∑ j, W i j * (a t j + y t j)) (Ici 0) t ∧
        HasDerivWithinAt (fun s => a s i)
          (x t i * ∑ j, W i j * (a t j + y t j) - (α i + r i + μ i) * a t i) (Ici 0) t ∧
        HasDerivWithinAt (fun s => y s i) (α i * a t i - (r i + μ i) * y t i) (Ici 0) t ∧
        HasDerivWithinAt (fun s => z s i)
          (r i * a t i + r i * y t i + ν i * x t i - (δ i + μ i + d i) * z t i) (Ici 0) t) ∧
      -- numbers of people, at all times
      (∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i ∧ 0 ≤ a t i ∧ 0 ≤ y t i ∧ 0 ≤ z t i) ∧
      (∃ i, 0 < a 0 i + y 0 i) ∧
      -- no limit
      ¬ ∃ X A Y Z : Fin n → ℝ, (∀ i, Tendsto (fun t => x t i) atTop (𝓝 (X i))) ∧
        (∀ i, Tendsto (fun t => a t i) atTop (𝓝 (A i))) ∧ (∀ i, Tendsto (fun t => y t i) atTop (𝓝 (Y i))) ∧
        ∀ i, Tendsto (fun t => z t i) atTop (𝓝 (Z i))

open SIRS.FatalNetwork
open SIRS (Solves ThresholdLaw)

theorem plain : PlainCounterexample := by
  obtain ⟨n, P, hV, hR, hr, hW, hk, u, hu, ha, hi, hn⟩ := Counterexample.counterexample
  obtain ⟨w, hw0, -, hwa, hwu⟩ := (unconditionalTheorem n P hV).1 (u 0) ha
  have adm : ∀ t, 0 ≤ t → u t ∈ P.admissible := fun t ht => hwu u rfl hu t ht ▸ hwa t ht
  have hf : ∀ s i, P.force s i = ∑ j, P.WA i j * (s.a j + s.y j) := fun s i => by
    simp only [Params.force, ← hW, mul_add]
  have hden : ∀ i, 0 < P.μ i * (P.δ i + P.μ i + P.dZ i) + P.ν i * (P.μ i + P.dZ i) := fun i => by
    have := (hr i).1; have := hV.δ_nonneg i; have := hV.ν_nonneg i; have := hV.dZ_nonneg i; positivity
  have hs : ∀ i, 0 < P.δ i + P.μ i + P.dZ i := fun i => by
    have := (hr i).1; have := hV.δ_nonneg i; have := hV.dZ_nonneg i; positivity
  have hx : ∀ i, P.x₀ i = P.μ i * (P.δ i + P.μ i + P.dZ i) /
      (P.μ i * (P.δ i + P.μ i + P.dZ i) + P.ν i * (P.μ i + P.dZ i)) := fun i => by
    rw [Params.x₀, ite_eq_right (hr i).1.ne', (hr i).2.1]; ring
  refine ⟨n, P.WA, P.α, P.γ, P.δ, P.ν, P.μ, P.dZ, P.x₀, fun i => P.ν i * P.x₀ i / (P.δ i + P.μ i + P.dZ i),
    hV.WA_nonneg, by simpa [hW] using hV.irreducible, fun i => ⟨hV.α_pos i, (hr i).2.2.2.2.1, (hr i).1⟩, hk,
    fun i => ?_, ?_, fun t => (u t).x, fun t => (u t).a, fun t => (u t).y, fun t => (u t).z,
    fun t ht i => ?_, fun t ht i => ?_, ?_, ?_⟩
  · have h1 := hden i; have h2 := hs i; have h3 := (hr i).1; have h4 := hV.ν_nonneg i
    have hx0 : 0 < P.x₀ i := by rw [hx]; positivity
    refine ⟨hx0, by positivity, ?_, ?_⟩
    · have h5 := hx i
      rw [eq_div_iff h1.ne'] at h5
      field_simp
      linear_combination -h5
    · field_simp; ring
  · have e : P.nextGen = Matrix.of fun i j => P.x₀ i * (P.WA i j * (1 / (P.α j + P.γ j + P.μ j)) +
        P.WA i j * (P.α j / (P.α j + P.γ j + P.μ j) * (1 / (P.γ j + P.μ j)))) := by
      ext i j
      simp only [Params.nextGen, Matrix.of_apply, ← hW, (hr j).2.2.1, (hr j).2.2.2.1, (hr j).2.2.2.2.2, add_zero]
      congr 1; congr 1
      · ring
      · rw [mul_div_assoc, div_mul_div_comm, mul_one]
    rw [← e]; exact hR
  · have h := hu t ht
    have h1 := hasDerivWithinAt_pi.1 h.fst i
    have h2 := hasDerivWithinAt_pi.1 h.snd.fst i
    have h3 := hasDerivWithinAt_pi.1 h.snd.snd.fst i
    have h4 := hasDerivWithinAt_pi.1 h.snd.snd.snd i
    simp only [Params.field, hf, (hr i).2.1, (hr i).2.2.1, (hr i).2.2.2.1, (hr i).2.2.2.2.2] at h1 h2 h3 h4
    exact ⟨h1.congr_deriv (by ring), h2.congr_deriv (by ring), h3.congr_deriv (by ring), h4.congr_deriv (by ring)⟩
  · have := adm t ht i; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  · obtain ⟨i, h⟩ := hi
    have h0 := ha i
    refine ⟨i, ?_⟩
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne h0.2.1 (Ne.symm h)) h0.2.2.1
    · exact add_pos_of_nonneg_of_pos h0.2.1 (lt_of_le_of_ne h0.2.2.1 (Ne.symm h.1))
  · rintro ⟨X, A, Y, Z, h1, h2, h3, h4⟩
    exact hn (X, A, Y, Z) ((tendsto_pi_nhds.2 h1).prodMk_nhds
      ((tendsto_pi_nhds.2 h2).prodMk_nhds ((tendsto_pi_nhds.2 h3).prodMk_nhds (tendsto_pi_nhds.2 h4))))

/-- `not_thresholdLaw` negates `FatalTheorem` without (A), (B), (C): with the assumption put back it is, word for
word, `FatalTheorem`. -/
def Without (H : ∀ {n : ℕ}, Params (Fin n) → Prop) : Prop :=
  ∀ (n : ℕ) (P : Params (Fin n)), P.Valid → H P →
    ThresholdLaw P.field P.admissible P.infected P.diseaseFree P.R0

theorem with_conditions : FatalTheorem = Without fun P => ∀ i, P.CondA i ∨ P.CondB i ∨ P.CondC i := rfl

theorem with_conditions_holds : Without fun P => ∀ i, P.CondA i ∨ P.CondB i ∨ P.CondC i := fatalTheorem

theorem without_conditions : ¬ Without fun _ => True := fun h =>
  Counterexample.not_thresholdLaw fun n P hP => h n P hP trivial

/-- Not in the project's statement: the network has 400 cities, 200 of each kind, and the rates of `net` with
`K = 10 ^ 32`. The proof is that of `counterexample_of_certificate`, with the network kept visible. -/
theorem explicit : ∃ (P : Params (Fin 400)) (e : Fin 400 ≃ Fin 200 ⊕ Fin 200),
    P = Counterexample.net (10 ^ 32) SIRS.Unified.Unordered.Counterexample.prev e ∧ P.Valid ∧ 1 < P.R0 ∧
      (Finset.univ.filter fun i => 0 < P.δ i ∧ 0 < P.ν i ∧ 0 < P.dZ i).card = 200 ∧
      (Finset.univ.filter fun i => P.δ i = 0 ∧ P.ν i = 0 ∧ P.dZ i = 0).card = 200 ∧
      ∃ u : ℝ → State (Fin 400), Solves P.field u ∧ u 0 ∈ P.admissible ∧ u 0 ∈ P.infected ∧
        ∀ e, ¬ Tendsto u atTop (𝓝 e) := by
  obtain ⟨C⟩ := SIRS.Unified.Unordered.Counterexample.exists_certificate
  have hK : (10 : ℝ) ^ 32 ≤ 10 ^ 32 := le_rfl
  let e : Fin 400 ≃ Fin 200 ⊕ Fin 200 := (finSumFinEquiv (m := 200) (n := 200)).symm
  have hp := SIRS.Unified.Unordered.Counterexample.prev_transitive
  have h1 := Counterexample.loss_pos hK
  have h2 := Counterexample.m_pos
  refine ⟨_, e, rfl, Counterexample.net_valid hK hp, Counterexample.one_lt_R0 hK hp, ?_, ?_, ?_⟩
  · rw [Finset.card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
    simp [Counterexample.net, h1, h2]
  · rw [Finset.card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
    simp [Counterexample.net, h1.ne']
  · obtain ⟨τ, x, hτ, ⟨w, hw, hw0, hwi, -, rfl⟩, a1, a2, a3, a4, a5, i, j, hij⟩ :=
      Counterexample.exists_rotating C (le_refl ((10 : ℝ) ^ 16)) (K := 10 ^ 32) (by norm_num)
        (Counterexample.flow (e := e) hK hp)
    simp only [mul_zero, mul_one] at a1 a2 a3 a4 a5 hij
    have hturn := Counterexample.eq_turn (r := Counterexample.red _ e (w τ)) (r' := Counterexample.red _ e (w 0)) hK
      (fun j => (lt_of_lt_of_le (by norm_num)
        (Counterexample.Pt.φ_bd (pr := SIRS.Unified.Unordered.Counterexample.prev) hK a1.toRange a2 j).1).ne') a3 a4 a5
    refine ⟨w, hw, hw0, hwi, fun s hs => hij ?_⟩
    have a6 := Counterexample.start_eq_of_tendsto (Counterexample.solves_red hK hw) hτ hturn
      ((Counterexample.continuous_red.tendsto s).comp hs) 1
    have a7 : ∀ (n : ℕ) i, Counterexample.red (10 ^ 32) e (w 0) 1 (SIRS.Unified.Unordered.Counterexample.prev^[n] i) =
        Counterexample.red (10 ^ 32) e (w 0) 1 i := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun i => (ih _).trans (a6 i).symm
    obtain ⟨n, hn⟩ := hp i j
    exact hn ▸ (a7 n i).symm

end Review

#print axioms Review.plain
#print axioms Review.without_conditions
#print axioms Review.explicit
