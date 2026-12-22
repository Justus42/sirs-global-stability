module

public import SIRS.TwoStage.Main
public import SIRS.Latency.Example

@[expose] public section

/-!
# Two infectious stages: the model with a latent period as a special case, and examples

* `latencyTheorem_of_thresholdTheorem`: the threshold theorem for the model with a latent period
  (`Latency.ThresholdTheorem`) is the special case `WA = 0`, `κ = 0` of the theorem with two
  infectious stages.
* `ringBoth`: a one-way ring of three cities in which both stages infect; here `1 < R0`.
* `ringFirstOnly`: the same ring, only the first stage infects, and `κ = γ`; `R0` is exactly `1`.
-/

open Set Filter Topology

namespace SIRS.TwoStage

open Latency (admissible)

/-! ### The model with a latent period -/

variable {ι : Type*}

/-- A model with a latent period, seen as a model with two infectious stages: the first stage does
not infect, and nobody recovers from it directly. -/
def ofLatency (Q : Latency.Params ι) : Params ι :=
  { WA := 0, WI := Q.W, α := Q.α, κ := 0, γ := Q.γ, δ := Q.δ, μ := Q.μ }

theorem ofLatency_nextGen (Q : Latency.Params ι) : (ofLatency Q).nextGen = Q.nextGen := by
  ext i j
  simp [Params.nextGen, Latency.Params.nextGen, ofLatency]

theorem ofLatency_valid {Q : Latency.Params ι} (hQ : Q.Valid) : (ofLatency Q).Valid where
  WA_nonneg _ _ := le_rfl
  WI_nonneg := hQ.W_nonneg
  irreducible := by
    rw [ofLatency_nextGen]
    have h : ∀ j, 0 < (Q.α j + Q.μ j) * (Q.γ j + Q.μ j) := fun j =>
      mul_pos (hQ.αμ_pos j) (hQ.γμ_pos j)
    exact isIrreducible_of_pos hQ.irreducible
      (fun i j => div_nonneg (mul_nonneg (hQ.W_nonneg i j) (hQ.α_pos j).le) (h j).le)
      fun i j hW => div_pos (mul_pos hW (hQ.α_pos j)) (h j)
  α_pos := hQ.α_pos
  κ_nonneg _ := le_rfl
  κ_le_γ i := (hQ.γ_pos i).le
  γ_pos := hQ.γ_pos
  δ_pos := hQ.δ_pos
  μ_nonneg := hQ.μ_nonneg

/-- In an irreducible network every city infects some city. So the two definitions of "states with
infection" agree. -/
theorem ofLatency_infected {Q : Latency.Params ι} (hQ : Q.Valid) :
    (ofLatency Q).infected = Latency.infected ι := by
  ext s
  refine exists_congr fun i => or_congr_right (and_iff_left ?_)
  obtain ⟨p, hp⟩ := hQ.irreducible.connected i i
  cases p with
  | nil => exact absurd hp (by simp)
  | @cons k _ _ e => exact ⟨k, e.down⟩

variable [Fintype ι]

theorem ofLatency_field (Q : Latency.Params ι) : (ofLatency Q).field = Q.field := by
  funext s
  simp [Params.field, Params.da, Params.dy, Params.dz, Params.force, Latency.Params.field,
    Latency.Params.da, Latency.Params.dy, Latency.Params.dz, ofLatency, funext_iff]

theorem ofLatency_R0 [DecidableEq ι] (Q : Latency.Params ι) : (ofLatency Q).R0 = Q.R0 := by
  rw [Params.R0, ofLatency_nextGen, Latency.Params.R0]

/-- **The theorem with a latent period is a special case** of the theorem with two infectious
stages. -/
theorem latencyTheorem_of_thresholdTheorem (h : ThresholdTheorem) : Latency.ThresholdTheorem :=
  fun n Q hQ => by
    have h1 := h n (ofLatency Q) (ofLatency_valid hQ)
    rwa [ofLatency_field, ofLatency_infected hQ, ofLatency_R0] at h1

/-! ### Examples -/

namespace Examples

open SIRS.Examples

/-- Both stages infect; direct recovery from the first stage in all three cities. -/
noncomputable def ringBoth : Params (Fin 3) :=
  { WA := ringW, WI := ringW, α := ![1 / 2, 1, 2], κ := ![1 / 2, 1, 1], γ := ![1, 1, 3],
    δ := fun _ => 1 / 100, μ := ![1 / 2, 1 / 50, 0] }

theorem ringW_nonneg (i j : Fin 3) : 0 ≤ ringW i j := ringW_isIrreducible.nonneg i j

theorem ringBoth_valid : ringBoth.Valid where
  WA_nonneg := ringW_nonneg
  WI_nonneg := ringW_nonneg
  irreducible := by
    refine (Params.nextGen_isIrreducible_iff ringW_nonneg ringW_nonneg (fun i => ?_) (fun i => ?_)
      fun i => ?_).2 (isIrreducible_of_pos ringW_isIrreducible
        (fun i j => add_nonneg (ringW_nonneg i j) (ringW_nonneg i j)) fun i j h => add_pos h h) <;>
    fin_cases i <;> norm_num [ringBoth]
  α_pos i := by fin_cases i <;> norm_num [ringBoth]
  κ_nonneg i := by fin_cases i <;> norm_num [ringBoth]
  κ_le_γ i := by fin_cases i <;> norm_num [ringBoth]
  γ_pos i := by fin_cases i <;> norm_num [ringBoth]
  δ_pos i := by norm_num [ringBoth]
  μ_nonneg i := by fin_cases i <;> norm_num [ringBoth]

theorem ringBoth_R0 : 1 < ringBoth.R0 := by
  rw [ringBoth_valid.R0_eq]
  by_contra! h
  obtain ⟨v, hv, h1⟩ := (R0_le_one_iff ringBoth_valid.reduced).1 h
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.reduced, Params.W, ringBoth, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- Above the threshold there is a stable equilibrium with infection. -/
theorem ringBoth_stable : ∃ e ∈ admissible (Fin 3), e ∈ ringBoth.infected ∧
    ringBoth.field e = 0 ∧ StableIn ringBoth.field (admissible (Fin 3)) e := by
  obtain ⟨-, -, e, he, hI, hF, -, hs, -⟩ :=
    (thresholdTheorem 3 ringBoth ringBoth_valid).2.2 ringBoth_R0
  exact ⟨e, he, hI, hF, hs⟩

/-- Only the first stage infects, and recovery from both stages is equally fast. No births and
deaths. This is the case in which `V` needs the additional weight `extra`. -/
noncomputable def ringFirstOnly : Params (Fin 3) :=
  { WA := ringW, WI := 0, α := ![1, 1, 2], κ := ![1, 3, 4], γ := ![1, 3, 4],
    δ := fun _ => 1 / 100, μ := 0 }

theorem ringFirstOnly_valid : ringFirstOnly.Valid where
  WA_nonneg := ringW_nonneg
  WI_nonneg _ _ := le_rfl
  irreducible := by
    refine (Params.nextGen_isIrreducible_iff ringW_nonneg (fun _ _ => le_rfl) (fun i => ?_)
      (fun i => ?_) fun i => ?_).2 (by simpa [ringFirstOnly] using ringW_isIrreducible) <;>
    fin_cases i <;> norm_num [ringFirstOnly]
  α_pos i := by fin_cases i <;> norm_num [ringFirstOnly]
  κ_nonneg i := by fin_cases i <;> norm_num [ringFirstOnly]
  κ_le_γ _ := le_rfl
  γ_pos i := by fin_cases i <;> norm_num [ringFirstOnly]
  δ_pos i := by norm_num [ringFirstOnly]
  μ_nonneg _ := le_rfl

theorem ringFirstOnly_R0 : ringFirstOnly.R0 = 1 := by
  rw [ringFirstOnly_valid.R0_eq, ← ringCritical_R0]
  have h : ringFirstOnly.reduced.γ = ringCritical.γ := by
    funext i
    fin_cases i <;> norm_num [Params.reduced, ringFirstOnly, ringCritical]
  have h' : ringFirstOnly.reduced.W = ringCritical.W := by
    ext i j
    simp [Params.reduced, Params.W, ringFirstOnly, ringCritical]
  rw [SIRS.Params.R0, SIRS.Params.R0, h, h']

/-- Exactly at the threshold every admissible solution converges to the disease-free state. -/
theorem ringFirstOnly_extinction {u : ℝ → State (Fin 3)}
    (hu : Solves ringFirstOnly.field u) (h0 : u 0 ∈ admissible (Fin 3)) :
    Tendsto u atTop (𝓝 (Latency.diseaseFree (Fin 3))) :=
  ((thresholdTheorem 3 _ ringFirstOnly_valid).2.1 ringFirstOnly_R0.le).2.2 u hu h0

end Examples

end SIRS.TwoStage
