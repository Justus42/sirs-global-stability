module

public import SIRS.FatalNetwork.Example
public import SIRS.FatalNetwork.WiderMain

@[expose] public section

/-!
# Additional deaths of the immune in cities that vaccinate: an example

`ringMilder` is `ringFatal` with other additional death rates of the immune. In every city the immune die from the
additional causes, at half the rate of people in the first stage and a tenth of the rate of people in the second stage. In
city `2` the susceptible are vaccinated and immunity is lost, so it satisfies the wider condition (B), but none of the
older conditions.
-/

namespace SIRS.FatalNetwork.Examples

open SIRS.Examples

/-- Three cities with different rates. -/
noncomputable def ringMilder : Params (Fin 3) := { ringFatal with dZ := fun _ => 1 / 2000 }

theorem ringMilder_valid : ringMilder.Valid :=
  { ringFatal_valid with
    dZ_nonneg := fun _ => by norm_num [ringMilder]
    closed := fun _ h => by norm_num [ringMilder, ringFatal] at h }

/-- Every city satisfies the wider condition (B) or (C), and city `2` satisfies none of the older conditions. -/
theorem ringMilder_cond : (∀ i, ringMilder.CondA i ∨ ringMilder.WiderB i ∨ ringMilder.CondC i) ∧
    ¬ (ringMilder.CondA 2 ∨ ringMilder.CondB 2 ∨ ringMilder.CondC 2) := by
  constructor
  · intro i
    fin_cases i
    · exact Or.inr (Or.inr (by norm_num [ringMilder, ringFatal, Params.CondC]))
    · exact Or.inr (Or.inl ⟨by norm_num [ringMilder, ringFatal], Or.inl (by norm_num [ringMilder, ringFatal])⟩)
    · exact Or.inr (Or.inl ⟨by norm_num [ringMilder, ringFatal], Or.inr ⟨by norm_num [Params.Milder, ringMilder, ringFatal],
        Or.inr (by norm_num [ringMilder, ringFatal])⟩⟩)
  · rintro (h | h | h)
    · have := h.1; norm_num [ringMilder, ringFatal] at this
    · rcases h.2 with h | h
      · norm_num [ringMilder, ringFatal] at h
      · have := h.1; norm_num [ringMilder] at this
    · norm_num [Params.CondC, ringMilder, ringFatal] at h

theorem ringMilder_R0 : 1 < ringMilder.R0 := by
  have hP := ringMilder_valid
  have hN := hP.toNet_valid
  by_contra! h
  rw [← hP.R0_eq] at h
  obtain ⟨v, hv, h3⟩ := exists_subinvariant_vector hN.reduced_valid (hN.R0_eq ▸ h)
  replace h3 : ∀ i, ∑ j, ringMilder.x₀ i / ringMilder.σ i * (0 * ringMilder.σ j + 4 • ringW i j * ringMilder.σ j
      * (ringMilder.α j / (ringMilder.γ j + ringMilder.μ j + ringMilder.dY j))) * v j
      ≤ (ringMilder.α i + ringMilder.κ i + ringMilder.μ i + ringMilder.dA i) * v i := fun i => by
    rw [← hP.x₀_eq i]; exact h3 i
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have b0 := hv 0
  have b1 := hv 1
  have b2 := hv 2
  norm_num [Params.x₀, Params.σ, Params.e, ringMilder, ringFatal, ringW, Fin.sum_univ_three] at a0 a1 a2
  linarith

/-- The whole threshold behaviour of `ringMilder`. Since `1 < R0`, all solutions with infection converge to the only
equilibrium with infection. -/
theorem ringMilder_thresholdLaw : ThresholdLaw ringMilder.field ringMilder.admissible ringMilder.infected
    ringMilder.diseaseFree ringMilder.R0 :=
  widerFatalTheorem 3 _ ringMilder_valid ringMilder_cond.1

end SIRS.FatalNetwork.Examples
