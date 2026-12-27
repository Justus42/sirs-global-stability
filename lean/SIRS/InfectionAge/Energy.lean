module

public import SIRS.AgeStructure.AEDeriv
public import SIRS.InfectionAge.Inequality

@[expose] public section

/-!
# The part of the Lyapunov function that depends on the state

`energy` is the function `U` of Lemma B in `verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md`. Its derivative is computed for an
arbitrary force of infection `F`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

open SIRS.AgeStructure

/-- `S - ρ * log S + K * (z - z* * log z)` with `K = d * (1 - ρ) / (c + d + m)`, `z* = c * (1 - ρ) / (c + d + m)`. -/
noncomputable def energy (c d m ρ S z : ℝ) : ℝ :=
  S - ρ * Real.log S + d * (1 - ρ) / (c + d + m) * (z - c * (1 - ρ) / (c + d + m) * Real.log z)

theorem energy_deriv {c d m ρ a b : ℝ} {S z F : ℝ → ℝ} (hab : a ≤ b)
    (hS : AEDeriv S (fun t => m * (1 - S t) + d * z t - S t * F t) a b)
    (hz : AEDeriv z (fun t => c * (1 - S t) - (c + d + m) * z t) a b)
    (hS0 : ∀ t ∈ Icc a b, 0 < S t) (hz0 : ∀ t ∈ Icc a b, 0 < z t) :
    AEDeriv (fun t => energy c d m ρ (S t) (z t)) (fun t => (1 - ρ) * (m + c * d / (c + d + m)) * Real.log (S t / ρ) -
      S t * F t + ρ * F t - loss c d m ρ (S t) (z t)) a b := by
  have hlog : ∀ {f f' : ℝ → ℝ}, AEDeriv f f' a b → (∀ t ∈ Icc a b, 0 < f t) →
      AEDeriv (fun t => Real.log (f t)) (fun t => (f t)⁻¹ * f' t) a b := fun h h0 =>
    h.comp hab isOpen_Ioi (fun x hx => Real.hasDerivAt_log (ne_of_gt hx))
      (continuousOn_inv₀.mono fun x hx => ne_of_gt hx) h0
  have h1 := (hS.sub ((hlog hS hS0).const_mul ρ)).add
    ((hz.sub ((hlog hz hz0).const_mul (c * (1 - ρ) / (c + d + m)))).const_mul (d * (1 - ρ) / (c + d + m)))
  refine AEDeriv.congr' h1 (ae_of_all _ fun t ht => ?_)
  have h2 := (hS0 t ⟨ht.1.le, ht.2.le⟩).ne'
  have h3 := (hz0 t ⟨ht.1.le, ht.2.le⟩).ne'
  simp only [loss]
  field_simp
  ring

theorem sub_mul_log_nonneg {x a : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ha : 0 ≤ a) : 0 ≤ x - a * Real.log x := by
  have := mul_nonneg ha (neg_nonneg.2 (Real.log_nonpos hx.le hx1))
  linarith

variable {c d m ρ S z : ℝ}

theorem energy_nonneg (hc : 0 < c) (hd : 0 < d) (hm : 0 ≤ m) (h0 : 0 < ρ) (h1 : ρ < 1) (hS : 0 < S) (hS1 : S ≤ 1)
    (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ energy c d m ρ S z := by
  have h : 0 < c + d + m := by linarith
  have h2 : 0 < 1 - ρ := by linarith
  exact add_nonneg (sub_mul_log_nonneg hS hS1 h0.le)
    (mul_nonneg (by positivity) (sub_mul_log_nonneg hz hz1 (by positivity)))

/-- A bound for the energy keeps `S` and `z` away from `0`. -/
theorem exists_lower_bound (hc : 0 < c) (hd : 0 < d) (hm : 0 ≤ m) (h0 : 0 < ρ) (h1 : ρ < 1) (B : ℝ) :
    ∃ ε > 0, ∀ S z, 0 < S → S ≤ 1 → 0 < z → z ≤ 1 → energy c d m ρ S z ≤ B → ε ≤ S ∧ ε ≤ z := by
  have h : 0 < c + d + m := by linarith
  have h2 : 0 < 1 - ρ := by linarith
  set K := d * (1 - ρ) / (c + d + m) with hK
  set w := c * (1 - ρ) / (c + d + m) with hw
  have hK0 : 0 < K := by positivity
  have hw0 : 0 < w := by positivity
  have key : ∀ x a B', 0 < x → 0 < a → x - a * Real.log x ≤ B' → Real.exp (-B' / a) ≤ x := by
    intro x a B' hx ha h
    rw [← Real.le_log_iff_exp_le hx, div_le_iff₀ ha]
    linarith
  refine ⟨min (Real.exp (-B / ρ)) (Real.exp (-(B / K) / w)), lt_min (Real.exp_pos _) (Real.exp_pos _),
    fun S z hS hS1 hz hz1 hB => ?_⟩
  have h3 := sub_mul_log_nonneg hS hS1 h0.le
  have h4 := sub_mul_log_nonneg hz hz1 hw0.le
  have h5 : S - ρ * Real.log S + K * (z - w * Real.log z) ≤ B := hB
  have h6 := mul_nonneg hK0.le h4
  constructor
  · exact (min_le_left _ _).trans (key S ρ B hS h0 (by linarith))
  · refine (min_le_right _ _).trans (key z w (B / K) hz hw0 ?_)
    rw [le_div_iff₀ hK0]
    linarith

end SIRS.InfectionAge
