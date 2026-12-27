module

public import SIRS.InfectionAge.Core
public import SIRS.InfectionAge.Statement

@[expose] public section

/-!
# The infectivity decays exponentially

`P.past u` is the infectivity `P.kernel u` for `0 ≤ u`, and `0` for negative times. An admissible infectivity is at most
`C * exp (-κ * u)`; `Params.Decay` collects this and its consequences.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

namespace Params

variable {P : Params}

theorem Valid.stillProtected_le (hP : P.Valid) : ∃ C ≥ 0, ∃ κ > 0, ∀ a, 0 ≤ a →
    P.stillProtected a ≤ C * Real.exp (-(κ * a)) := by
  have hc := hP.c_pos
  have hd := hP.d_pos
  set μ := min P.c P.d with hμ
  have hμ0 : 0 < μ := lt_min hc hd
  refine ⟨1 + P.c * (2 / μ), by positivity, μ / 2, by positivity, fun a ha => ?_⟩
  refine le_trans ?_ (linear_mul_exp_le hμ0 zero_le_one hc.le ha)
  have h1 : Real.exp (-P.c * a) ≤ Real.exp (-(μ * a)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left P.c P.d])
  have h2 : ∫ s in 0..a, P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s)) ≤
      ∫ _ in 0..a, P.c * Real.exp (-(μ * a)) := by
    refine intervalIntegral.integral_mono_on ha ((by fun_prop : Continuous fun s =>
      P.c * Real.exp (-P.c * s) * Real.exp (-P.d * (a - s))).intervalIntegrable _ _) intervalIntegrable_const
      fun s hs => ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
    have h3 := mul_le_mul_of_nonneg_right (min_le_left P.c P.d) hs.1
    have h4 := mul_le_mul_of_nonneg_right (min_le_right P.c P.d) (sub_nonneg.2 hs.2)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  unfold stillProtected
  linarith

/-- The infectivity, set to `0` before the infection. -/
noncomputable def past (P : Params) : ℝ → ℝ := (Ici 0).indicator P.kernel

/-- The infectivity is measurable and at most `C * exp (-(κ * u))`. -/
structure Decay (P : Params) (C κ : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  κ_pos : 0 < κ
  measurable : Measurable P.past
  nonneg : ∀ u, 0 ≤ P.past u
  neg : ∀ u < 0, P.past u = 0
  le_exp : ∀ u, 0 ≤ u → P.past u ≤ C * Real.exp (-(κ * u))

theorem past_of_nonneg {u : ℝ} (hu : 0 ≤ u) : P.past u = P.kernel u := indicator_of_mem hu _

theorem Valid.exists_decay (hP : P.Valid) : ∃ C κ, P.Decay C κ := by
  obtain ⟨C, hC, κ, hκ, h⟩ := hP.stillProtected_le
  obtain ⟨C', h'⟩ := hP.lam_le
  refine ⟨|C'| * C, κ, by positivity, hκ, ?_, ?_, fun u hu => indicator_of_notMem (by simpa using hu) _, ?_⟩
  · refine Measurable.indicator ?_ measurableSet_Ici
    have := hP.lam_measurable
    unfold kernel
    fun_prop
  · exact indicator_nonneg fun u hu => mul_nonneg (Real.exp_pos _).le (hP.lam_nonneg u hu)
  · intro u hu
    rw [past_of_nonneg hu, kernel]
    have h0 : 0 ≤ P.stillProtected u := add_nonneg (Real.exp_pos _).le
      (intervalIntegral.integral_nonneg hu fun s _ => by have := hP.c_pos; positivity)
    have h1 : P.lam u ≤ |C'| * C * Real.exp (-(κ * u)) := by
      calc P.lam u ≤ C' * P.stillProtected u := h' u hu
        _ ≤ |C'| * P.stillProtected u := mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |C'| * (C * Real.exp (-(κ * u))) := mul_le_mul_of_nonneg_left (h u hu) (abs_nonneg _)
        _ = _ := by ring
    refine (mul_le_of_le_one_left (hP.lam_nonneg u hu) (Real.exp_le_one_iff.2 ?_)).trans h1
    have := mul_nonneg hP.m_nonneg hu
    linarith

namespace Decay

variable {C κ : ℝ}

theorem le (H : P.Decay C κ) (u : ℝ) : P.past u ≤ C := by
  rcases le_or_gt 0 u with hu | hu
  · refine (H.le_exp u hu).trans (mul_le_of_le_one_right H.C_nonneg (Real.exp_le_one_iff.2 ?_))
    have := mul_nonneg H.κ_pos.le hu
    linarith
  · rw [H.neg u hu]; exact H.C_nonneg

theorem exp_integrable (H : P.Decay C κ) (a : ℝ) : IntegrableOn (fun u => C * Real.exp (-(κ * u))) (Ioi a) := by
  have := (integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 H.κ_pos) a).const_mul C
  simp only [neg_mul] at this
  exact this

theorem integrable (H : P.Decay C κ) : Integrable P.past := by
  have h1 : IntegrableOn P.past (Ioi 0) := by
    refine (H.exp_integrable 0).mono' H.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (H.nonneg u)]; exact H.le_exp u (le_of_lt hu)
  have h2 : IntegrableOn P.past (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine integrableOn_zero.congr_fun (fun u hu => (H.neg u hu).symm) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

theorem setIntegral_eq (_ : P.Decay C κ) : ∫ u in Ioi 0, P.past u = P.R0 :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hu => past_of_nonneg (le_of_lt hu)

theorem integral_eq (H : P.Decay C κ) : ∫ u, P.past u = P.R0 := by
  rw [← H.setIntegral_eq, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [past, indicator_indicator, inter_self]

/-- The infectivity that remains after time `u`. -/
theorem tail (H : P.Decay C κ) {u : ℝ} (hu : 0 ≤ u) :
    P.R0 - ∫ v in 0..u, P.past v = ∫ v in Ioi u, P.past v ∧ 0 ≤ ∫ v in Ioi u, P.past v ∧
      ∫ v in Ioi u, P.past v ≤ C / κ * Real.exp (-(κ * u)) := by
  refine ⟨?_, setIntegral_nonneg measurableSet_Ioi fun v _ => H.nonneg v, ?_⟩
  · rw [← H.setIntegral_eq, ← intervalIntegral.integral_interval_add_Ioi (b := u) H.integrable.integrableOn
      H.integrable.integrableOn]
    ring
  · have h1 : ∫ v in Ioi u, P.past v ≤ ∫ v in Ioi u, C * Real.exp (-(κ * v)) :=
      setIntegral_mono_on H.integrable.integrableOn (H.exp_integrable u) measurableSet_Ioi
        fun v hv => H.le_exp v (hu.trans (le_of_lt hv))
    refine h1.trans (le_of_eq ?_)
    have h2 := integral_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 H.κ_pos) u
    simp only [neg_mul] at h2
    have := H.κ_pos.ne'
    rw [integral_const_mul, h2]
    field_simp

/-- The integral in the equation for `F`. -/
theorem past_integral (_ : P.Decay C κ) (J : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in 0..t, P.kernel (t - s) * J s = ∫ s in 0..t, P.past (t - s) * J s := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [past_of_nonneg (sub_nonneg.2 hs.2)]

end Decay

end Params

end SIRS.InfectionAge
